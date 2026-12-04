-- Prove2me | solution 1 for TightPQRepetition.Main.lemma_3_7
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T13:18:23.349249+00:00
-- url     : https://prove2.me/submissions/bfe457cf-fdf5-46c7-9730-95947b2b2a08

import Mathlib
import Definitions.hex_98.hex_5e.Def_TightPQRepetition_Main_Complexity
import Definitions.hex_60.hex_a1.Def_TightPQRepetition_Main_Quantum
import Definitions.hex_dd.hex_87.Def_TightPQRepetition_Main_Preprocess
import Theorems.hex_ea.hex_76.Thm_TightPQRepetition_Main_PreImpl_preprocessor_efficient
import Theorems.hex_50.hex_b5.Thm_TightPQRepetition_Main_PreImpl_preprocessor_correct

section
set_option autoImplicit false

/-! A small circuit-building library for `ComputedBySize`: netlists (`Net`), finite-state
transducers (`transducer_computedBySize`) and composition (`computedBySize_comp`). -/

namespace TightPQRepetition.Main.Dev.Circ

open TightPQRepetition.Main MIPRE.SAT

/-! ## Semantics of gate lists -/

/-- The values of all gates of a gate list. -/
def vals (x : ℕ → Bool) (gs : List Gate) : List Bool :=
  gs.foldl (fun v g => v ++ [g.eval x v]) []

theorem vals_nil (x : ℕ → Bool) : vals x [] = [] := rfl

theorem vals_snoc (x : ℕ → Bool) (gs : List Gate) (g : Gate) :
    vals x (gs ++ [g]) = vals x gs ++ [g.eval x (vals x gs)] := by
  simp [vals, List.foldl_append]

theorem length_vals (x : ℕ → Bool) (gs : List Gate) : (vals x gs).length = gs.length := by
  induction gs using List.reverseRecOn with
  | nil => rfl
  | append_singleton gs g ih => simp [vals_snoc, ih]

theorem vals_take_eq (C : MIPRE.SAT.Circuit) (x : ℕ → Bool) :
    ∀ k, k ≤ C.gates.length →
      vals x (C.gates.take k) = List.ofFn (fun i : Fin k => C.valueAt x i) := by
  intro k
  induction k with
  | zero => intro _; simp [vals_nil]
  | succ k ih =>
    intro hk
    have hk' : k < C.gates.length := hk
    rw [List.take_succ_eq_append_getElem hk', vals_snoc, ih hk'.le, List.ofFn_succ_last]
    congr 1
    congr 1
    simp only [Fin.val_last]
    rw [MIPRE.SAT.Circuit.valueAt.eq_def C x k]
    show _ = (C.gates.getD k (Gate.const false)).eval x (List.ofFn fun j : Fin k => C.valueAt x j)
    rw [List.getD_eq_getElem _ _ hk']

theorem getD_vals_eq_valueAt (C : MIPRE.SAT.Circuit) (x : ℕ → Bool) (k : ℕ)
    (hk : k < C.gates.length) : (vals x C.gates).getD k false = C.valueAt x k := by
  have h := vals_take_eq C x C.gates.length le_rfl
  rw [List.take_length] at h
  rw [h, List.getD_eq_getElem _ _ (by simpa using hk)]
  simp

/-- Relocate a gate by `off` positions and replace its input gates by `σ`. -/
def reloc (off : ℕ) (σ : ℕ → Gate) : Gate → Gate
  | .input i => σ i
  | .const b => .const b
  | .and u v => .and (u + off) (v + off)
  | .or u v => .or (u + off) (v + off)
  | .not u => .not (u + off)

theorem getD_append_add (a b : List Bool) (u : ℕ) :
    (a ++ b).getD (u + a.length) false = b.getD u false := by
  rw [List.getD_append_right _ _ _ _ (Nat.le_add_left _ _), Nat.add_sub_cancel]

theorem vals_link (x y : ℕ → Bool) (p gs : List Gate) (σ : ℕ → Gate)
    (hσ : ∀ i ext, (σ i).eval x (vals x p ++ ext) = y i) :
    vals x (p ++ gs.map (reloc p.length σ)) = vals x p ++ vals y gs := by
  induction gs using List.reverseRecOn with
  | nil => simp [vals_nil]
  | append_singleton gs g ih =>
    rw [List.map_append, List.map_singleton, ← List.append_assoc, vals_snoc, ih, vals_snoc,
      List.append_assoc]
    congr 3
    have hl : p.length = (vals x p).length := (length_vals x p).symm
    cases g with
    | input i => exact hσ i _
    | const b => rfl
    | and u v => simp only [reloc, Gate.eval]; rw [hl, getD_append_add, getD_append_add]
    | or u v => simp only [reloc, Gate.eval]; rw [hl, getD_append_add, getD_append_add]
    | not u => simp only [reloc, Gate.eval]; rw [hl, getD_append_add]

/-! ## Netlists -/

/-- `F` (from input bits to a list of output bits) is computed by a netlist of at most `s` gates. -/
def Net (F : (ℕ → Bool) → List Bool) (s : ℕ) : Prop :=
  ∃ (gs : List Gate) (ps : List ℕ), gs.length ≤ s ∧ (∀ p ∈ ps, p < gs.length) ∧
    ∀ x, F x = ps.map (fun p => (vals x gs).getD p false)

theorem Net.mono {F : (ℕ → Bool) → List Bool} {s t : ℕ} (h : Net F s) (hst : s ≤ t) : Net F t := by
  obtain ⟨gs, ps, h1, h2, h3⟩ := h
  exact ⟨gs, ps, h1.trans hst, h2, h3⟩

theorem Net.congr {F G : (ℕ → Bool) → List Bool} {s : ℕ} (h : Net F s) (e : ∀ x, G x = F x) :
    Net G s := by
  have : G = F := funext e
  rwa [this]

theorem Net.nil : Net (fun _ => []) 0 := ⟨[], [], le_rfl, by simp, by simp⟩

theorem Net.const (b : Bool) : Net (fun _ => [b]) 1 :=
  ⟨[.const b], [0], le_rfl, by simp, fun x => by simp [vals, Gate.eval]⟩

theorem Net.input (i : ℕ) : Net (fun x => [x i]) 1 :=
  ⟨[.input i], [0], le_rfl, by simp, fun x => by simp [vals, Gate.eval]⟩

theorem Net.append {F G : (ℕ → Bool) → List Bool} {s t : ℕ} (hF : Net F s) (hG : Net G t) :
    Net (fun x => F x ++ G x) (s + t) := by
  obtain ⟨gs, ps, h1, h2, h3⟩ := hF
  obtain ⟨hs, qs, k1, k2, k3⟩ := hG
  refine ⟨gs ++ hs.map (reloc gs.length .input), ps ++ qs.map (· + gs.length), ?_, ?_, ?_⟩
  · simp only [List.length_append, List.length_map]; omega
  · intro p hp
    simp only [List.length_append, List.length_map]
    rcases List.mem_append.1 hp with hp | hp
    · have := h2 p hp; omega
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      have := k2 q hq; omega
  · intro x
    have e := vals_link x x gs hs .input (fun i ext => rfl)
    simp only [e, List.map_append, List.map_map, h3 x, k3 x]
    congr 1
    · refine List.map_congr_left fun p hp => ?_
      rw [List.getD_append _ _ _ _ (by rw [length_vals]; exact h2 p hp)]
    · refine List.map_congr_left fun p _ => ?_
      have hl : gs.length = (vals x gs).length := (length_vals x gs).symm
      simp only [Function.comp]
      rw [hl, getD_append_add]

/-- Composition: feed the outputs of `F` to the inputs of `G` (missing inputs read `false`). -/
theorem Net.comp {F G : (ℕ → Bool) → List Bool} {s t : ℕ} (hF : Net F s) (hG : Net G t) :
    Net (fun x => G (fun i => (F x).getD i false)) (s + t) := by
  obtain ⟨gs, ps, h1, h2, h3⟩ := hF
  obtain ⟨hs, qs, k1, k2, k3⟩ := hG
  let σ : ℕ → Gate := fun i =>
    if h : i < ps.length then .or ps[i] ps[i] else .const false
  refine ⟨gs ++ hs.map (reloc gs.length σ), qs.map (· + gs.length), ?_, ?_, ?_⟩
  · simp only [List.length_append, List.length_map]; omega
  · intro p hp
    simp only [List.length_append, List.length_map]
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    have := k2 q hq; omega
  · intro x
    have e := vals_link x (fun i => (F x).getD i false) gs hs σ (fun i ext => by
      simp only [σ]
      by_cases h : i < ps.length
      · rw [dif_pos h]
        have hlt : ps[i] < (vals x gs).length := by
          rw [length_vals]; exact h2 _ (List.getElem_mem h)
        simp only [Gate.eval, Bool.or_self]
        rw [List.getD_append _ _ _ _ hlt, h3 x]
        simp [List.getD_eq_getElem?_getD, h]
      · rw [dif_neg h, h3 x, List.getD_eq_default _ _ (by simpa using h)]
        rfl)
    simp only [e, List.map_map, k3]
    refine List.map_congr_left fun p _ => ?_
    have hl : gs.length = (vals x gs).length := (length_vals x gs).symm
    simp only [Function.comp]
    rw [hl, getD_append_add]

theorem Net.get {F : (ℕ → Bool) → List Bool} {s : ℕ} (hF : Net F s) (i : ℕ) :
    Net (fun x => [(F x).getD i false]) (s + 1) :=
  Net.comp hF (Net.input i)

theorem Net.not {a : (ℕ → Bool) → Bool} {s : ℕ} (h : Net (fun x => [a x]) s) :
    Net (fun x => [!(a x)]) (s + 2) := by
  have g : Net (fun x => [!(x 0)]) 2 :=
    ⟨[.input 0, .not 0], [1], le_rfl, by simp, fun x => by simp [vals, Gate.eval]⟩
  exact Net.comp h g

theorem Net.and {a b : (ℕ → Bool) → Bool} {s t : ℕ} (ha : Net (fun x => [a x]) s)
    (hb : Net (fun x => [b x]) t) : Net (fun x => [a x && b x]) (s + t + 3) := by
  have g : Net (fun x => [x 0 && x 1]) 3 :=
    ⟨[.input 0, .input 1, .and 0 1], [2], le_rfl, by simp, fun x => by simp [vals, Gate.eval]⟩
  exact Net.comp (Net.append ha hb) g

theorem Net.or {a b : (ℕ → Bool) → Bool} {s t : ℕ} (ha : Net (fun x => [a x]) s)
    (hb : Net (fun x => [b x]) t) : Net (fun x => [a x || b x]) (s + t + 3) := by
  have g : Net (fun x => [x 0 || x 1]) 3 :=
    ⟨[.input 0, .input 1, .or 0 1], [2], le_rfl, by simp, fun x => by simp [vals, Gate.eval]⟩
  exact Net.comp (Net.append ha hb) g

theorem Net.flatMap {α : Type} (l : List α) (F : α → (ℕ → Bool) → List Bool) (s : ℕ)
    (h : ∀ a ∈ l, Net (F a) s) : Net (fun x => l.flatMap (fun a => F a x)) (l.length * s) := by
  induction l with
  | nil => simpa using Net.nil
  | cons a l ih =>
    have := Net.append (h a (by simp)) (ih fun b hb => h b (by simp [hb]))
    refine (this.congr fun x => by simp).mono ?_
    simp [Nat.add_mul, Nat.add_comm]

theorem Net.ofFn {k : ℕ} (f : Fin k → (ℕ → Bool) → Bool) (s : ℕ)
    (h : ∀ i, Net (fun x => [f i x]) s) : Net (fun x => List.ofFn (fun i => f i x)) (k * s) := by
  have := Net.flatMap (List.finRange k) (fun i x => [f i x]) s (fun i _ => h i)
  rw [List.length_finRange] at this
  refine this.congr fun x => ?_
  simp [List.ofFn_eq_map, List.map_eq_flatMap]

theorem Net.circuit (C : MIPRE.SAT.Circuit) : Net (fun x => [C.eval x]) (C.size + 1) := by
  by_cases h : C.gates = []
  · refine ((Net.const false).congr fun x => ?_).mono (by omega)
    simp [MIPRE.SAT.Circuit.eval, h]
  · have hl : C.gates.length - 1 < C.gates.length := by
      have := List.length_pos_iff.2 h; omega
    refine ⟨C.gates, [C.gates.length - 1], by simp [MIPRE.SAT.Circuit.size],
      by simpa using hl, fun x => ?_⟩
    simp only [List.map_cons, List.map_nil, MIPRE.SAT.Circuit.eval, if_neg h,
      getD_vals_eq_valueAt C x _ hl]

/-! ## `Net` and `ComputedBySize` -/

/-- The input assignment of a bit string. -/
def inp (x : Bits) : ℕ → Bool := fun i => x.getD i false

theorem computedBySize_mono {f : Bits → Bits} {n s t : ℕ} (h : ComputedBySize f n s)
    (hst : s ≤ t) : ComputedBySize f n t := by
  obtain ⟨L, C, h1, h2, h3⟩ := h
  exact ⟨L, C, h1.trans hst, h2.trans hst, h3⟩

theorem computedBySize_of_net {f : Bits → Bits} {n L t : ℕ} {F : (ℕ → Bool) → List Bool}
    (hF : Net F t)
    (h : ∀ x : Bits, x.length = n → (packOne (f x)).length ≤ L ∧
      ∀ i < L, (packOne (f x)).getD i false = (F (inp x)).getD i false) :
    ComputedBySize f n (L * (t + 2) + L) := by
  have key : ∀ i : Fin L, ∃ C : MIPRE.SAT.Circuit, C.size ≤ t + 2 ∧
      ∀ y, C.eval y = (F y).getD i false := by
    intro i
    obtain ⟨gs, ps, h1, h2, h3⟩ := Net.get hF i
    have hlen := congrArg List.length (h3 (fun _ => false))
    simp only [List.length_singleton, List.length_map] at hlen
    obtain ⟨p, rfl⟩ := List.length_eq_one_iff.1 hlen.symm
    have hp : p < gs.length := h2 p (by simp)
    refine ⟨⟨n, gs ++ [.or p p]⟩, by simp [MIPRE.SAT.Circuit.size]; omega, fun y => ?_⟩
    have hlt : gs.length < (gs ++ [Gate.or p p]).length := by simp
    have hy := h3 y
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hy
    have hne : gs ++ [Gate.or p p] ≠ [] := by simp
    simp only [MIPRE.SAT.Circuit.eval, if_neg hne]
    have e : (gs ++ [Gate.or p p]).length - 1 = gs.length := by simp
    rw [e, ← getD_vals_eq_valueAt (⟨n, gs ++ [Gate.or p p]⟩ : MIPRE.SAT.Circuit) y gs.length hlt]
    show (vals y (gs ++ [Gate.or p p])).getD gs.length false = _
    rw [vals_snoc, List.getD_append_right _ _ _ _ (by rw [length_vals]), length_vals]
    simp only [Nat.sub_self, List.getD_cons_zero, Gate.eval, Bool.or_self]
    exact hy.symm
  choose C hC hCe using key
  refine ⟨L, C, by omega, ?_, fun x hx => ⟨(h x hx).1, fun i => ?_⟩⟩
  · calc ∑ i, (C i).size ≤ ∑ _i : Fin L, (t + 2) := Finset.sum_le_sum fun i _ => hC i
      _ = L * (t + 2) := by simp
      _ ≤ _ := by omega
  · rw [(h x hx).2 i i.2]
    exact (hCe i (inp x)).symm

theorem net_of_computedBySize {f : Bits → Bits} {n s : ℕ} (h : ComputedBySize f n s) :
    ∃ F : (ℕ → Bool) → List Bool, Net F (s * (s + 1)) ∧
      ∀ x : Bits, x.length = n → (packOne (f x)).length ≤ s ∧
        ∀ i, (F (inp x)).getD i false = (packOne (f x)).getD i false := by
  obtain ⟨L, C, h1, h2, h3⟩ := h
  have hsize : ∀ i, (C i).size ≤ s := fun i =>
    (Finset.single_le_sum (f := fun i => (C i).size) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)).trans h2
  refine ⟨fun y => List.ofFn (fun i => (C i).eval y), ?_, fun x hx => ?_⟩
  · refine (Net.ofFn (fun i y => (C i).eval y) (s + 1) fun i => ?_).mono
      (Nat.mul_le_mul_right _ h1)
    exact (Net.circuit (C i)).mono (by have := hsize i; omega)
  · obtain ⟨hl, hb⟩ := h3 x hx
    refine ⟨hl.trans h1, fun i => ?_⟩
    by_cases hi : i < L
    · rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_ofFn]
      exact (hb ⟨i, hi⟩).symm
    · rw [List.getD_eq_default _ _ (by simpa using hi),
        List.getD_eq_default _ _ (by omega)]

/-! ## The `packOne` encoding -/

/-- `packOne` without its terminator. -/
def pairs (w : Bits) : Bits := w.flatMap (fun b => [true, b])

theorem packOne_eq (w : Bits) : packOne w = pairs w ++ [false] := rfl

theorem length_pairs (w : Bits) : (pairs w).length = 2 * w.length := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [pairs] at ih ⊢; omega

theorem length_packOne (w : Bits) : (packOne w).length = 2 * w.length + 1 := by
  simp [packOne_eq, length_pairs]

theorem getD_packOne (w : Bits) (k : ℕ) : (packOne w).getD k false = (pairs w).getD k false := by
  rw [packOne_eq]
  by_cases h : k < (pairs w).length
  · rw [List.getD_append _ _ _ _ h]
  · have h' : (pairs w).length ≤ k := Nat.le_of_not_lt h
    rw [List.getD_append_right _ _ _ _ h', List.getD_eq_default _ _ h']
    cases k - (pairs w).length <;> simp

theorem getD_packOne_even (w : Bits) (i : ℕ) :
    (packOne w).getD (2 * i) false = decide (i < w.length) := by
  rw [getD_packOne]
  induction w generalizing i with
  | nil => simp [pairs]
  | cons b w ih =>
    cases i with
    | zero => simp [pairs]
    | succ i =>
      have : 2 * (i + 1) = 2 * i + 1 + 1 := by omega
      rw [this]
      simpa [pairs] using ih i

theorem getD_packOne_odd (w : Bits) (i : ℕ) :
    (packOne w).getD (2 * i + 1) false = w.getD i false := by
  rw [getD_packOne]
  induction w generalizing i with
  | nil => simp [pairs]
  | cons b w ih =>
    cases i with
    | zero => simp [pairs]
    | succ i =>
      have : 2 * (i + 1) + 1 = 2 * i + 1 + 1 + 1 := by omega
      rw [this]
      simpa [pairs] using ih i

/-! ## Composition -/

/-! ## Finite-state transducers -/

section Machine

variable {N M : ℕ} (δ : Fin N → Bool → Fin N) (E : Fin N → Bool → Fin M → Bool) (q0 : Fin N)

end Machine

section Transducer

variable {σ : Type} (δ : σ → Bool → σ) (out : σ → Bool → Bits)

end Transducer

/-! ## Polynomial bounds -/

theorem polyBound_eval (P : Polynomial ℕ) : PolyBound (fun n => P.eval n) := ⟨P, fun _ => le_rfl⟩

theorem polyBound_const (c : ℕ) : PolyBound (fun _ => c) := ⟨Polynomial.C c, fun _ => by simp⟩

theorem polyBound_id : PolyBound (fun n => n) := ⟨Polynomial.X, fun _ => by simp⟩

theorem polyBound_add {f g : ℕ → ℕ} (hf : PolyBound f) (hg : PolyBound g) :
    PolyBound (fun n => f n + g n) := by
  obtain ⟨P, hP⟩ := hf
  obtain ⟨Q, hQ⟩ := hg
  exact ⟨P + Q, fun n => by simpa using add_le_add (hP n) (hQ n)⟩

theorem polyBound_mul {f g : ℕ → ℕ} (hf : PolyBound f) (hg : PolyBound g) :
    PolyBound (fun n => f n * g n) := by
  obtain ⟨P, hP⟩ := hf
  obtain ⟨Q, hQ⟩ := hg
  exact ⟨P * Q, fun n => by simpa using Nat.mul_le_mul (hP n) (hQ n)⟩

theorem polyBound_pow {f : ℕ → ℕ} (hf : PolyBound f) (k : ℕ) : PolyBound (fun n => f n ^ k) := by
  obtain ⟨P, hP⟩ := hf
  exact ⟨P ^ k, fun n => by simpa using Nat.pow_le_pow_left (hP n) k⟩

theorem eval_mono (P : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : P.eval a ≤ P.eval b := by
  rw [Polynomial.eval_eq_sum, Polynomial.eval_eq_sum, Polynomial.sum_def, Polynomial.sum_def]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)

end TightPQRepetition.Main.Dev.Circ
end

section
set_option autoImplicit false

/-! Reversible simulation of netlists by circuits over `smallGates`, and precomposition of a
quantum distinguisher with a polynomial-size classical map (`exists_precompose`). -/

namespace TightPQRepetition.Main.Dev.Rev

open QAlgorithms Matrix TightPQRepetition.Main TightPQRepetition.Main.Dev.Circ

/-! ## The action of embedded operators on vectors -/

/-! ## Wires -/

def wire1 {n : ℕ} (t : Fin n) : Fin 1 ↪ Fin n :=
  ⟨fun _ => t, fun a b _ => Subsingleton.elim a b⟩

def wire2 {n : ℕ} (c t : Fin n) (h : c ≠ t) : Fin 2 ↪ Fin n :=
  ⟨![c, t], by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [eq_comm]⟩

/-! ## Gates -/

@[simp] lemma wire1_apply {n : ℕ} (t : Fin n) (i : Fin 1) : wire1 t i = t := rfl

@[simp] lemma wire2_zero {n : ℕ} (c t : Fin n) (h : c ≠ t) : wire2 c t h 0 = c := rfl

@[simp] lemma wire2_one {n : ℕ} (c t : Fin n) (h : c ≠ t) : wire2 c t h 1 = t := rfl

/-! ## Circuit actions -/

/-! ## Netlist simulation -/

/-! ## Copying classical values into wires -/

/-! ## Running a circuit on a sub-register -/

/-! ## Precomposition of a distinguisher -/

/-! ## Wirings: strings whose bits are constants or bits of a netlist output -/

/-- The first `n` input bits. -/
theorem net_inputs (n : ℕ) : Net (fun x => List.ofFn (fun i : Fin n => x i)) n :=
  (Net.ofFn (fun (i : Fin n) x => x i) 1 (fun i => Net.input i)).mono (by omega)

end TightPQRepetition.Main.Dev.Rev
end

section
set_option autoImplicit false

/-! A calculus of polynomial-size circuit families on bounded strings. -/

namespace TightPQRepetition.Main.Dev.L37

open TightPQRepetition.Main TightPQRepetition.Main.Dev.Circ TightPQRepetition.Main.Dev.Rev
  MIPRE.SAT

/-- A set of input assignments reading only the first `n` input bits. -/
structure Dom where
  α : Type
  w : α → ℕ → Bool
  n : ℕ
  hw : ∀ a m, n ≤ m → w a m = false

/-- A Boolean function computed by a netlist of size `s`. -/
def Bl (D : Dom) (b : D.α → Bool) (s : ℕ) : Prop :=
  ∃ F : (ℕ → Bool) → List Bool, Net F s ∧ ∀ a, F (D.w a) = [b a]

lemma Bl.mono {D : Dom} {b : D.α → Bool} {s t : ℕ} (h : Bl D b s) (hst : s ≤ t) : Bl D b t := by
  obtain ⟨F, h1, h2⟩ := h
  exact ⟨F, h1.mono hst, h2⟩

lemma Bl.congr {D : Dom} {b c : D.α → Bool} {s : ℕ} (h : Bl D b s) (e : ∀ a, c a = b a) :
    Bl D c s := by
  have : c = b := funext e
  rw [this]; exact h

lemma Bl.const (D : Dom) (v : Bool) : Bl D (fun _ => v) 1 :=
  ⟨fun _ => [v], Net.const v, fun _ => rfl⟩

lemma Bl.input (D : Dom) (i : ℕ) : Bl D (fun a => D.w a i) 1 :=
  ⟨fun x => [x i], Net.input i, fun _ => rfl⟩

lemma Bl.not {D : Dom} {b : D.α → Bool} {s : ℕ} (h : Bl D b s) : Bl D (fun a => !(b a)) (s + 3) := by
  obtain ⟨F, h1, h2⟩ := h
  have h3 : Net (fun x => [(F x).getD 0 false]) (s + 1) := Net.get h1 0
  exact ⟨_, Net.not (a := fun x => (F x).getD 0 false) h3, fun a => by simp [h2 a]⟩

lemma Bl.and {D : Dom} {b c : D.α → Bool} {s t : ℕ} (h : Bl D b s) (k : Bl D c t) :
    Bl D (fun a => b a && c a) (s + t + 5) := by
  obtain ⟨F, h1, h2⟩ := h
  obtain ⟨G, k1, k2⟩ := k
  exact ⟨_, (Net.and (Net.get h1 0) (Net.get k1 0)).mono (by omega), fun a => by
    simp [h2 a, k2 a]⟩

lemma Bl.or {D : Dom} {b c : D.α → Bool} {s t : ℕ} (h : Bl D b s) (k : Bl D c t) :
    Bl D (fun a => b a || c a) (s + t + 5) := by
  obtain ⟨F, h1, h2⟩ := h
  obtain ⟨G, k1, k2⟩ := k
  exact ⟨_, (Net.or (Net.get h1 0) (Net.get k1 0)).mono (by omega), fun a => by
    simp [h2 a, k2 a]⟩

lemma Bl.any {D : Dom} {γ : Type} (l : List γ) (b : γ → D.α → Bool) (s : ℕ)
    (h : ∀ c ∈ l, Bl D (b c) s) : Bl D (fun a => l.any (fun c => b c a)) (l.length * (s + 6) + 1) := by
  induction l with
  | nil => exact Bl.mono (Bl.const D false) (by omega)
  | cons c l ih =>
    have := Bl.or (h c (by simp)) (ih fun d hd => h d (by simp [hd]))
    refine (this.congr fun a => by simp).mono ?_
    simp only [List.length_cons, Nat.add_mul]; omega

/-- The joint netlist of finitely many Boolean functions. -/
lemma net_joint {D : Dom} (M : ℕ) (b : ℕ → D.α → Bool) (s : ℕ) (h : ∀ p < M, Bl D (b p) s) :
    ∃ F : (ℕ → Bool) → List Bool, Net F (M * s) ∧
      ∀ a, F (D.w a) = List.ofFn (fun p : Fin M => b p a) := by
  choose F hF1 hF2 using fun p : Fin M => h p p.2
  have : ∀ p : Fin M, Net (fun x => [(F p x).getD 0 false]) (s + 1) := fun p => Net.get (hF1 p) 0
  have := Net.flatMap (List.finRange M) (fun p x => F p x) s (fun p _ => hF1 p)
  rw [List.length_finRange] at this
  refine ⟨_, this, fun a => ?_⟩
  simp [hF2, List.ofFn_eq_map, List.map_eq_flatMap]

/-! ## Polynomial bounds in a size parameter -/

def PB {I : Type} (z : I → ℕ) (g : I → ℕ) : Prop := ∃ c d : ℕ, ∀ i, g i ≤ c * (z i + 1) ^ d

lemma PB.le {I : Type} {z g h : I → ℕ} (hh : PB z h) (e : ∀ i, g i ≤ h i) : PB z g := by
  obtain ⟨c, d, k⟩ := hh
  exact ⟨c, d, fun i => (e i).trans (k i)⟩

lemma PB.const {I : Type} (z : I → ℕ) (n : ℕ) : PB z (fun _ => n) := ⟨n, 0, fun i => by simp⟩

lemma PB.self {I : Type} (z : I → ℕ) : PB z z := ⟨1, 1, fun i => by simp⟩

lemma PB.add {I : Type} {z g h : I → ℕ} (a : PB z g) (b : PB z h) : PB z (fun i => g i + h i) := by
  obtain ⟨c, d, k⟩ := a
  obtain ⟨c', d', k'⟩ := b
  refine ⟨c + c', d + d', fun i => ?_⟩
  have h1 : (z i + 1) ^ d ≤ (z i + 1) ^ (d + d') := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : (z i + 1) ^ d' ≤ (z i + 1) ^ (d + d') := Nat.pow_le_pow_right (by omega) (by omega)
  rw [Nat.add_mul]
  exact add_le_add ((k i).trans (Nat.mul_le_mul_left _ h1)) ((k' i).trans (Nat.mul_le_mul_left _ h2))

lemma PB.mul {I : Type} {z g h : I → ℕ} (a : PB z g) (b : PB z h) : PB z (fun i => g i * h i) := by
  obtain ⟨c, d, k⟩ := a
  obtain ⟨c', d', k'⟩ := b
  refine ⟨c * c', d + d', fun i => ?_⟩
  calc g i * h i ≤ (c * (z i + 1) ^ d) * (c' * (z i + 1) ^ d') := Nat.mul_le_mul (k i) (k' i)
    _ = c * c' * (z i + 1) ^ (d + d') := by rw [pow_add]; ring

lemma PB.pow {I : Type} {z g : I → ℕ} (a : PB z g) (n : ℕ) : PB z (fun i => g i ^ n) := by
  induction n with
  | zero => simpa using PB.const z 1
  | succ n ih => simpa [pow_succ] using PB.mul ih a

lemma PB.comp {I J : Type} {z g : I → ℕ} (a : PB z g) (f : J → I) :
    PB (fun j => z (f j)) (fun j => g (f j)) := by
  obtain ⟨c, d, k⟩ := a
  exact ⟨c, d, fun j => k (f j)⟩

/-- A polynomially bounded function applied to a polynomially bounded argument. -/
lemma PB.polyBound {I : Type} {z g : I → ℕ} {s : ℕ → ℕ} (hs : PolyBound s) (a : PB z g)
    {h : I → ℕ} (e : ∀ i, h i ≤ s (g i)) : PB z h := by
  obtain ⟨P, hP⟩ := hs
  have key : PB z (fun i => P.eval (g i)) := by
    clear hP e
    induction P using Polynomial.induction_on' with
    | add p q hp hq => simpa using PB.add hp hq
    | monomial n c => simpa [Polynomial.eval_monomial] using PB.mul (PB.const z c) (PB.pow a n)
  exact PB.le key fun i => (e i).trans (hP _)

/-! ## Polynomial families of Boolean functions and strings -/

variable {I J : Type} {D : I → Dom} {z : I → ℕ}

def PBl (D : I → Dom) (z : I → ℕ) (b : ∀ i, (D i).α → Bool) : Prop :=
  ∃ s : I → ℕ, PB z s ∧ ∀ i, Bl (D i) (b i) (s i)

def PS (D : I → Dom) (z : I → ℕ) (f : ∀ i, (D i).α → Bits) : Prop :=
  ∃ M s : I → ℕ, PB z M ∧ PB z s ∧ ∀ i, (∀ a, (f i a).length ≤ M i) ∧
    ∀ p, Bl (D i) (fun a => decide (p < (f i a).length)) (s i) ∧
      Bl (D i) (fun a => (f i a).getD p false) (s i)

lemma PBl.congr {b c : ∀ i, (D i).α → Bool} (h : PBl D z b) (e : ∀ i a, c i a = b i a) :
    PBl D z c := by
  have : c = b := funext fun i => funext (e i)
  rw [this]; exact h

lemma PS.congr {f g : ∀ i, (D i).α → Bits} (h : PS D z f) (e : ∀ i a, g i a = f i a) :
    PS D z g := by
  have : g = f := funext fun i => funext (e i)
  rw [this]; exact h

lemma PS.reindex {f : ∀ i, (D i).α → Bits} (h : PS D z f) (g : J → I) :
    PS (fun j => D (g j)) (fun j => z (g j)) (fun j => f (g j)) := by
  obtain ⟨M, s, hM, hs, k⟩ := h
  exact ⟨fun j => M (g j), fun j => s (g j), PB.comp hM g, PB.comp hs g, fun j => k (g j)⟩

lemma PBl.const (v : I → Bool) : PBl D z (fun i _ => v i) :=
  ⟨fun _ => 1, PB.const z 1, fun i => Bl.const (D i) (v i)⟩

lemma PBl.not {b : ∀ i, (D i).α → Bool} (h : PBl D z b) : PBl D z (fun i a => !(b i a)) := by
  obtain ⟨s, hs, k⟩ := h
  exact ⟨_, PB.add hs (PB.const z 3), fun i => Bl.not (k i)⟩

lemma PBl.and {b c : ∀ i, (D i).α → Bool} (h : PBl D z b) (h' : PBl D z c) :
    PBl D z (fun i a => b i a && c i a) := by
  obtain ⟨s, hs, k⟩ := h
  obtain ⟨t, ht, l⟩ := h'
  exact ⟨_, PB.add (PB.add hs ht) (PB.const z 5), fun i => Bl.and (k i) (l i)⟩

lemma PBl.or {b c : ∀ i, (D i).α → Bool} (h : PBl D z b) (h' : PBl D z c) :
    PBl D z (fun i a => b i a || c i a) := by
  obtain ⟨s, hs, k⟩ := h
  obtain ⟨t, ht, l⟩ := h'
  exact ⟨_, PB.add (PB.add hs ht) (PB.const z 5), fun i => Bl.or (k i) (l i)⟩

lemma PBl.ite {b c d : ∀ i, (D i).α → Bool} (h : PBl D z b) (h1 : PBl D z c) (h2 : PBl D z d) :
    PBl D z (fun i a => if b i a then c i a else d i a) :=
  PBl.congr (PBl.or (PBl.and h h1) (PBl.and (PBl.not h) h2)) fun i a => by
    cases b i a <;> simp

lemma PBl.any {T : I → ℕ} (hT : PB z T) {b : ∀ i, ℕ → (D i).α → Bool}
    (h : PBl (fun j : Σ i, Fin (T i) => D j.1) (fun j => z j.1) (fun j a => b j.1 j.2.val a)) :
    PBl D z (fun i a => (List.range (T i)).any (fun l => b i l a)) := by
  obtain ⟨s, ⟨c, d, hs⟩, k⟩ := h
  have : PB z (fun i => c * (z i + 1) ^ d) :=
    PB.mul (PB.const z c) (PB.pow (PB.add (PB.self z) (PB.const z 1)) d)
  refine ⟨fun i => T i * (c * (z i + 1) ^ d + 6) + 1,
    PB.add (PB.mul hT (PB.add this (PB.const z 6))) (PB.const z 1), fun i => ?_⟩
  have := Bl.any (D := D i) (List.range (T i)) (b i) (c * (z i + 1) ^ d) (fun l hl => by
    have hl' := List.mem_range.1 hl
    exact (k ⟨i, ⟨l, hl'⟩⟩).mono (hs ⟨i, ⟨l, hl'⟩⟩))
  simpa using this

lemma PBl.all {T : I → ℕ} (hT : PB z T) {b : ∀ i, ℕ → (D i).α → Bool}
    (h : PBl (fun j : Σ i, Fin (T i) => D j.1) (fun j => z j.1) (fun j a => b j.1 j.2.val a)) :
    PBl D z (fun i a => (List.range (T i)).all (fun l => b i l a)) :=
  PBl.congr (PBl.not (PBl.any (b := fun i l a => !(b i l a)) hT (PBl.not h))) fun i a => by
    rw [List.any_eq_not_all_not]; simp

lemma PS.has {f : ∀ i, (D i).α → Bits} (h : PS D z f) (p : I → ℕ) :
    PBl D z (fun i a => decide (p i < (f i a).length)) := by
  obtain ⟨M, s, _, hs, k⟩ := h
  exact ⟨s, hs, fun i => ((k i).2 (p i)).1⟩

lemma PS.bit {f : ∀ i, (D i).α → Bits} (h : PS D z f) (p : I → ℕ) :
    PBl D z (fun i a => (f i a).getD (p i) false) := by
  obtain ⟨M, s, _, hs, k⟩ := h
  exact ⟨s, hs, fun i => ((k i).2 (p i)).2⟩

lemma PS.width {f : ∀ i, (D i).α → Bits} (h : PS D z f) :
    ∃ M : I → ℕ, PB z M ∧ ∀ i a, (f i a).length ≤ M i := by
  obtain ⟨M, _, hM, _, k⟩ := h
  exact ⟨M, hM, fun i => (k i).1⟩

/-- Build a string from its presence and data bits. -/
lemma PS.mk {f : ∀ i, (D i).α → Bits} {M : I → ℕ} (hM : PB z M) (hlen : ∀ i a, (f i a).length ≤ M i)
    (h1 : PBl (fun j : I × ℕ => D j.1) (fun j => z j.1 + j.2)
      (fun j a => decide (j.2 < (f j.1 a).length)))
    (h2 : PBl (fun j : I × ℕ => D j.1) (fun j => z j.1 + j.2)
      (fun j a => (f j.1 a).getD j.2 false)) : PS D z f := by
  obtain ⟨s, ⟨c, d, hs⟩, k⟩ := h1
  obtain ⟨t, ⟨c', d', ht⟩, l⟩ := h2
  have e : ∀ (c d : ℕ), PB z (fun i => c * (z i + M i + 1) ^ d) := fun c d =>
    PB.mul (PB.const z c) (PB.pow (PB.add (PB.add (PB.self z) hM) (PB.const z 1)) d)
  refine ⟨M, fun i => c * (z i + M i + 1) ^ d + c' * (z i + M i + 1) ^ d' + 1, hM,
    PB.add (PB.add (e c d) (e c' d')) (PB.const z 1), fun i => ⟨hlen i, fun p => ?_⟩⟩
  by_cases hp : p < M i
  · have a1 : s (i, p) ≤ c * (z i + p + 1) ^ d := hs (i, p)
    have a2 : t (i, p) ≤ c' * (z i + p + 1) ^ d' := ht (i, p)
    have b1 : c * (z i + p + 1) ^ d ≤ c * (z i + M i + 1) ^ d :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    have b2 : c' * (z i + p + 1) ^ d' ≤ c' * (z i + M i + 1) ^ d' :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    constructor
    · exact (k (i, p)).mono (Nat.le_succ_of_le (le_add_right (a1.trans b1)))
    · exact (l (i, p)).mono (Nat.le_succ_of_le (le_add_left (a2.trans b2)))
  · have hl : ∀ a, (f i a).length ≤ p := fun a => (hlen i a).trans (by omega)
    constructor
    · refine ((Bl.const (D i) false).congr fun a => ?_).mono (Nat.le_add_left 1 _)
      have := hl a; simp; omega
    · refine ((Bl.const (D i) false).congr fun a => ?_).mono (Nat.le_add_left 1 _)
      rw [List.getD_eq_default _ _ (hl a)]

lemma getD_take (v : Bits) (c p : ℕ) :
    (v.take c).getD p false = (decide (p < c) && v.getD p false) := by
  by_cases h : p < c
  · simp [List.getD_eq_getElem?_getD, h]
  · simp only [h, decide_false, Bool.false_and]
    rw [List.getD_eq_default _ _ (by simp; omega)]

lemma getD_drop (v : Bits) (c p : ℕ) : (v.drop c).getD p false = v.getD (c + p) false := by
  simp [List.getD_eq_getElem?_getD]

lemma pb_pos_fst {g : I → ℕ} (h : PB z g) : PB (fun j : I × ℕ => z j.1 + j.2) (fun j => g j.1) := by
  obtain ⟨c, d, k⟩ := h
  exact ⟨c, d, fun j => (k j.1).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.le_add_right _ _)) _))⟩

lemma PBl.pos {b : ∀ i, (D i).α → Bool} (h : PBl D z b) :
    PBl (fun j : I × ℕ => D j.1) (fun j => z j.1 + j.2) (fun j => b j.1) := by
  obtain ⟨s, ⟨c, d, hs⟩, k⟩ := h
  exact ⟨fun j => s j.1, ⟨c, d, fun j => (hs j.1).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.le_add_right _ _)) _))⟩,
    fun j => k j.1⟩

lemma PS.pos {f : ∀ i, (D i).α → Bits} (h : PS D z f) :
    PS (fun j : I × ℕ => D j.1) (fun j => z j.1 + j.2) (fun j => f j.1) := by
  obtain ⟨M, s, hM, hs, k⟩ := h
  exact ⟨fun j => M j.1, fun j => s j.1, pb_pos_fst hM, pb_pos_fst hs, fun j => k j.1⟩

lemma PS.const (v : I → Bits) {M : I → ℕ} (hM : PB z M) (h : ∀ i, (v i).length ≤ M i) :
    PS D z (fun i _ => v i) := by
  refine PS.mk hM (fun i _ => h i) ?_ ?_
  · exact PBl.const (D := fun j : I × ℕ => D j.1) (fun j => decide (j.2 < (v j.1).length))
  · exact PBl.const (D := fun j : I × ℕ => D j.1) (fun j => (v j.1).getD j.2 false)

lemma PS.nil : PS D z (fun _ _ => []) := PS.const (fun _ => []) (PB.const z 0) (fun _ => le_rfl)

lemma PS.ite {b : ∀ i, (D i).α → Bool} {f g : ∀ i, (D i).α → Bits} (h : PBl D z b)
    (hf : PS D z f) (hg : PS D z g) : PS D z (fun i a => if b i a then f i a else g i a) := by
  obtain ⟨M, hM, k⟩ := hf.width
  obtain ⟨M', hM', k'⟩ := hg.width
  refine PS.mk (PB.add hM hM') (fun i a => ?_) ?_ ?_
  · split
    · exact (k i a).trans (by omega)
    · exact (k' i a).trans (by omega)
  · refine PBl.congr (PBl.ite h.pos (hf.pos.has (fun j => j.2)) (hg.pos.has (fun j => j.2)))
      fun j a => ?_
    cases b j.1 a <;> simp
  · refine PBl.congr (PBl.ite h.pos (hf.pos.bit (fun j => j.2)) (hg.pos.bit (fun j => j.2)))
      fun j a => ?_
    cases b j.1 a <;> simp

lemma PS.take {f : ∀ i, (D i).α → Bits} (hf : PS D z f) (c : I → ℕ) :
    PS D z (fun i a => (f i a).take (c i)) := by
  obtain ⟨M, hM, k⟩ := hf.width
  refine PS.mk hM (fun i a => (List.length_take_le' _ _).trans (k i a)) ?_ ?_
  · refine PBl.congr (PBl.and (PBl.const (D := fun j : I × ℕ => D j.1)
      (fun j => decide (j.2 < c j.1))) (hf.pos.has (fun j => j.2))) fun j a => ?_
    simp
  · refine PBl.congr (PBl.and (PBl.const (D := fun j : I × ℕ => D j.1)
      (fun j => decide (j.2 < c j.1))) (hf.pos.bit (fun j => j.2))) fun j a => ?_
    exact getD_take _ _ _

lemma PS.drop {f : ∀ i, (D i).α → Bits} (hf : PS D z f) (c : I → ℕ) :
    PS D z (fun i a => (f i a).drop (c i)) := by
  obtain ⟨M, hM, k⟩ := hf.width
  refine PS.mk hM (fun i a => ?_) ?_ ?_
  · have := k i a; simp; omega
  · refine PBl.congr (hf.pos.has (fun j => c j.1 + j.2)) fun j a => ?_
    rw [List.length_drop, decide_eq_decide]; omega
  · refine PBl.congr (hf.pos.bit (fun j => c j.1 + j.2)) fun j a => ?_
    exact getD_drop _ _ _

lemma getD_append_split (u v : Bits) (p : ℕ) :
    (u ++ v).getD p false =
      if p < u.length then u.getD p false else v.getD (p - u.length) false := by
  split
  · rename_i h; rw [List.getD_append _ _ _ _ h]
  · rw [List.getD_append_right _ _ _ _ (by omega)]

/-- `|f a| = l`. -/
lemma PS.isLen {f : ∀ i, (D i).α → Bits} (hf : PS D z f) (l : I → ℕ) :
    PBl D z (fun i a => decide ((f i a).length = l i)) := by
  refine PBl.congr (PBl.and (PBl.or (PBl.const (D := D) (fun i => decide (l i = 0)))
    (hf.has (fun i => l i - 1))) (PBl.not (hf.has l))) fun i a => ?_
  rw [Bool.eq_iff_iff]; simp; omega

lemma any_eq_at {n m : ℕ} (hm : m < n) (g : ℕ → Bool) :
    (List.range n).any (fun l => decide (m = l) && g l) = g m := by
  rw [Bool.eq_iff_iff, List.any_eq_true]
  constructor
  · rintro ⟨l, _, h⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rw [h.1]; exact h.2
  · intro h
    exact ⟨m, List.mem_range.2 hm, by simp [h]⟩

lemma PS.append {f g : ∀ i, (D i).α → Bits} (hf : PS D z f) (hg : PS D z g) :
    PS D z (fun i a => f i a ++ g i a) := by
  obtain ⟨M, hM, k⟩ := hf.width
  obtain ⟨M', hM', k'⟩ := hg.width
  have hT : PB (fun j : I × ℕ => z j.1 + j.2) (fun j => M j.1 + 1) :=
    PB.add (pb_pos_fst hM) (PB.const _ 1)
  -- index (position, split)
  let ix : (Σ j : I × ℕ, Fin (M j.1 + 1)) → I := fun x => x.1.1
  have split : ∀ (b : ∀ i, ℕ → ℕ → (D i).α → Bool),
      PBl (fun x : Σ j : I × ℕ, Fin (M j.1 + 1) => D x.1.1) (fun x => z x.1.1 + x.1.2)
        (fun x a => b x.1.1 x.1.2 x.2.val a) →
      PBl (fun j : I × ℕ => D j.1) (fun j => z j.1 + j.2)
        (fun j a => b j.1 j.2 (f j.1 a).length a) := by
    intro b hb
    have e : PBl (fun x : Σ j : I × ℕ, Fin (M j.1 + 1) => D x.1.1) (fun x => z x.1.1 + x.1.2)
        (fun x a => decide ((f x.1.1 a).length = x.2.val)) :=
      PS.isLen (D := fun x : Σ j : I × ℕ, Fin (M j.1 + 1) => D x.1.1)
        (z := fun x => z x.1.1 + x.1.2) (f := fun x => f x.1.1)
        (PS.reindex (PS.pos hf) (fun x : Σ j : I × ℕ, Fin (M j.1 + 1) => x.1)) (fun x => x.2.val)
    refine PBl.congr (PBl.any (D := fun j : I × ℕ => D j.1) (z := fun j => z j.1 + j.2)
      (b := fun j l a => decide ((f j.1 a).length = l) && b j.1 j.2 l a) hT
      (PBl.and e hb)) fun j a => ?_
    exact (any_eq_at (Nat.lt_succ_of_le (k j.1 a)) (fun l => b j.1 j.2 l a)).symm
  have pfst : ∀ x : Σ j : I × ℕ, Fin (M j.1 + 1), x.1.2 ≤ z x.1.1 + x.1.2 := fun x => by omega
  let E : (Σ j : I × ℕ, Fin (M j.1 + 1)) → I × ℕ := fun x => x.1
  refine PS.mk (PB.add hM hM') (fun i a => by
    rw [List.length_append]; exact add_le_add (k i a) (k' i a)) ?_ ?_
  · refine PBl.congr (split (fun i p l a => decide (p < l) || decide (p - l < (g i a).length)) ?_)
      fun j a => ?_
    · refine PBl.or (PBl.const (D := fun x : Σ j : I × ℕ, Fin (M j.1 + 1) => D x.1.1)
        (fun x => decide (x.1.2 < x.2.val))) ?_
      exact PS.has (D := fun x : Σ j : I × ℕ, Fin (M j.1 + 1) => D x.1.1)
        (z := fun x => z x.1.1 + x.1.2) (f := fun x => g x.1.1)
        (PS.reindex (PS.pos hg) E) (fun x => x.1.2 - x.2.val)
    · rw [Bool.eq_iff_iff]; simp; omega
  · refine PBl.congr (split (fun i p l a => if decide (p < l) then (f i a).getD p false
      else (g i a).getD (p - l) false) ?_) fun j a => ?_
    · refine PBl.ite (PBl.const (D := fun x : Σ j : I × ℕ, Fin (M j.1 + 1) => D x.1.1)
        (fun x => decide (x.1.2 < x.2.val))) ?_ ?_
      · exact PS.bit (D := fun x : Σ j : I × ℕ, Fin (M j.1 + 1) => D x.1.1)
          (z := fun x => z x.1.1 + x.1.2) (f := fun x => f x.1.1)
          (PS.reindex (PS.pos hf) E) (fun x => x.1.2)
      · exact PS.bit (D := fun x : Σ j : I × ℕ, Fin (M j.1 + 1) => D x.1.1)
          (z := fun x => z x.1.1 + x.1.2) (f := fun x => g x.1.1)
          (PS.reindex (PS.pos hg) E) (fun x => x.1.2 - x.2.val)
    · rw [getD_append_split]; simp

/-! ## The input string -/

def Dom.str (n : ℕ) : Dom :=
  ⟨{x : Bits // x.length = n}, fun a m => a.1.getD m false, n, fun a m h =>
    List.getD_eq_default _ _ (by rw [a.2]; exact h)⟩

lemma PS.input {n : I → ℕ} (hn : PB z n) :
    PS (fun i => Dom.str (n i)) z (fun _ a => a.1) := by
  refine PS.mk hn (fun i a => le_of_eq a.2) ?_ ?_
  · refine PBl.congr (PBl.const (D := fun j : I × ℕ => Dom.str (n j.1))
      (fun j => decide (j.2 < n j.1))) fun j a => ?_
    show decide (j.2 < a.1.length) = decide (j.2 < n j.1)
    rw [a.2]
  · exact ⟨fun _ => 1, PB.const _ 1, fun j => Bl.input (Dom.str (n j.1)) j.2⟩

/-! ## `packOne` and the parser -/

lemma getD_packOne' (w : Bits) (p : ℕ) :
    (packOne w).getD p false =
      if p % 2 = 0 then decide (p / 2 < w.length) else w.getD (p / 2) false := by
  rcases Nat.even_or_odd' p with ⟨k, rfl | rfl⟩
  · rw [getD_packOne_even]
    simp
  · rw [getD_packOne_odd]
    have h1 : (2 * k + 1) % 2 = 1 := by omega
    have h2 : (2 * k + 1) / 2 = k := by omega
    simp [h1, h2]

lemma PS.packOne {f : ∀ i, (D i).α → Bits} (hf : PS D z f) :
    PS D z (fun i a => TightPQRepetition.Main.packOne (f i a)) := by
  obtain ⟨M, hM, k⟩ := hf.width
  refine PS.mk (PB.add (PB.add hM hM) (PB.const z 1)) (fun i a => ?_) ?_ ?_
  · rw [length_packOne]; have := k i a; omega
  · refine PBl.congr (PBl.or (PBl.const (D := fun j : I × ℕ => D j.1)
      (fun j => decide (j.2 = 0))) (hf.pos.has (fun j => (j.2 - 1) / 2))) fun j a => ?_
    rw [length_packOne, Bool.eq_iff_iff]; simp; omega
  · refine PBl.congr (PBl.ite (PBl.const (D := fun j : I × ℕ => D j.1)
      (fun j => decide (j.2 % 2 = 0))) (hf.pos.has (fun j => j.2 / 2))
      (hf.pos.bit (fun j => j.2 / 2))) fun j a => ?_
    rw [getD_packOne']; simp

/-- Is there a complete item? -/
def hasS : Bits → Bool
  | false :: _ => true
  | true :: _ :: r => hasS r
  | _ => false

def headS : Bits → Bits
  | true :: b :: r => if hasS r then b :: headS r else []
  | _ => []

def tailS : Bits → Bits
  | false :: r => r
  | true :: _ :: r => tailS r
  | _ => []

lemma unpackAux_eq : ∀ (x cur : Bits),
    unpackAux x cur = if hasS x then (cur.reverse ++ headS x) :: unpackAux (tailS x) [] else []
  | [], cur => by simp [unpackAux, hasS]
  | false :: r, cur => by simp [unpackAux, hasS, headS, tailS]
  | [true], cur => by simp [unpackAux, hasS]
  | true :: b :: r, cur => by
    rw [unpackAux, unpackAux_eq r (b :: cur)]
    simp only [hasS, headS, tailS]
    split
    · simp
    · rfl

lemma unpack_eq (x : Bits) : unpack x = if hasS x then headS x :: unpack (tailS x) else [] := by
  simpa [unpack] using unpackAux_eq x []

lemma headS_of_not : ∀ x : Bits, hasS x = false → headS x = [] ∧ tailS x = []
  | [], _ => by simp [headS, tailS]
  | false :: r, h => by simp [hasS] at h
  | [true], _ => by simp [headS, tailS]
  | true :: b :: r, h => by
    simp only [hasS] at h
    simp [headS, tailS, h, (headS_of_not r h).2]

lemma headD_unpack (x : Bits) : (unpack x).headD [] = headS x := by
  rw [unpack_eq]
  split
  · rfl
  · rename_i h; simp [(headS_of_not x (by simpa using h)).1]

lemma unpack_tailS (x : Bits) : unpack (tailS x) = (unpack x).tail := by
  conv_rhs => rw [unpack_eq]
  split
  · rfl
  · rename_i h; simp [(headS_of_not x (by simpa using h)).2, unpack, unpackAux]

lemma unpack_iterate (k : ℕ) (x : Bits) : unpack (tailS^[k] x) = (unpack x).drop k := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, unpack_tailS, List.drop_tail]

lemma item_eq (k : ℕ) (x : Bits) : headS (tailS^[k] x) = (unpack x).getD k [] := by
  rw [← headD_unpack, unpack_iterate]
  simp [List.getD_eq_getElem?_getD, List.headD_eq_head?_getD, List.head?_drop]

lemma hasS_eq (x : Bits) : hasS x = decide (0 < (unpack x).length) := by
  rw [unpack_eq]; cases hasS x <;> simp

lemma has_item_eq (k : ℕ) (x : Bits) : hasS (tailS^[k] x) = decide (k < (unpack x).length) := by
  rw [hasS_eq, unpack_iterate, List.length_drop, decide_eq_decide]; omega

/-- The first marker that is `false` is at position `2 i`. -/
def foundAt (x : Bits) (i : ℕ) : Bool :=
  decide (2 * i < x.length) && !(x.getD (2 * i) false) &&
    (List.range i).all (fun l => x.getD (2 * l) false)

lemma foundAt_zero (x : Bits) : foundAt (false :: x) 0 = true := by simp [foundAt]

lemma foundAt_cons (b : Bool) (r : Bits) (i : ℕ) :
    foundAt (true :: b :: r) (i + 1) = foundAt r i := by
  have e : ∀ l, (true :: b :: r).getD (2 * (l + 1)) false = r.getD (2 * l) false := by
    intro l
    have : 2 * (l + 1) = 2 * l + 1 + 1 := by omega
    rw [this]; simp
  unfold foundAt
  rw [e, List.range_succ_eq_map, List.all_cons, List.all_map]
  have h1 : decide (2 * (i + 1) < (true :: b :: r).length) = decide (2 * i < r.length) := by
    rw [decide_eq_decide]; simp; omega
  have h2 : ((fun l => (true :: b :: r).getD (2 * l) false) ∘ Nat.succ) =
      fun l => r.getD (2 * l) false := by
    funext l; exact e l
  rw [h1, h2]; simp

lemma foundAt_iff : ∀ (x : Bits) (i : ℕ),
    foundAt x i = true ↔ hasS x = true ∧ i = (headS x).length
  | [], i => by simp [foundAt, hasS]
  | false :: r, i => by
    cases i with
    | zero => simp [foundAt_zero, hasS, headS]
    | succ i =>
      have : foundAt (false :: r) (i + 1) = false := by
        unfold foundAt
        have : (List.range (i + 1)).all (fun l => (false :: r).getD (2 * l) false) = false := by
          rw [List.all_eq_false]
          exact ⟨0, by simp, by simp⟩
        rw [this, Bool.and_false]
      simp [this, headS]
  | [true], i => by
    cases i with
    | zero => simp [foundAt, hasS]
    | succ i => simp [foundAt, hasS]
  | true :: b :: r, i => by
    cases i with
    | zero =>
      have : foundAt (true :: b :: r) 0 = false := by simp [foundAt]
      simp only [this, hasS, headS, Bool.false_eq_true, false_iff, not_and]
      intro h
      simp [h]
    | succ i =>
      rw [foundAt_cons, foundAt_iff r i]
      simp only [hasS, headS]
      constructor
      · rintro ⟨h1, h2⟩; simp [h1, h2]
      · rintro ⟨h1, h2⟩; simp [h1] at h2; exact ⟨h1, h2⟩

lemma headS_tailS_spec : ∀ x : Bits, hasS x = true →
    x = TightPQRepetition.Main.packOne (headS x) ++ tailS x
  | [], h => by simp [hasS] at h
  | false :: r, _ => by simp [headS, tailS, TightPQRepetition.Main.packOne]
  | [true], h => by simp [hasS] at h
  | true :: b :: r, h => by
    simp only [hasS] at h
    simp only [headS, tailS, h, if_true]
    conv_lhs => rw [headS_tailS_spec r h]
    simp [TightPQRepetition.Main.packOne]

lemma headS_length_lt (x : Bits) (h : hasS x = true) : 2 * (headS x).length < x.length := by
  have := congrArg List.length (headS_tailS_spec x h)
  rw [List.length_append, length_packOne] at this
  omega

lemma length_headS_le (x : Bits) : (headS x).length ≤ x.length := by
  cases h : hasS x
  · simp [(headS_of_not x h).1]
  · have := headS_length_lt x h; omega

lemma length_tailS_le (x : Bits) : (tailS x).length ≤ x.length := by
  cases h : hasS x
  · simp [(headS_of_not x h).2]
  · have := congrArg List.length (headS_tailS_spec x h)
    rw [List.length_append] at this
    omega

lemma any_found (x : Bits) {M : ℕ} (hM : x.length ≤ M) (g : ℕ → Bool) :
    (List.range M).any (fun i => foundAt x i && g i) = (hasS x && g (headS x).length) := by
  rw [Bool.eq_iff_iff, List.any_eq_true]
  simp only [Bool.and_eq_true, foundAt_iff, List.mem_range]
  constructor
  · rintro ⟨i, _, ⟨h1, rfl⟩, h3⟩; exact ⟨h1, h3⟩
  · rintro ⟨h1, h2⟩
    have := headS_length_lt x h1
    exact ⟨_, by omega, ⟨h1, rfl⟩, h2⟩

lemma PBl.foundAt {f : ∀ i, (D i).α → Bits} (hf : PS D z f) (c : I → ℕ) (hc : PB z c) :
    PBl D z (fun i a => foundAt (f i a) (c i)) := by
  refine PBl.and (PBl.and (hf.has (fun i => 2 * c i)) (PBl.not (hf.bit (fun i => 2 * c i)))) ?_
  refine PBl.all (b := fun i l a => (f i a).getD (2 * l) false) hc ?_
  exact PS.bit (PS.reindex hf (fun x : Σ i, Fin (c i) => x.1)) (fun x => 2 * x.2.val)

/-- A search over the possible positions of the first terminator. -/
lemma PBl.anyFound {f : ∀ i, (D i).α → Bits} (hf : PS D z f)
    (g : ∀ i, ℕ → (D i).α → Bool)
    (hg : ∀ M : I → ℕ, PB z M →
      PBl (fun x : Σ i, Fin (M i) => D x.1) (fun x => z x.1) (fun x a => g x.1 x.2.val a)) :
    PBl D z (fun i a => hasS (f i a) && g i (headS (f i a)).length a) := by
  obtain ⟨M, hM, k⟩ := hf.width
  have hfound : PBl (fun x : Σ i, Fin (M i) => D x.1) (fun x => z x.1)
      (fun x a => Dev.L37.foundAt (f x.1 a) x.2.val) := by
    obtain ⟨c, d, hb⟩ := hM
    have hf' : PS (fun x : Σ i, Fin (M i) => D x.1) (fun x => z x.1) (fun x => f x.1) :=
      PS.reindex hf (fun x : Σ i, Fin (M i) => x.1)
    refine PBl.foundAt (f := fun x : Σ i, Fin (M i) => f x.1) hf' (fun x => x.2.val)
      ⟨c, d, fun x => ?_⟩
    exact le_trans (le_of_lt x.2.2) (hb x.1)
  refine PBl.congr (PBl.any (b := fun i l a => Dev.L37.foundAt (f i a) l && g i l a) hM
    (PBl.and hfound (hg M hM))) fun i a => ?_
  exact (any_found (f i a) (k i a) (fun l => g i l a)).symm

lemma PBl.hasS {f : ∀ i, (D i).α → Bits} (hf : PS D z f) :
    PBl D z (fun i a => Dev.L37.hasS (f i a)) := by
  refine PBl.congr (PBl.anyFound hf (fun _ _ _ => true) fun M _ => ?_) fun i a => by simp
  exact PBl.const (D := fun x : Σ i, Fin (M i) => D x.1) (fun _ => true)

lemma PS.headS {f : ∀ i, (D i).α → Bits} (hf : PS D z f) :
    PS D z (fun i a => Dev.L37.headS (f i a)) := by
  obtain ⟨M, hM, k⟩ := hf.width
  have hpres : PBl (fun j : I × ℕ => D j.1) (fun j => z j.1 + j.2)
      (fun j a => decide (j.2 < (Dev.L37.headS (f j.1 a)).length)) := by
    refine PBl.congr (PBl.anyFound (f := fun j : I × ℕ => f j.1) hf.pos
      (fun j l _ => decide (j.2 < l)) fun M _ => ?_) fun j a => ?_
    · exact PBl.const (D := fun x : Σ j : I × ℕ, Fin (M j) => D x.1.1)
        (fun x => decide (x.1.2 < x.2.val))
    · cases h : Dev.L37.hasS (f j.1 a)
      · simp [(headS_of_not _ h).1]
      · simp
  refine PS.mk hM (fun i a => (length_headS_le _).trans (k i a)) hpres ?_
  refine PBl.congr (PBl.and hpres (hf.pos.bit (fun j => 2 * j.2 + 1))) fun j a => ?_
  have key : ∀ (x : Bits) (p : ℕ), (Dev.L37.headS x).getD p false =
      (decide (p < (Dev.L37.headS x).length) && x.getD (2 * p + 1) false) := by
    intro x p
    by_cases hp : p < (Dev.L37.headS x).length
    · have hh : Dev.L37.hasS x = true := by
        cases h : Dev.L37.hasS x
        · simp [(headS_of_not _ h).1] at hp
        · rfl
      simp only [hp, decide_true, Bool.true_and]
      conv_rhs => rw [headS_tailS_spec x hh]
      rw [List.getD_append _ _ _ _ (by rw [length_packOne]; omega), getD_packOne_odd]
    · simp only [hp, decide_false, Bool.false_and]
      rw [List.getD_eq_default _ _ (by omega)]
  exact key _ _

lemma PS.tailS {f : ∀ i, (D i).α → Bits} (hf : PS D z f) :
    PS D z (fun i a => Dev.L37.tailS (f i a)) := by
  obtain ⟨M, hM, k⟩ := hf.width
  have len : ∀ (x : Bits) (p : ℕ), decide (p < (Dev.L37.tailS x).length) =
      (Dev.L37.hasS x && decide (p + (2 * (Dev.L37.headS x).length + 1) < x.length)) := by
    intro x p
    cases h : Dev.L37.hasS x
    · simp [(headS_of_not _ h).2]
    · have := congrArg List.length (headS_tailS_spec x h)
      rw [List.length_append, length_packOne] at this
      rw [Bool.true_and, decide_eq_decide]; omega
  have bit : ∀ (x : Bits) (p : ℕ), (Dev.L37.tailS x).getD p false =
      (Dev.L37.hasS x && x.getD (p + (2 * (Dev.L37.headS x).length + 1)) false) := by
    intro x p
    cases h : Dev.L37.hasS x
    · simp [(headS_of_not _ h).2]
    · rw [Bool.true_and]
      conv_rhs => arg 1; rw [headS_tailS_spec x h]
      rw [List.getD_append_right _ _ _ _ (by rw [length_packOne]; omega), length_packOne]
      congr 1
      omega
  refine PS.mk hM (fun i a => (length_tailS_le _).trans (k i a)) ?_ ?_
  · refine PBl.congr (PBl.anyFound (f := fun j : I × ℕ => f j.1) hf.pos
      (fun j l a => decide (j.2 + (2 * l + 1) < (f j.1 a).length)) fun M _ => ?_)
      fun j a => len _ _
    exact PS.has (PS.reindex (PS.pos hf) (fun x : Σ j : I × ℕ, Fin (M j) => x.1))
      (fun x => x.1.2 + (2 * x.2.val + 1))
  · refine PBl.congr (PBl.anyFound (f := fun j : I × ℕ => f j.1) hf.pos
      (fun j l a => (f j.1 a).getD (j.2 + (2 * l + 1)) false) fun M _ => ?_)
      fun j a => bit _ _
    exact PS.bit (PS.reindex (PS.pos hf) (fun x : Σ j : I × ℕ, Fin (M j) => x.1))
      (fun x => x.1.2 + (2 * x.2.val + 1))

/-! ## Calling a given circuit family -/

lemma PBl.callBit {f : ∀ i, (D i).α → Bits} (hf : PS D z f) (g : I → Bits → Bits) (Mb s : I → ℕ)
    (hs : PB z s) (hb : ∀ i a, (f i a).length ≤ Mb i)
    (hg : ∀ i m, m ≤ Mb i → ComputedBySize (g i) m (s i)) (q : I → ℕ) :
    PBl D z (fun i a => (TightPQRepetition.Main.packOne (g i (f i a))).getD (q i) false) := by
  obtain ⟨M0, t, hM0, ht, k⟩ := id hf
  -- the effective width
  set M : I → ℕ := fun i => min (M0 i) (Mb i) with hMdef
  have hM : PB z M := PB.le hM0 fun i => Nat.min_le_left _ _
  have hlen : ∀ i a, (f i a).length ≤ M i := fun i a => le_min ((k i).1 a) (hb i a)
  have hone : ∀ (x : Σ i, Fin (M i + 1)), ∃ F : (ℕ → Bool) → List Bool,
      Net F (s x.1 * (s x.1 + 1)) ∧ ∀ y : Bits, y.length = x.2.val →
        (TightPQRepetition.Main.packOne (g x.1 y)).length ≤ s x.1 ∧
        ∀ j, (F (inp y)).getD j false = (TightPQRepetition.Main.packOne (g x.1 y)).getD j false :=
    fun x => net_of_computedBySize (hg x.1 _
      ((Nat.le_of_lt_succ x.2.2).trans (Nat.min_le_right _ _)))
  choose F hF hFv using hone
  have joint : ∀ i, ∃ G : (ℕ → Bool) → List Bool, Net G (M i * t i) ∧
      ∀ a, G ((D i).w a) = List.ofFn (fun p : Fin (M i) => (f i a).getD p false) := fun i =>
    net_joint (M i) (fun p a => (f i a).getD p false) (t i) (fun p _ => (((k i).2 p)).2)
  choose G hG hGv using joint
  have hrun : PBl (fun x : Σ i, Fin (M i + 1) => D x.1) (fun x => z x.1)
      (fun x a => (TightPQRepetition.Main.packOne (g x.1 (f x.1 a))).getD (q x.1) false &&
        decide ((f x.1 a).length = x.2.val)) := by
    have h1 : PBl (fun x : Σ i, Fin (M i + 1) => D x.1) (fun x => z x.1)
        (fun x a => (F x (fun j => (G x.1 ((D x.1).w a)).getD j false)).getD (q x.1) false) := by
      refine ⟨fun x => M x.1 * t x.1 + s x.1 * (s x.1 + 1) + 1,
        PB.comp (PB.add (PB.add (PB.mul hM ht) (PB.mul hs (PB.add hs (PB.const z 1))))
          (PB.const z 1)) (fun x : Σ i, Fin (M i + 1) => x.1), fun x => ?_⟩
      exact ⟨_, Net.get (Net.comp (hG x.1) (hF x)) (q x.1), fun a => rfl⟩
    have h2 : PBl (fun x : Σ i, Fin (M i + 1) => D x.1) (fun x => z x.1)
        (fun x a => decide ((f x.1 a).length = x.2.val)) :=
      PS.isLen (f := fun x : Σ i, Fin (M i + 1) => f x.1)
        (PS.reindex hf (fun x : Σ i, Fin (M i + 1) => x.1)) (fun x => x.2.val)
    refine PBl.congr (PBl.and h1 h2) fun x a => ?_
    by_cases h : (f x.1 a).length = x.2.val
    · simp only [h, decide_true, Bool.and_true]
      have e : (fun j => (G x.1 ((D x.1).w a)).getD j false) = inp (f x.1 a) := by
        funext j
        rw [hGv]
        unfold inp
        by_cases hj : j < M x.1
        · rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_ofFn]
        · rw [List.getD_eq_default _ _ (by simpa using hj),
            List.getD_eq_default _ _ ((hlen x.1 a).trans (by omega))]
      rw [e]
      exact ((hFv x _ h).2 _).symm
    · simp [h]
  refine PBl.congr (PBl.any (T := fun i => M i + 1) (b := fun i l a =>
    (TightPQRepetition.Main.packOne (g i (f i a))).getD (q i) false &&
      decide ((f i a).length = l)) (PB.add hM (PB.const z 1)) hrun) fun i a => ?_
  rw [Bool.eq_iff_iff, List.any_eq_true]
  constructor
  · intro h
    refine ⟨(f i a).length, List.mem_range.2 (Nat.lt_succ_of_le (hlen i a)), ?_⟩
    rw [h, decide_eq_true rfl]; rfl
  · rintro ⟨l, _, h⟩
    rw [Bool.and_eq_true] at h
    exact h.1

lemma PS.call {f : ∀ i, (D i).α → Bits} (hf : PS D z f) (g : I → Bits → Bits) (Mb s : I → ℕ)
    (hs : PB z s) (hb : ∀ i a, (f i a).length ≤ Mb i)
    (hg : ∀ i m, m ≤ Mb i → ComputedBySize (g i) m (s i)) :
    PS D z (fun i a => g i (f i a)) := by
  have hlenS : ∀ i a, (g i (f i a)).length ≤ s i := by
    intro i a
    obtain ⟨_, _, hsz⟩ := net_of_computedBySize (hg i _ (hb i a))
    have := (hsz _ rfl).1
    rw [length_packOne] at this; omega
  have key : ∀ (c : ℕ → ℕ),
      PBl (fun j : I × ℕ => D j.1) (fun j => z j.1 + j.2)
        (fun j a => (TightPQRepetition.Main.packOne (g j.1 (f j.1 a))).getD (c j.2) false) :=
    fun c => PBl.callBit (f := fun j : I × ℕ => f j.1) (PS.pos hf) (fun j => g j.1)
      (fun j => Mb j.1) (fun j => s j.1) (pb_pos_fst hs) (fun j a => hb j.1 a)
      (fun j m hm => hg j.1 m hm) (fun j => c j.2)
  refine PS.mk hs hlenS ?_ ?_
  · refine PBl.congr (key (fun p => 2 * p)) fun j a => ?_
    exact (getD_packOne_even _ _).symm
  · refine PBl.congr (key (fun p => 2 * p + 1)) fun j a => ?_
    exact (getD_packOne_odd _ _).symm

/-! ## Iteration -/

def code (W : ℕ) (v : Bits) : List Bool :=
  List.ofFn (fun p : Fin W => decide (p.val < v.length)) ++
    List.ofFn (fun p : Fin W => v.getD p.val false)

lemma length_code (W : ℕ) (v : Bits) : (code W v).length = 2 * W := by
  simp [code, two_mul]

lemma code_getD_pres (W : ℕ) (v : Bits) (p : ℕ) (h : p < W) :
    (code W v).getD p false = decide (p < v.length) := by
  unfold code
  rw [List.getD_append _ _ _ _ (by simpa using h), List.getD_eq_getElem _ _ (by simpa using h),
    List.getElem_ofFn]

lemma code_getD_data (W : ℕ) (v : Bits) (p : ℕ) (h : p < W) :
    (code W v).getD (W + p) false = v.getD p false := by
  unfold code
  rw [List.getD_append_right _ _ _ _ (by simp),
    List.getD_eq_getElem _ _ (by simpa using h), List.getElem_ofFn]
  simp

def Dom.ext (D : Dom) (W : ℕ) : Dom :=
  ⟨D.α × {v : Bits // v.length ≤ W},
    fun p m => if m < D.n then D.w p.1 m else (code W p.2.val).getD (m - D.n) false,
    D.n + 2 * W, fun p m h => by
      show (if m < D.n then D.w p.1 m else (code W p.2.val).getD (m - D.n) false) = false
      rw [if_neg (by omega), List.getD_eq_default _ _ (by rw [length_code]; omega)]⟩

lemma net_first (D : Dom) (a : D.α) (x : ℕ → Bool) (hx : ∀ m < D.n, x m = D.w a m) :
    (fun m => (List.ofFn (fun i : Fin D.n => x i)).getD m false) = D.w a := by
  funext m
  by_cases h : m < D.n
  · rw [List.getD_eq_getElem _ _ (by simpa using h), List.getElem_ofFn]
    exact hx m h
  · rw [List.getD_eq_default _ _ (by simpa using h), D.hw a m (by omega)]

lemma Bl.ext {D : Dom} {b : D.α → Bool} {s : ℕ} (h : Bl D b s) (W : ℕ) :
    Bl (D.ext W) (fun p => b p.1) (D.n + s) := by
  obtain ⟨F, h1, h2⟩ := h
  refine ⟨_, Net.comp (net_inputs D.n) h1, fun p => ?_⟩
  have := net_first D p.1 ((D.ext W).w p) (fun m hm => by
    show (if m < D.n then D.w p.1 m else _) = _
    rw [if_pos hm])
  show F _ = _
  rw [this, h2]

lemma PS.ext {f : ∀ i, (D i).α → Bits} (h : PS D z f) (hn : PB z (fun i => (D i).n))
    (g : J → I) (W : I → ℕ) :
    PS (fun j => (D (g j)).ext (W (g j))) (fun j => z (g j)) (fun j p => f (g j) p.1) := by
  obtain ⟨M, s, hM, hs, k⟩ := h
  refine ⟨fun j => M (g j), fun j => (D (g j)).n + s (g j), PB.comp hM g,
    PB.comp (PB.add hn hs) g, fun j => ⟨fun p => (k (g j)).1 p.1, fun q => ?_⟩⟩
  exact ⟨Bl.ext ((k (g j)).2 q).1 _, Bl.ext ((k (g j)).2 q).2 _⟩

lemma PS.state (W : J → ℕ) {z' : J → ℕ} (hW : PB z' W) (D' : J → Dom) :
    PS (fun j => (D' j).ext (W j)) z' (fun _ p => p.2.val) := by
  refine PS.mk hW (fun j p => p.2.2) ?_ ?_
  · refine ⟨fun _ => 1, PB.const _ 1, fun x => ?_⟩
    by_cases h : x.2 < W x.1
    · refine (Bl.input ((D' x.1).ext (W x.1)) ((D' x.1).n + x.2)).congr fun p => ?_
      show _ = (if _ < (D' x.1).n then _ else (code (W x.1) p.2.val).getD _ false)
      rw [if_neg (by omega), Nat.add_sub_cancel_left, code_getD_pres _ _ _ h]
    · refine (Bl.const _ false).congr fun p => ?_
      have : p.2.val.length ≤ W x.1 := p.2.2
      simp; omega
  · refine ⟨fun _ => 1, PB.const _ 1, fun x => ?_⟩
    by_cases h : x.2 < W x.1
    · refine (Bl.input ((D' x.1).ext (W x.1)) ((D' x.1).n + (W x.1 + x.2))).congr fun p => ?_
      show _ = (if _ < (D' x.1).n then _ else (code (W x.1) p.2.val).getD _ false)
      rw [if_neg (by omega), Nat.add_sub_cancel_left, code_getD_data _ _ _ h]
    · refine (Bl.const _ false).congr fun p => ?_
      have : p.2.val.length ≤ W x.1 := p.2.2
      show p.2.val.getD x.2 false = false
      rw [List.getD_eq_default _ _ (by omega)]

lemma net_code {D : Dom} (W : ℕ) (f : D.α → Bits) (s : ℕ)
    (h : ∀ p, Bl D (fun a => decide (p < (f a).length)) s ∧
      Bl D (fun a => (f a).getD p false) s) :
    ∃ F : (ℕ → Bool) → List Bool, Net F (2 * W * s) ∧ ∀ a, F (D.w a) = code W (f a) := by
  obtain ⟨F, hF, hFv⟩ := net_joint (D := D) W (fun p a => decide (p < (f a).length)) s
    (fun p _ => (h p).1)
  obtain ⟨G, hG, hGv⟩ := net_joint (D := D) W (fun p a => (f a).getD p false) s
    (fun p _ => (h p).2)
  refine ⟨_, (Net.append hF hG).mono (le_of_eq (by ring)), fun a => ?_⟩
  simp [code, hFv, hGv]

lemma PS.iterate (hn : PB z (fun i => (D i).n)) {T W : I → ℕ} (hT : PB z T) (hW : PB z W)
    (st : ∀ i, ℕ → (D i).α → Bits) (stp : ∀ i, ℕ → (D i).α → Bits → Bits)
    (hinit : PS D z (fun i a => st i 0 a))
    (hbound : ∀ i l a, l ≤ T i → (st i l a).length ≤ W i)
    (hstep : PS (fun j : Σ i, Fin (T i) => (D j.1).ext (W j.1)) (fun j => z j.1)
      (fun j p => stp j.1 j.2.val p.1 p.2.val))
    (heq : ∀ i l a, l < T i → st i (l + 1) a = stp i l a (st i l a)) :
    PS D z (fun i a => st i (T i) a) := by
  obtain ⟨M0, s0, hM0, hs0, k0⟩ := hinit
  obtain ⟨M1, s1, _, ⟨c, d, hs1⟩, k1⟩ := hstep
  set u : I → ℕ := fun i => c * (z i + 1) ^ d with hu
  have hub : PB z u := PB.mul (PB.const z c) (PB.pow (PB.add (PB.self z) (PB.const z 1)) d)
  have main : ∀ i l, l ≤ T i → ∃ F : (ℕ → Bool) → List Bool,
      Net F ((D i).n + 2 * W i * s0 i + l * ((D i).n + 2 * W i * u i)) ∧
      ∀ a, F ((D i).w a) =
        List.ofFn (fun m : Fin (D i).n => (D i).w a m) ++ code (W i) (st i l a) := by
    intro i l
    induction l with
    | zero =>
      intro _
      obtain ⟨F, hF, hFv⟩ := net_code (D := D i) (W i) (fun a => st i 0 a) (s0 i) (k0 i).2
      refine ⟨_, (Net.append (net_inputs (D i).n) hF).mono (by omega), fun a => ?_⟩
      rw [hFv]
    | succ l ih =>
      intro hl
      obtain ⟨F, hF, hFv⟩ := ih (by omega)
      let j : Σ i, Fin (T i) := ⟨i, ⟨l, by omega⟩⟩
      obtain ⟨G, hG, hGv⟩ := net_code (D := (D i).ext (W i)) (W i)
        (fun p => stp i l p.1 p.2.val) (u i) (fun q =>
          ⟨(((k1 j).2 q).1).mono (hs1 j), (((k1 j).2 q).2).mono (hs1 j)⟩)
      have hG' := Net.append (net_inputs (D i).n) hG
      refine ⟨_, (Net.comp hF hG').mono (by rw [Nat.add_mul, one_mul]; omega), fun a => ?_⟩
      let v : {v : Bits // v.length ≤ W i} := ⟨st i l a, hbound i l a (by omega)⟩
      have hw : (fun m => (F ((D i).w a)).getD m false) = ((D i).ext (W i)).w (a, v) := by
        funext m
        show _ = (if m < (D i).n then (D i).w a m else (code (W i) (st i l a)).getD _ false)
        rw [hFv]
        by_cases hm : m < (D i).n
        · rw [if_pos hm, List.getD_append _ _ _ _ (by simpa using hm),
            List.getD_eq_getElem _ _ (by simpa using hm), List.getElem_ofFn]
        · rw [if_neg hm, List.getD_append_right _ _ _ _ (by simpa using hm), List.length_ofFn]
      rw [hw, heq i l a (by omega)]
      have h2 := hGv (a, v)
      show List.ofFn (fun m : Fin (D i).n => ((D i).ext (W i)).w (a, v) m) ++ _ = _
      rw [h2]
      congr 1
      congr 1
      funext m
      show (if m.val < (D i).n then (D i).w a m else _) = _
      rw [if_pos m.2]
  choose F hF hFv using fun i => main i (T i) le_rfl
  have hsize : PB z (fun i => (D i).n + 2 * W i * s0 i + T i * ((D i).n + 2 * W i * u i) + 1) :=
    PB.add (PB.add (PB.add hn (PB.mul (PB.mul (PB.const z 2) hW) hs0))
      (PB.mul hT (PB.add hn (PB.mul (PB.mul (PB.const z 2) hW) hub)))) (PB.const z 1)
  have hlen : ∀ i a, (st i (T i) a).length ≤ W i := fun i a => hbound i _ a le_rfl
  refine ⟨W, _, hW, hsize, fun i => ⟨hlen i, fun p => ?_⟩⟩
  by_cases hp : p < W i
  · constructor
    · refine ⟨_, Net.get (hF i) ((D i).n + p), fun a => ?_⟩
      rw [hFv, List.getD_append_right _ _ _ _ (by simp), List.length_ofFn,
        Nat.add_sub_cancel_left, code_getD_pres _ _ _ hp]
    · refine ⟨_, Net.get (hF i) ((D i).n + (W i + p)), fun a => ?_⟩
      rw [hFv, List.getD_append_right _ _ _ _ (by simp), List.length_ofFn,
        Nat.add_sub_cancel_left, code_getD_data _ _ _ hp]
  · have hl : ∀ a, (st i (T i) a).length ≤ p := fun a => (hlen i a).trans (by omega)
    constructor
    · refine ((Bl.const (D i) false).congr fun a => ?_).mono (Nat.le_add_left 1 _)
      have := hl a; simp; omega
    · refine ((Bl.const (D i) false).congr fun a => ?_).mono (Nat.le_add_left 1 _)
      rw [List.getD_eq_default _ _ (hl a)]

/-! ## Derived operations -/

/-- A uniform width bound over a range index. -/
lemma PS.width_range {T : I → ℕ} {f : ∀ i, ℕ → (D i).α → Bits}
    (hf : PS (fun j : Σ i, Fin (T i) => D j.1) (fun j => z j.1) (fun j a => f j.1 j.2.val a)) :
    ∃ U : I → ℕ, PB z U ∧ ∀ i l a, l < T i → (f i l a).length ≤ U i := by
  obtain ⟨M, _, ⟨c, d, hM⟩, _, k⟩ := hf
  refine ⟨fun i => c * (z i + 1) ^ d,
    PB.mul (PB.const z c) (PB.pow (PB.add (PB.self z) (PB.const z 1)) d), fun i l a hl => ?_⟩
  exact ((k ⟨i, ⟨l, hl⟩⟩).1 a).trans (hM ⟨i, ⟨l, hl⟩⟩)

lemma PS.concat (hn : PB z (fun i => (D i).n)) {T : I → ℕ} (hT : PB z T)
    {f : ∀ i, ℕ → (D i).α → Bits}
    (hf : PS (fun j : Σ i, Fin (T i) => D j.1) (fun j => z j.1) (fun j a => f j.1 j.2.val a)) :
    PS D z (fun i a => (List.range (T i)).flatMap (fun l => f i l a)) := by
  obtain ⟨U, hU, hlen⟩ := PS.width_range hf
  refine PS.iterate hn (T := T) (W := fun i => T i * U i) hT (PB.mul hT hU)
    (fun i l a => (List.range l).flatMap (fun m => f i m a)) (fun i l a v => v ++ f i l a)
    (PS.nil.congr fun i a => by simp) (fun i l a hl => ?_) ?_ (fun i l a _ => ?_)
  · rw [List.length_flatMap]
    refine le_trans (List.sum_le_card_nsmul _ (U i) fun x hx => ?_) ?_
    · obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hx
      exact hlen i m a (lt_of_lt_of_le (List.mem_range.1 hm) hl)
    · simp only [List.length_map, List.length_range, smul_eq_mul]
      exact Nat.mul_le_mul_right _ hl
  · refine PS.append (PS.state (fun j : Σ i, Fin (T i) => T j.1 * U j.1)
      (PB.comp (PB.mul hT hU) (fun j : Σ i, Fin (T i) => j.1)) (fun j => D j.1)) ?_
    have hn' : PB (fun j : Σ i, Fin (T i) => z j.1) (fun j => (D j.1).n) :=
      PB.comp hn (fun j : Σ i, Fin (T i) => j.1)
    exact PS.ext (D := fun j : Σ i, Fin (T i) => D j.1) (z := fun j => z j.1)
      (f := fun j a => f j.1 j.2.val a) hf hn' (fun j => j) (fun j => T j.1 * U j.1)
  · simp [List.range_succ]

lemma PS.tails (hn : PB z (fun i => (D i).n)) {f : ∀ i, (D i).α → Bits} (hf : PS D z f)
    {k : I → ℕ} (hk : PB z k) : PS D z (fun i a => Dev.L37.tailS^[k i] (f i a)) := by
  obtain ⟨M, hM, hlen⟩ := hf.width
  have hb : ∀ i l a, (Dev.L37.tailS^[l] (f i a)).length ≤ M i := by
    intro i l a
    induction l with
    | zero => exact hlen i a
    | succ l ih =>
      rw [Function.iterate_succ_apply']
      exact (length_tailS_le _).trans ih
  refine PS.iterate hn (T := k) (W := M) hk hM (fun i l a => Dev.L37.tailS^[l] (f i a))
    (fun _ _ _ v => Dev.L37.tailS v) hf (fun i l a _ => hb i l a) ?_
    (fun i l a _ => Function.iterate_succ_apply' _ _ _)
  exact PS.tailS (PS.state (fun j : Σ i, Fin (k i) => M j.1)
    (PB.comp hM (fun j : Σ i, Fin (k i) => j.1)) (fun j => D j.1))

lemma PS.item (hn : PB z (fun i => (D i).n)) {f : ∀ i, (D i).α → Bits} (hf : PS D z f)
    {k : I → ℕ} (hk : PB z k) : PS D z (fun i a => (unpack (f i a)).getD (k i) []) :=
  (PS.headS (PS.tails hn hf hk)).congr fun _ _ => (item_eq _ _).symm

lemma PBl.hasItem (hn : PB z (fun i => (D i).n)) {f : ∀ i, (D i).α → Bits} (hf : PS D z f)
    {k : I → ℕ} (hk : PB z k) : PBl D z (fun i a => decide (k i < (unpack (f i a)).length)) :=
  (PBl.hasS (PS.tails hn hf hk)).congr fun _ _ => (has_item_eq _ _).symm

lemma PS.headD {f : ∀ i, (D i).α → Bits} (hf : PS D z f) :
    PS D z (fun i a => (unpack (f i a)).headD []) :=
  (PS.headS hf).congr fun _ _ => headD_unpack _

end TightPQRepetition.Main.Dev.L37
end

section
set_option autoImplicit false

/-! Circuits for the encrypted verifier `V̂`. -/

namespace TightPQRepetition.Main.Dev.L37

open TightPQRepetition.Main TightPQRepetition.Main.Dev.Circ MIPRE.SAT

/-! ## `pack` and `unpack` -/

lemma pack_nil : pack [] = [] := rfl

lemma pack_cons (a : Bits) (l : List Bits) :
    pack (a :: l) = TightPQRepetition.Main.packOne a ++ pack l := by
  simp [pack]

lemma pack_append (a b : List Bits) : pack (a ++ b) = pack a ++ pack b := by simp [pack]

lemma pack_one (a : Bits) : pack [a] = TightPQRepetition.Main.packOne a := by simp [pack]

lemma hasS_packOne (a r : Bits) :
    hasS (TightPQRepetition.Main.packOne a ++ r) = true ∧
      headS (TightPQRepetition.Main.packOne a ++ r) = a ∧
      tailS (TightPQRepetition.Main.packOne a ++ r) = r := by
  induction a with
  | nil => simp [TightPQRepetition.Main.packOne, hasS, headS, tailS]
  | cons b a ih =>
    have e : TightPQRepetition.Main.packOne (b :: a) ++ r =
        true :: b :: (TightPQRepetition.Main.packOne a ++ r) := by
      simp [TightPQRepetition.Main.packOne]
    rw [e]
    simp only [hasS, headS, tailS, ih.1, if_true, ih.2.1, ih.2.2, and_self]

lemma unpack_nil : unpack [] = [] := rfl

lemma unpack_packOne_append (a r : Bits) :
    unpack (TightPQRepetition.Main.packOne a ++ r) = a :: unpack r := by
  obtain ⟨h1, h2, h3⟩ := hasS_packOne a r
  rw [unpack_eq, h1, h2, h3, if_pos rfl]

lemma unpack_pack_append (l : List Bits) (r : Bits) : unpack (pack l ++ r) = l ++ unpack r := by
  induction l with
  | nil => simp [pack_nil]
  | cons a l ih => rw [pack_cons, List.append_assoc, unpack_packOne_append, ih]; rfl

lemma unpack_pack (l : List Bits) : unpack (pack l) = l := by
  have := unpack_pack_append l []
  simpa [unpack_nil] using this

lemma length_pack_le (l : List Bits) (c : ℕ) (h : ∀ a ∈ l, a.length ≤ c) :
    (pack l).length ≤ l.length * (2 * c + 1) := by
  induction l with
  | nil => simp [pack_nil]
  | cons a l ih =>
    rw [pack_cons, List.length_append, length_packOne, List.length_cons, Nat.add_mul, one_mul]
    have := h a (by simp)
    have := ih fun b hb => h b (by simp [hb])
    omega

lemma length_le_of_mem_unpack (x : Bits) : ∀ a ∈ unpack x, a.length ≤ x.length := by
  suffices ∀ n (x : Bits), x.length ≤ n → ∀ a ∈ unpack x, a.length ≤ x.length from
    this x.length x le_rfl
  intro n
  induction n with
  | zero =>
    intro x hx a ha
    have : x = [] := List.length_eq_zero_iff.1 (by omega)
    subst this; simp [unpack_nil] at ha
  | succ n ih =>
    intro x hx a ha
    rw [unpack_eq] at ha
    cases h : hasS x
    · simp [h] at ha
    · simp only [h, if_true, List.mem_cons] at ha
      rcases ha with rfl | ha
      · exact length_headS_le x
      · have h1 := headS_length_lt x h
        have h2 := congrArg List.length (headS_tailS_spec x h)
        rw [List.length_append, length_packOne] at h2
        have h3 := ih (tailS x) (by omega) a ha
        exact h3.trans (length_tailS_le x)

lemma length_getD_unpack (x : Bits) (k : ℕ) : ((unpack x).getD k []).length ≤ x.length := by
  rw [← item_eq]
  refine (length_headS_le _).trans ?_
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (length_tailS_le _).trans ih

lemma length_unpack_le (x : Bits) : (unpack x).length ≤ x.length := by
  suffices ∀ n (x : Bits), x.length ≤ n → (unpack x).length ≤ x.length from this _ x le_rfl
  intro n
  induction n with
  | zero =>
    intro x hx
    have : x = [] := List.length_eq_zero_iff.1 (by omega)
    subst this; simp [unpack_nil]
  | succ n ih =>
    intro x hx
    rw [unpack_eq]
    cases hs : hasS x
    · simp
    · have h1 := congrArg List.length (headS_tailS_spec x hs)
      rw [List.length_append, length_packOne] at h1
      have := ih (tailS x) (by omega)
      simp only [if_true, List.length_cons]
      omega

lemma flatMap_range_guard (m N : ℕ) (h : m ≤ N) (F : ℕ → Bits) :
    (List.range N).flatMap (fun j => if decide (j < m) then F j else []) =
      (List.range m).flatMap F := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [List.range_add, List.flatMap_append]
  have h1 : (List.range m).flatMap (fun j => if decide (j < m) then F j else []) =
      (List.range m).flatMap F := by
    rw [List.flatMap_def, List.flatMap_def]
    congr 1
    refine List.map_congr_left fun j hj => ?_
    simp [List.mem_range.1 hj]
  have h2 : ((List.range d).map (m + ·)).flatMap (fun j => if decide (j < m) then F j else []) =
      [] := by
    rw [List.flatMap_eq_nil_iff]
    intro j hj
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 hj
    simp
  rw [h1, h2, List.append_nil]

lemma map_eq_range_getD {α β : Type} (l : List α) (g : α → β) (d : α) :
    l.map g = (List.range l.length).map (fun j => g (l.getD j d)) := by
  refine List.ext_getElem (by simp) fun j h1 h2 => ?_
  have : j < l.length := by simpa using h1
  simp [this]

lemma pack_map_eq {α : Type} (l : List α) (g : α → Bits) (d : α) :
    pack (l.map g) =
      (List.range l.length).flatMap (fun j => TightPQRepetition.Main.packOne (g (l.getD j d))) := by
  rw [map_eq_range_getD l g d]
  simp [pack, List.flatMap_map]

lemma pack_map_range (k : ℕ) (g : ℕ → Bits) :
    pack ((List.range k).map g) =
      (List.range k).flatMap (fun j => TightPQRepetition.Main.packOne (g j)) := by
  simp [pack, List.flatMap_map]

lemma getLastD_eq_flatMap (l : List Bits) (N : ℕ) (h : l.length ≤ N) :
    (List.range N).flatMap (fun j => if decide (j < l.length) && !decide (j + 1 < l.length)
      then l.getD j [] else []) = l.getLastD [] := by
  have e : (fun j => if decide (j < l.length) && !decide (j + 1 < l.length)
      then l.getD j [] else []) =
      fun j => if decide (j < l.length) then
        (if j + 1 < l.length then [] else l.getD j []) else [] := by
    funext j
    by_cases h1 : j < l.length <;> by_cases h2 : j + 1 < l.length <;> simp [h1, h2]
  rw [e, flatMap_range_guard _ _ h (fun j => if j + 1 < l.length then [] else l.getD j [])]
  rcases List.eq_nil_or_concat l with rfl | ⟨l', a, rfl⟩
  · rfl
  · simp only [List.concat_eq_append, List.length_append, List.length_singleton]
    rw [List.range_succ, List.flatMap_append]
    have h1 : (List.range l'.length).flatMap
        (fun j => if j + 1 < l'.length + 1 then [] else (l' ++ [a]).getD j []) = [] := by
      rw [List.flatMap_eq_nil_iff]
      intro j hj
      have := List.mem_range.1 hj
      simp [this]
    rw [h1]
    simp

/-! ## Bounds from `PolyBound` -/

variable {I : Type} {D : I → Dom} {z : I → ℕ}

lemma pb_poly {s : ℕ → ℕ} (hs : PolyBound s) {g : I → ℕ} (hg : PB z g) :
    ∃ h : I → ℕ, PB z h ∧ ∀ i m, m ≤ g i → s m ≤ h i := by
  obtain ⟨P, hP⟩ := hs
  refine ⟨fun i => P.eval (g i), PB.polyBound (polyBound_eval P) hg (fun i => le_rfl),
    fun i m hm => (hP m).trans (eval_mono P hm)⟩

lemma pb_of_le_poly {s : ℕ → ℕ} (hs : PolyBound s) {g h : I → ℕ} (hg : PB z g)
    (e : ∀ i, ∃ m, m ≤ g i ∧ h i ≤ s m) : PB z h := by
  obtain ⟨u, hu, k⟩ := pb_poly hs hg
  refine PB.le hu fun i => ?_
  obtain ⟨m, hm, hh⟩ := e i
  exact hh.trans (k i m hm)

/-- Calling a polynomial-size family whose size depends on a parameter plus the input length. -/
lemma PS.callPoly {f : ∀ i, (D i).α → Bits} (hf : PS D z f) (g : I → Bits → Bits) {s : ℕ → ℕ}
    (hs : PolyBound s) {p : I → ℕ} (hp : PB z p)
    (hg : ∀ i m, ComputedBySize (g i) m (s (p i + m))) : PS D z (fun i a => g i (f i a)) := by
  obtain ⟨M, hM, hlen⟩ := hf.width
  obtain ⟨u, hu, k⟩ := pb_poly hs (PB.add hp hM)
  refine PS.call hf g M u hu hlen fun i m hm => ?_
  exact computedBySize_mono (hg i m) (k i _ (by omega))

/-- From the calculus to `ComputedBySize`. -/
lemma computed_of_PS {n : I → ℕ} {f : I → Bits → Bits}
    (h : PS (fun i => Dom.str (n i)) z (fun i a => f i a.1)) :
    ∃ S : I → ℕ, PB z S ∧ ∀ i, ComputedBySize (f i) (n i) (S i) := by
  have h' := PS.packOne h
  obtain ⟨M, s, hM, hs, k⟩ := h'
  refine ⟨fun i => M i * (M i * s i + 2) + M i, PB.add (PB.mul hM (PB.add (PB.mul hM hs)
    (PB.const z 2))) hM, fun i => ?_⟩
  obtain ⟨F, hF, hFv⟩ := net_joint (D := Dom.str (n i)) (M i)
    (fun p a => (TightPQRepetition.Main.packOne (f i a.1)).getD p false) (s i)
    (fun p _ => ((k i).2 p).2)
  refine computedBySize_of_net (L := M i) hF fun x hx => ?_
  let a : (Dom.str (n i)).α := ⟨x, hx⟩
  have e : (Dom.str (n i)).w a = inp x := rfl
  have hl := (k i).1 a
  refine ⟨hl, fun p hp => ?_⟩
  rw [← e, hFv a, List.getD_eq_getElem (List.ofFn _) _ (by simpa using hp), List.getElem_ofFn]

/-! ## The encrypted verifier -/

section Hat

variable (E : EncScheme) (V : Verifier) (hE : E.IsEfficient) (hV : V.IsEfficient)

include hE in
lemma gen_PS {lam : I → ℕ} (hlam : PB z lam) {f : ∀ i, (D i).α → Bits} (hf : PS D z f) :
    PS D z (fun i a => pack [(E.gen (lam i) (f i a)).1, (E.gen (lam i) (f i a)).2]) := by
  obtain ⟨_, _, _, _, _, _, ⟨s, hs, hg⟩, _, _⟩ := hE
  exact PS.callPoly hf (fun i x => pack [(E.gen (lam i) x).1, (E.gen (lam i) x).2]) hs hlam
    (fun i m => hg (lam i) m)

include hE in
lemma enc_PS {lam : I → ℕ} (hlam : PB z lam) {pk m r : ∀ i, (D i).α → Bits} (h1 : PS D z pk)
    (h2 : PS D z m) (h3 : PS D z r) :
    PS D z (fun i a => E.enc (lam i) (pk i a) (m i a) (r i a)) := by
  obtain ⟨_, _, _, _, _, _, _, ⟨s, hs, hg⟩, _⟩ := hE
  have hin := PS.append (PS.append (PS.packOne h1) (PS.packOne h2)) (PS.packOne h3)
  refine (PS.callPoly hin (fun i x => E.enc (lam i) ((unpack x).getD 0 []) ((unpack x).getD 1 [])
    ((unpack x).getD 2 [])) hs hlam (fun i m => hg (lam i) m)).congr fun i a => ?_
  have e : TightPQRepetition.Main.packOne (pk i a) ++ TightPQRepetition.Main.packOne (m i a) ++
      TightPQRepetition.Main.packOne (r i a) = pack [pk i a, m i a, r i a] := by
    simp [pack]
  simp [e, unpack_pack]

include hE in
lemma dec_PS {lam : I → ℕ} (hlam : PB z lam) {sk ct : ∀ i, (D i).α → Bits} (h1 : PS D z sk)
    (h2 : PS D z ct) : PS D z (fun i a => E.dec (lam i) (sk i a) (ct i a)) := by
  obtain ⟨_, _, _, _, _, _, _, _, ⟨s, hs, hg⟩⟩ := hE
  have hin := PS.append (PS.packOne h1) (PS.packOne h2)
  refine (PS.callPoly hin (fun i x => E.dec (lam i) ((unpack x).getD 0 []) ((unpack x).getD 1 []))
    hs hlam (fun i m => hg (lam i) m)).congr fun i a => ?_
  have e : TightPQRepetition.Main.packOne (sk i a) ++ TightPQRepetition.Main.packOne (ct i a) =
      pack [sk i a, ct i a] := by simp [pack]
  simp [e, unpack_pack]

include hV in
lemma query_PS {lam j : I → ℕ} (hlam : PB z lam) (hj : PB z j) {r A : ∀ i, (D i).α → Bits}
    (as : ∀ i, (D i).α → List Bits) (h1 : PS D z r) (h2 : PS D z A)
    (hA : ∀ i a, A i a = pack (as i a)) :
    PS D z (fun i a => V.query (lam i) (r i a) (j i) (as i a)) := by
  obtain ⟨_, _, _, _, ⟨s, hs, hg⟩, _⟩ := hV
  have hin := PS.append (PS.packOne h1) h2
  refine (PS.callPoly hin (fun i x => V.query (lam i) ((unpack x).headD []) (j i) (unpack x).tail)
    hs (PB.add hlam hj) (fun i m => hg (lam i) (j i) m)).congr fun i a => ?_
  rw [hA, unpack_packOne_append, unpack_pack]
  rfl

/-- The decrypting key of round `l`. -/
noncomputable def skOf (lam : ℕ) (r : Bits) (l : ℕ) : Bits := (hatKeys E V lam r l).2

include hE in
lemma keys_PS {lam l : I → ℕ} (hlam : PB z lam) {r : ∀ i, (D i).α → Bits} (h : PS D z r) :
    PS D z (fun i a => pack [(hatKeys E V (lam i) (r i a) (l i)).1,
      (hatKeys E V (lam i) (r i a) (l i)).2]) := by
  have hblk : PS D z (fun i a => genPart E (lam i)
      (blockAt E V (lam i) (l i) (hatBlocks V (lam i) (r i a)))) :=
    PS.take (PS.take (PS.drop (PS.drop h (fun i => V.coins (lam i)))
      (fun i => blocksBefore E V (lam i) (l i))) (fun i => blockLen E V (lam i) (l i)))
      (fun i => E.genCoins (lam i))
  exact gen_PS E hE hlam hblk

include hE in
lemma sk_PS (hn : PB z (fun i => (D i).n)) {lam l : I → ℕ} (hlam : PB z lam)
    {r : ∀ i, (D i).α → Bits} (h : PS D z r) :
    PS D z (fun i a => skOf E V (lam i) (r i a) (l i)) := by
  refine (PS.item hn (keys_PS E V hE (l := l) hlam h) (k := fun _ => 1) (PB.const z 1)).congr
    fun i a => ?_
  rw [unpack_pack]; rfl

include hE in
lemma pk_PS (hn : PB z (fun i => (D i).n)) {lam l : I → ℕ} (hlam : PB z lam)
    {r : ∀ i, (D i).α → Bits} (h : PS D z r) :
    PS D z (fun i a => (hatKeys E V (lam i) (r i a) (l i)).1) := by
  refine (PS.item hn (keys_PS E V hE (l := l) hlam h) (k := fun _ => 0) (PB.const z 0)).congr
    fun i a => ?_
  rw [unpack_pack]; rfl

include hE in
/-- The decrypted answers, packed. -/
lemma plain_PS (hn : PB z (fun i => (D i).n)) {lam : I → ℕ} (hlam : PB z lam)
    {r A : ∀ i, (D i).α → Bits} (as : ∀ i, (D i).α → List Bits) (h1 : PS D z r) (h2 : PS D z A)
    (hA : ∀ i a, unpack (A i a) = as i a) :
    PS D z (fun i a => pack (plainAnswers E V (lam i) (r i a) (as i a))) := by
  obtain ⟨M, hM, hlen⟩ := h2.width
  let g : (Σ i, Fin (M i)) → I := fun x => x.1
  have hn' : PB (fun x : Σ i, Fin (M i) => z x.1) (fun x => (D x.1).n) := PB.comp hn g
  have hlam' : PB (fun x : Σ i, Fin (M i) => z x.1) (fun x => lam x.1) := PB.comp hlam g
  have hidx : PB (fun x : Σ i, Fin (M i) => z x.1) (fun x => x.2.val) := by
    obtain ⟨c, d, k⟩ := hM
    exact ⟨c, d, fun x => le_trans (le_of_lt x.2.2) (k x.1)⟩
  have hsk : PS (fun x : Σ i, Fin (M i) => D x.1) (fun x => z x.1)
      (fun x a => skOf E V (lam x.1) (r x.1 a) x.2.val) :=
    sk_PS (D := fun x : Σ i, Fin (M i) => D x.1) E V hE hn' (l := fun x => x.2.val) hlam'
      (r := fun x => r x.1) (PS.reindex h1 g)
  have hit : PS (fun x : Σ i, Fin (M i) => D x.1) (fun x => z x.1)
      (fun x a => (unpack (A x.1 a)).getD x.2.val []) :=
    PS.item (D := fun x : Σ i, Fin (M i) => D x.1) hn' (f := fun x => A x.1) (PS.reindex h2 g)
      hidx
  have hguard : PBl (fun x : Σ i, Fin (M i) => D x.1) (fun x => z x.1)
      (fun x a => decide (x.2.val < (unpack (A x.1 a)).length)) :=
    PBl.hasItem (D := fun x : Σ i, Fin (M i) => D x.1) hn' (f := fun x => A x.1)
      (PS.reindex h2 g) hidx
  have hbody := PS.ite hguard (PS.packOne (dec_PS E hE hlam' hsk hit)) PS.nil
  have := PS.concat hn hM (f := fun i l a => if decide (l < (unpack (A i a)).length) then
    TightPQRepetition.Main.packOne (E.dec (lam i) (skOf E V (lam i) (r i a) l)
      ((unpack (A i a)).getD l [])) else []) hbody
  refine this.congr fun i a => ?_
  have hle : (as i a).length ≤ M i := by
    rw [← hA i a]; exact (length_unpack_le _).trans (hlen i a)
  simp only [hA]
  rw [flatMap_range_guard _ _ hle]
  have e : plainAnswers E V (lam i) (r i a) (as i a) =
      (List.range (as i a).length).map
        (fun l => E.dec (lam i) (skOf E V (lam i) (r i a) l) ((as i a).getD l [])) := by
    unfold plainAnswers
    refine List.ext_getElem (by simp) fun l h1 h2 => ?_
    have hl : l < (as i a).length := by simpa using h1
    simp [skOf, hl]
  rw [e, pack_map_range]

include hE hV in
lemma hatQuery_PS (hn : PB z (fun i => (D i).n)) {lam j : I → ℕ} (hlam : PB z lam) (hj : PB z j)
    {r A : ∀ i, (D i).α → Bits} (as : ∀ i, (D i).α → List Bits) (h1 : PS D z r) (h2 : PS D z A)
    (hA : ∀ i a, unpack (A i a) = as i a) :
    PS D z (fun i a => (hatV E V).query (lam i) (r i a) (j i) (as i a)) := by
  have hq : PS D z (fun i a => V.query (lam i) (hatQueryCoins V (lam i) (r i a)) (j i)
      (plainAnswers E V (lam i) (r i a) (as i a))) :=
    query_PS V hV hlam hj (fun i a => plainAnswers E V (lam i) (r i a) (as i a))
      (PS.take h1 (fun i => V.coins (lam i))) (plain_PS E V hE hn hlam as h1 h2 hA)
      (fun _ _ => rfl)
  have hblk : PS D z (fun i a => blockAt E V (lam i) (j i) (hatBlocks V (lam i) (r i a))) :=
    PS.take (PS.drop (PS.drop h1 (fun i => V.coins (lam i)))
      (fun i => blocksBefore E V (lam i) (j i))) (fun i => blockLen E V (lam i) (j i))
  have hpk := pk_PS E V hE hn (l := j) hlam h1
  have hsk := sk_PS E V hE hn (l := fun i => j i - 1) hlam h1
  have hencP : PS D z (fun i a => encPart E V (lam i) (j i)
      (blockAt E V (lam i) (j i) (hatBlocks V (lam i) (r i a)))) :=
    PS.take (PS.drop hblk (fun i => E.genCoins (lam i)))
      (fun i => E.encCoins (lam i) (V.qLen (lam i) (j i)))
  have hskP : PS D z (fun i a => skEncPart E V (lam i) (j i)
      (blockAt E V (lam i) (j i) (hatBlocks V (lam i) (r i a)))) :=
    PS.drop hblk (fun i => E.genCoins (lam i) + E.encCoins (lam i) (V.qLen (lam i) (j i)))
  have h3 := PS.ite (PBl.const (D := D) (z := z) (fun i => decide (j i = 0))) PS.nil
    (enc_PS E hE hlam hpk hsk hskP)
  have all := PS.append (PS.append (PS.packOne hpk)
    (PS.packOne (enc_PS E hE hlam hpk hq hencP))) (PS.packOne h3)
  refine all.congr fun i a => ?_
  show hatMessage E V (lam i) (j i) _ _ _ = _
  unfold hatMessage
  simp [pack, hatKeys, genPart, skOf]

include hV in
lemma qLen_bound : ∃ s : ℕ → ℕ, PolyBound s ∧ ∀ lam j, V.qLen lam j ≤ s (lam + j) := by
  obtain ⟨_, _, _, hlen, ⟨s, hs, hg⟩, _⟩ := hV
  refine ⟨s, hs, fun lam j => ?_⟩
  obtain ⟨L, C, hL, _, h⟩ := hg lam j 0
  have := (h [] rfl).1
  rw [length_packOne] at this
  have e : (V.query lam ((unpack []).headD []) j (unpack []).tail).length = V.qLen lam j :=
    hlen _ _ _ _
  change 2 * (V.query lam ((unpack []).headD []) j (unpack []).tail).length + 1 ≤ L at this
  simp only [Nat.add_zero] at hL
  omega

include hE hV in
/-- The length of a message of `V̂` is polynomial in `λ` and the round. -/
lemma hatQuery_len : ∃ P : Polynomial ℕ, ∀ lam j r as,
    ((hatV E V).query lam r j as).length ≤ P.eval (lam + j) := by
  obtain ⟨sq, ⟨Q, hQ⟩, hq⟩ := qLen_bound V hV
  obtain ⟨⟨Pk, hPk⟩, ⟨Sk, hSk⟩, _, ⟨s, ⟨S, hS⟩, hs⟩, hgl, hel, _, _, _⟩ := hE
  obtain ⟨_, _, _, hlen, _, _⟩ := hV
  refine ⟨2 * Pk + 2 * S.comp (Polynomial.X + Q) + 2 * S.comp (Polynomial.X + Sk) + 3,
    fun lam j r as => ?_⟩
  set m := lam + j with hm
  have hlm : lam ≤ m := by omega
  have key : ∀ (b p sk : Bits), p.length = V.qLen lam j → sk.length = E.skLen lam →
      (hatMessage E V lam j b p sk).length ≤
        (2 * Pk + 2 * S.comp (Polynomial.X + Q) + 2 * S.comp (Polynomial.X + Sk) + 3).eval m := by
    intro b p sk hp hsk
    have h1 : (E.gen lam (genPart E lam b)).1.length ≤ Pk.eval m := by
      rw [(hgl lam _).1]; exact (hPk lam).trans (eval_mono _ hlm)
    have hct : ∀ L R, L ≤ R.eval m → E.ctLen lam L ≤ (S.comp (Polynomial.X + R)).eval m := by
      intro L R hL
      refine (hs lam L).2.trans ((hS _).trans ?_)
      rw [Polynomial.eval_comp]
      exact eval_mono _ (by simp; omega)
    have h2 : E.ctLen lam p.length ≤ (S.comp (Polynomial.X + Q)).eval m := by
      refine hct _ Q ?_
      rw [hp]; exact (hq lam j).trans (hQ _)
    have h3 : E.ctLen lam sk.length ≤ (S.comp (Polynomial.X + Sk)).eval m := by
      refine hct _ Sk ?_
      rw [hsk]; exact (hSk lam).trans (eval_mono _ hlm)
    unfold hatMessage
    simp only [pack_cons, pack_nil, List.append_nil, List.length_append, length_packOne, hel]
    have h4 : (if j = 0 then ([] : Bits) else
        E.enc lam (E.gen lam (genPart E lam b)).1 sk (skEncPart E V lam j b)).length ≤
        (S.comp (Polynomial.X + Sk)).eval m := by
      split
      · simp
      · rw [hel]; exact h3
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat]
    omega
  exact key _ _ _ (hlen _ _ _ _) (hgl _ _).2

end Hat

end TightPQRepetition.Main.Dev.L37
end

section
set_option autoImplicit false

/-! The cost of the simulating adversary `A_S`. -/

namespace TightPQRepetition.Main.Dev.L37

open TightPQRepetition.Main TightPQRepetition.Main.Dev.Circ MIPRE.SAT

variable {I : Type} {D : I → Dom} {z : I → ℕ}

lemma coordAnswers_PS (hn : PB z (fun i => (D i).n)) {m : I → ℕ} (hm : PB z m)
    {A : ∀ i, (D i).α → Bits} (as : ∀ i, (D i).α → List Bits) (h : PS D z A)
    (hA : ∀ i a, unpack (A i a) = as i a) :
    PS D z (fun i a => pack (coordAnswers (m i) (as i a))) := by
  obtain ⟨M, hM, hlen⟩ := h.width
  let g : (Σ i, Fin (M i)) → I := fun x => x.1
  have hn' : PB (fun x : Σ i, Fin (M i) => z x.1) (fun x => (D x.1).n) := PB.comp hn g
  have hm' : PB (fun x : Σ i, Fin (M i) => z x.1) (fun x => m x.1) := PB.comp hm g
  have hidx : PB (fun x : Σ i, Fin (M i) => z x.1) (fun x => x.2.val) := by
    obtain ⟨c, d, k⟩ := hM
    exact ⟨c, d, fun x => le_trans (le_of_lt x.2.2) (k x.1)⟩
  have hit : PS (fun x : Σ i, Fin (M i) => D x.1) (fun x => z x.1)
      (fun x a => (unpack (A x.1 a)).getD x.2.val []) :=
    PS.item (D := fun x : Σ i, Fin (M i) => D x.1) hn' (f := fun x => A x.1) (PS.reindex h g) hidx
  have hguard : PBl (fun x : Σ i, Fin (M i) => D x.1) (fun x => z x.1)
      (fun x a => decide (x.2.val < (unpack (A x.1 a)).length)) :=
    PBl.hasItem (D := fun x : Σ i, Fin (M i) => D x.1) hn' (f := fun x => A x.1)
      (PS.reindex h g) hidx
  have hbody := PS.ite hguard (PS.packOne (PS.item (D := fun x : Σ i, Fin (M i) => D x.1) hn'
    (k := fun x => m x.1) hit hm')) PS.nil
  have := PS.concat hn hM (f := fun i l a => if decide (l < (unpack (A i a)).length) then
    TightPQRepetition.Main.packOne ((unpack ((unpack (A i a)).getD l [])).getD (m i) [])
    else []) hbody
  refine this.congr fun i a => ?_
  have hle : (as i a).length ≤ M i := by
    rw [← hA i a]; exact (length_unpack_le _).trans (hlen i a)
  simp only [hA]
  rw [flatMap_range_guard _ _ hle]
  unfold coordAnswers
  rw [pack_map_eq _ _ []]
  rfl

lemma getLast_PS (hn : PB z (fun i => (D i).n))
    {A : ∀ i, (D i).α → Bits} (as : ∀ i, (D i).α → List Bits) (h : PS D z A)
    (hA : ∀ i a, unpack (A i a) = as i a) :
    PS D z (fun i a => (as i a).getLastD []) := by
  obtain ⟨M, hM, hlen⟩ := h.width
  let g : (Σ i, Fin (M i)) → I := fun x => x.1
  have hn' : PB (fun x : Σ i, Fin (M i) => z x.1) (fun x => (D x.1).n) := PB.comp hn g
  have hidx : PB (fun x : Σ i, Fin (M i) => z x.1) (fun x => x.2.val) := by
    obtain ⟨c, d, k⟩ := hM
    exact ⟨c, d, fun x => le_trans (le_of_lt x.2.2) (k x.1)⟩
  have hidx1 : PB (fun x : Σ i, Fin (M i) => z x.1) (fun x => x.2.val + 1) :=
    PB.add hidx (PB.const _ 1)
  have hit : PS (fun x : Σ i, Fin (M i) => D x.1) (fun x => z x.1)
      (fun x a => (unpack (A x.1 a)).getD x.2.val []) :=
    PS.item (D := fun x : Σ i, Fin (M i) => D x.1) hn' (f := fun x => A x.1) (PS.reindex h g) hidx
  have hg1 : PBl (fun x : Σ i, Fin (M i) => D x.1) (fun x => z x.1)
      (fun x a => decide (x.2.val < (unpack (A x.1 a)).length)) :=
    PBl.hasItem (D := fun x : Σ i, Fin (M i) => D x.1) hn' (f := fun x => A x.1)
      (PS.reindex h g) hidx
  have hg2 : PBl (fun x : Σ i, Fin (M i) => D x.1) (fun x => z x.1)
      (fun x a => decide (x.2.val + 1 < (unpack (A x.1 a)).length)) :=
    PBl.hasItem (D := fun x : Σ i, Fin (M i) => D x.1) hn' (f := fun x => A x.1)
      (PS.reindex h g) hidx1
  have hbody := PS.ite (PBl.and hg1 (PBl.not hg2)) hit PS.nil
  have := PS.concat hn hM (f := fun i l a => if decide (l < (unpack (A i a)).length) &&
      !decide (l + 1 < (unpack (A i a)).length) then (unpack (A i a)).getD l [] else []) hbody
  refine this.congr fun i a => ?_
  have hle : (as i a).length ≤ M i := by
    rw [← hA i a]; exact (length_unpack_le _).trans (hlen i a)
  simp only [hA]
  exact (getLastD_eq_flatMap _ _ hle).symm

lemma length_of_computed {f : Bits → Bits} {n s : ℕ} (h : ComputedBySize f n s) (x : Bits)
    (hx : x.length = n) : (f x).length ≤ s := by
  obtain ⟨L, C, hL, _, k⟩ := h
  have := (k x hx).1
  rw [length_packOne] at this
  omega

lemma pairUp_eq : ∀ l : List Bits,
    pairUp l = (List.range (l.length / 2)).map (fun i => (l.getD (2 * i) [], l.getD (2 * i + 1) []))
  | [] => by simp [pairUp]
  | [a] => by simp [pairUp]
  | a :: b :: r => by
    have e : (a :: b :: r).length / 2 = r.length / 2 + 1 := by simp; omega
    rw [pairUp, pairUp_eq r, e, List.range_succ_eq_map, List.map_cons, List.map_map]
    refine congrArg₂ List.cons rfl (List.map_congr_left fun i _ => ?_)
    have h1 : 2 * (i + 1) = 2 * i + 1 + 1 := by omega
    simp [h1]

/-! ## The simulating adversary -/

section Sim

variable (E : EncScheme) (V : Verifier)

/-- One step of `simReplay`. -/
noncomputable def stepF (lam k : ℕ) (B : Strategy) (o : PreOutput) (u : Bits)
    (st : List (Bits × Bits) × List Bits) (p : Bits × Bits) : List (Bits × Bits) × List Bits :=
  (st.1 ++ [(simJoint E V lam k B o u st.1.length p.1 st.2, p.2)],
    st.2 ++ [B.toVerifier st.1.length (pack (controllerView (u.take B.tape)
      (st.1 ++ [(simJoint E V lam k B o u st.1.length p.1 st.2, p.2)])))])

lemma simReplay_eq (lam k : ℕ) (B : Strategy) (o : PreOutput) (u : Bits)
    (pairs : List (Bits × Bits)) :
    simReplay E V lam k B o u pairs = pairs.foldl (stepF E V lam k B o u) ([], []) := rfl

def encSt (st : List (Bits × Bits) × List Bits) : Bits :=
  TightPQRepetition.Main.packOne (pack (flattenPairs st.1)) ++
    TightPQRepetition.Main.packOne (pack st.2)

lemma encSt_head (st : List (Bits × Bits) × List Bits) :
    (unpack (encSt st)).getD 0 [] = pack (flattenPairs st.1) ∧
      (unpack (encSt st)).getD 1 [] = pack st.2 := by
  have : encSt st = pack [pack (flattenPairs st.1), pack st.2] := by simp [encSt, pack]
  rw [this, unpack_pack]
  exact ⟨rfl, rfl⟩

lemma flattenPairs_snoc (l : List (Bits × Bits)) (p : Bits × Bits) :
    flattenPairs (l ++ [p]) = flattenPairs l ++ [p.1, p.2] := by simp [flattenPairs]

structure CIx (E : EncScheme) (V : Verifier) where
  p : PreParams
  o : PreOutput
  B : Strategy
  s : ℕ → ℕ
  j : ℕ
  n : ℕ
  wf : o.IsWellFormed V p
  mono : Monotone s
  cc : B.ControllerCost s

variable {E V}

def CIx.w (c : CIx E V) : ℕ := c.p.lam + c.p.k + c.j + c.n

variable (P : Polynomial ℕ)

def msgB (w : ℕ) : ℕ := w * (2 * (w + P.eval w) + 1)

def viewB (w : ℕ) : ℕ := (2 * w + 1) + w * ((2 * msgB P w + 1) + (2 * w + 1))

def q0 (w : ℕ) : ℕ := w + viewB P w + (2 * msgB P w + 1)

def CIx.sz (c : CIx E V) : ℕ := c.w + c.s (q0 P c.w)

def CIx.dom (c : CIx E V) : Dom := Dom.str c.n

variable (E V)

/-- The joint message, as a circuit. -/
lemma simJoint_PS (hE : E.IsEfficient) (hV : V.IsEfficient)
    (D : I → Dom) (z : I → ℕ) (hn : PB z (fun i => (D i).n))
    (c : I → CIx E V) (hlam : PB z (fun i => (c i).p.lam)) (hk : PB z (fun i => (c i).p.k))
    (rd : I → ℕ) (hrd : PB z rd)
    {u qExt A : ∀ i, (D i).α → Bits} (as : ∀ i, (D i).α → List Bits)
    (hu : PS D z u) (hq : PS D z qExt) (hAp : PS D z A) (hA : ∀ i a, unpack (A i a) = as i a) :
    PS D z (fun i a => simJoint E V (c i).p.lam (c i).p.k (c i).B (c i).o (u i a) (rd i)
      (qExt i a) (as i a)) := by
  set T : I → ℕ := fun i => (c i).p.k with hT
  let g : (Σ i, Fin (T i)) → I := fun x => x.1
  have hn' : PB (fun x : Σ i, Fin (T i) => z x.1) (fun x => (D x.1).n) := PB.comp hn g
  have hlam' : PB (fun x : Σ i, Fin (T i) => z x.1) (fun x => (c x.1).p.lam) := PB.comp hlam g
  have hrd' : PB (fun x : Σ i, Fin (T i) => z x.1) (fun x => rd x.1) := PB.comp hrd g
  have hj : PB (fun x : Σ i, Fin (T i) => z x.1) (fun x => x.2.val) := by
    obtain ⟨c, d, k⟩ := hk
    exact ⟨c, d, fun x => le_trans (le_of_lt x.2.2) (k x.1)⟩
  -- component for a kept coordinate
  have hidx : PB (fun x : Σ i, Fin (T i) => z x.1) (fun x => (c x.1).o.S.idxOf x.2.val) := by
    refine PB.le (PB.comp hk g) fun x => ?_
    exact (List.idxOf_le_length).trans (c x.1).wf.2.1
  have h1 : PS (fun x : Σ i, Fin (T i) => D x.1) (fun x => z x.1)
      (fun x a => coordMsg ((c x.1).o.S.idxOf x.2.val) (qExt x.1 a)) :=
    PS.item (D := fun x : Σ i, Fin (T i) => D x.1) hn' (f := fun x => qExt x.1)
      (PS.reindex hq g) hidx
  -- the coins of a simulated coordinate
  let rs : (Σ i, Fin (T i)) → Bits := fun x =>
    if x.2.val ∈ (c x.1).o.S then [] else (c x.1).o.rstar x.2.val
  have hvc : PB (fun x : Σ i, Fin (T i) => z x.1) (fun x => V.coins (c x.1).p.lam) :=
    pb_of_le_poly (g := fun x : Σ i, Fin (T i) => (c x.1).p.lam) hV.2.1 hlam'
      (fun x => ⟨_, le_rfl, le_rfl⟩)
  have hrs : PS (fun x : Σ i, Fin (T i) => D x.1) (fun x => z x.1) (fun x _ => rs x) := by
    refine PS.const rs hvc fun x => ?_
    simp only [rs]
    split
    · simp
    · rename_i h
      exact le_of_eq ((c x.1).wf.2.2.2.2.2.2 x.2.val x.2.2 h)
  have hcoins : PS (fun x : Σ i, Fin (T i) => D x.1) (fun x => z x.1)
      (fun x a => rs x ++ coordCoins (simChunk E V (c x.1).p.lam) x.2.val
        ((u x.1 a).drop (c x.1).B.tape)) :=
    PS.append hrs (PS.take (PS.drop (PS.drop (D := fun x : Σ i, Fin (T i) => D x.1)
      (f := fun x => u x.1) (PS.reindex hu g) (fun x => (c x.1).B.tape))
      (fun x => x.2.val * simChunk E V (c x.1).p.lam)) (fun x => simChunk E V (c x.1).p.lam))
  have hans : PS (fun x : Σ i, Fin (T i) => D x.1) (fun x => z x.1)
      (fun x a => pack (coordAnswers x.2.val (as x.1 a))) :=
    coordAnswers_PS (D := fun x : Σ i, Fin (T i) => D x.1) hn' (m := fun x => x.2.val) hj
      (A := fun x => A x.1) (fun x => as x.1) (PS.reindex hAp g) (fun x a => hA x.1 a)
  have h2 := hatQuery_PS (D := fun x : Σ i, Fin (T i) => D x.1) E V hE hV hn'
    (lam := fun x => (c x.1).p.lam) (j := fun x => rd x.1) hlam' hrd'
    (fun x a => coordAnswers x.2.val (as x.1 a)) hcoins hans (fun _ _ => unpack_pack _)
  have hbody := PS.packOne (PS.ite (PBl.const (D := fun x : Σ i, Fin (T i) => D x.1)
    (z := fun x => z x.1) (fun x => decide (x.2.val ∈ (c x.1).o.S))) h1 h2)
  have := PS.concat hn hk (f := fun i l a => TightPQRepetition.Main.packOne
    (if decide (l ∈ (c i).o.S) then coordMsg ((c i).o.S.idxOf l) (qExt i a)
      else (hatV E V).query (c i).p.lam ((if l ∈ (c i).o.S then [] else (c i).o.rstar l) ++
        coordCoins (simChunk E V (c i).p.lam) l ((u i a).drop (c i).B.tape)) (rd i)
        (coordAnswers l (as i a)))) hbody
  refine this.congr fun i a => ?_
  unfold simJoint
  rw [pack_map_range, List.flatMap_def, List.flatMap_def]
  congr 1
  refine List.map_congr_left fun l _ => ?_
  by_cases h : l ∈ (c i).o.S
  · simp [h]
  · simp [h, simCoins]

variable {E V}

lemma CIx.pb_facts (P : Polynomial ℕ) :
    PB (fun c : CIx E V => c.sz P) (fun c => c.p.lam) ∧
    PB (fun c : CIx E V => c.sz P) (fun c => c.p.k) ∧
    PB (fun c : CIx E V => c.sz P) (fun c => c.j) ∧
    PB (fun c : CIx E V => c.sz P) (fun c => c.n) ∧
    PB (fun c : CIx E V => c.sz P) (fun c => c.w) ∧
    PB (fun c : CIx E V => c.sz P) (fun c => c.s (q0 P c.w)) := by
  have hz := PB.self (fun c : CIx E V => c.sz P)
  have hw : PB (fun c : CIx E V => c.sz P) (fun c => c.w) := PB.le hz fun c => Nat.le_add_right _ _
  refine ⟨PB.le hw fun c => ?_, PB.le hw fun c => ?_, PB.le hw fun c => ?_, PB.le hw fun c => ?_,
    hw, PB.le hz fun c => Nat.le_add_left _ _⟩ <;> (unfold CIx.w; omega)

lemma pb_msgB (P : Polynomial ℕ) {w : I → ℕ} (hw : PB z w) : PB z (fun i => msgB P (w i)) := by
  have hP : PB z (fun i => P.eval (w i)) := PB.polyBound (polyBound_eval P) hw (fun _ => le_rfl)
  exact PB.mul hw (PB.add (PB.mul (PB.const z 2) (PB.add hw hP)) (PB.const z 1))

variable (E V)

theorem sim_PS (hE : E.IsEfficient) (hV : V.IsEfficient) (P : Polynomial ℕ)
    (hP : ∀ lam j r as, ((hatV E V).query lam r j as).length ≤ P.eval (lam + j)) :
    PS (fun c : CIx E V => c.dom) (fun c => c.sz P) (fun c a =>
        (simAdversary E V c.p.lam c.p.k c.B c.o).toCore c.j a.1) ∧
      PS (fun c : CIx E V => c.dom) (fun c => c.sz P) (fun c a =>
        (simAdversary E V c.p.lam c.p.k c.B c.o).toVerifier c.j a.1) := by
  obtain ⟨hlam, hk, hj, hnn, hw, hS⟩ := CIx.pb_facts (E := E) (V := V) P
  set I0 := CIx E V
  set z : I0 → ℕ := fun c => c.sz P with hz
  set D : I0 → Dom := fun c => c.dom with hD
  have hn : PB z (fun c => (D c).n) := hnn
  have hin : PS D z (fun c a => a.1) := PS.input (n := fun c : I0 => c.n) hnn
  -- the parsed input
  let v : ∀ c : I0, (D c).α → Bits := fun c a => a.1
  let u : ∀ c : I0, (D c).α → Bits := fun c a => (unpack (v c a)).headD []
  let rest : ∀ c : I0, (D c).α → Bits := fun c a => tailS (v c a)
  let prs : ∀ c : I0, (D c).α → List (Bits × Bits) := fun c a => pairUp (unpack (rest c a))
  have hv_len : ∀ c a, (v c a).length = c.n := fun c a => a.2
  have hu : PS D z u := PS.headD hin
  have hrest : PS D z rest := PS.tailS hin
  have hu_len : ∀ c a, (u c a).length ≤ c.n := by
    intro c a
    simp only [u, headD_unpack]
    exact (length_headS_le _).trans (hv_len c a).le
  have hrest_len : ∀ c a, (rest c a).length ≤ c.n := fun c a =>
    (length_tailS_le _).trans (hv_len c a).le
  have hitem_len : ∀ c a m, ((unpack (rest c a)).getD m []).length ≤ c.n := fun c a m =>
    (length_getD_unpack _ _).trans (hrest_len c a)
  have hcount : ∀ c a, (unpack (rest c a)).length ≤ c.n := fun c a =>
    (length_unpack_le _).trans (hrest_len c a)
  have hpl : ∀ c a, (prs c a).length = (unpack (rest c a)).length / 2 := by
    intro c a; simp [prs, pairUp_eq]
  have hpget : ∀ c a l (h : l < (prs c a).length), (prs c a)[l] =
      ((unpack (rest c a)).getD (2 * l) [], (unpack (rest c a)).getD (2 * l + 1) []) := by
    intro c a l h
    simp only [prs, pairUp_eq, List.getElem_map, List.getElem_range]
  -- the run of the replay
  let R : ∀ c : I0, ℕ → (D c).α → List (Bits × Bits) × List Bits := fun c l a =>
    ((prs c a).take l).foldl (stepF E V c.p.lam c.p.k c.B c.o (u c a)) ([], [])
  have hR0 : ∀ c a, R c 0 a = ([], []) := fun c a => rfl
  have hRs : ∀ c l a, R c (l + 1) a = if h : l < (prs c a).length then
      stepF E V c.p.lam c.p.k c.B c.o (u c a) (R c l a) ((prs c a)[l]) else R c l a := by
    intro c l a
    split
    · rename_i h
      simp only [R]
      rw [List.take_succ_eq_append_getElem h, List.foldl_append]
      rfl
    · rename_i h
      simp only [R]
      rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
  have hRlen : ∀ c l a, (R c l a).1.length = min l (prs c a).length ∧
      (R c l a).2.length = min l (prs c a).length := by
    intro c l a
    induction l with
    | zero => simp [hR0]
    | succ l ih =>
      rw [hRs]
      split
      · simp only [stepF, List.length_append, List.length_singleton, ih.1, ih.2]
        omega
      · rw [ih.1, ih.2]; omega
  -- length bounds
  have hmsg : ∀ (c : I0) (rd : ℕ), c.p.lam + rd ≤ c.w → ∀ (uu qE : Bits) (as : List Bits),
      qE.length ≤ c.n →
      (simJoint E V c.p.lam c.p.k c.B c.o uu rd qE as).length ≤ msgB P c.w := by
    intro c rd hrd uu qE as hq
    have hkw : c.p.k ≤ c.w := by unfold CIx.w; omega
    unfold simJoint msgB
    refine le_trans (length_pack_le _ (c.w + P.eval c.w) fun x hx => ?_) ?_
    · obtain ⟨m, _, rfl⟩ := List.mem_map.1 hx
      split
      · have h1 := length_getD_unpack qE (c.o.S.idxOf m)
        have : c.n ≤ c.w := by unfold CIx.w; omega
        unfold coordMsg
        omega
      · exact (hP _ _ _ _).trans (le_trans (eval_mono P hrd) (Nat.le_add_left _ _))
    · rw [List.length_map, List.length_range]
      exact Nat.mul_le_mul_right _ hkw
  have hnw : ∀ c : I0, c.n ≤ c.w := fun c => by unfold CIx.w; omega
  have hlnw : ∀ c : I0, c.p.lam + c.n ≤ c.w := fun c => by unfold CIx.w; omega
  have hjw : ∀ c : I0, c.p.lam + c.j ≤ c.w := fun c => by unfold CIx.w; omega
  -- history bounds
  have hflat : ∀ (l : List (Bits × Bits)) (m₁ m₂ : ℕ), (∀ p ∈ l, p.1.length ≤ m₁ ∧ p.2.length ≤ m₂) →
      (pack (flattenPairs l)).length ≤ l.length * ((2 * m₁ + 1) + (2 * m₂ + 1)) := by
    intro l m₁ m₂ h
    induction l with
    | nil => simp [flattenPairs, pack_nil]
    | cons p l ih =>
      have e : flattenPairs (p :: l) = p.1 :: p.2 :: flattenPairs l := rfl
      have h1 := h p (by simp)
      have h2 := ih fun q hq => h q (by simp [hq])
      rw [e, pack_cons, pack_cons, List.length_append, List.length_append, length_packOne,
        length_packOne, List.length_cons, Nat.add_mul, one_mul]
      omega
  let HB : I0 → ℕ := fun c => c.w * ((2 * msgB P c.w + 1) + (2 * c.w + 1))
  let SB : I0 → ℕ := fun c => c.s (q0 P c.w)
  have hview : ∀ (c : I0) (uu : Bits) (h : List (Bits × Bits)), uu.length ≤ c.n →
      h.length ≤ c.n → (∀ p ∈ h, p.1.length ≤ msgB P c.w ∧ p.2.length ≤ c.w) →
      (pack (flattenPairs h)).length ≤ HB c ∧
        (pack (controllerView (uu.take c.B.tape) h)).length ≤ viewB P c.w := by
    intro c uu h hu1 h1 h2
    have a1 : (pack (flattenPairs h)).length ≤ HB c :=
      (hflat h _ _ h2).trans (Nat.mul_le_mul_right _ (h1.trans (hnw c)))
    refine ⟨a1, ?_⟩
    unfold controllerView viewB
    rw [pack_cons, List.length_append, length_packOne]
    have : (uu.take c.B.tape).length ≤ c.w := by
      have := hnw c; simp; omega
    simp only [HB] at a1
    omega
  have hinv : ∀ c l a, (∀ p ∈ (R c l a).1, p.1.length ≤ msgB P c.w ∧ p.2.length ≤ c.w) ∧
      (∀ x ∈ (R c l a).2, x.length ≤ SB c) := by
    intro c l a
    induction l with
    | zero => simp [hR0]
    | succ l ih =>
      rw [hRs]
      split
      swap
      · exact ih
      rename_i h
      have hlen1 : (R c l a).1.length = l := by rw [(hRlen c l a).1]; omega
      have hln : l < c.n := by
        have h1 := hpl c a
        have h2 := hcount c a
        omega
      have hnew : ∀ p ∈ (stepF E V c.p.lam c.p.k c.B c.o (u c a) (R c l a) ((prs c a)[l])).1,
          p.1.length ≤ msgB P c.w ∧ p.2.length ≤ c.w := by
        intro p hp
        simp only [stepF, List.mem_append, List.mem_singleton] at hp
        rcases hp with hp | rfl
        · exact ih.1 p hp
        · refine ⟨hmsg c _ ?_ _ _ _ ?_, ?_⟩
          · have := hlnw c; omega
          · rw [hpget c a l h]; exact hitem_len _ _ _
          · rw [hpget c a l h]; exact (hitem_len _ _ _).trans (hnw c)
      refine ⟨hnew, fun x hx => ?_⟩
      simp only [stepF, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact ih.2 x hx
      have hvl := (hview c (u c a) _ (hu_len c a) (by
        simp only [stepF, List.length_append, List.length_singleton]; omega) hnew).2
      simp only [stepF] at hvl
      refine (length_of_computed (c.cc _ _).2 _ rfl).trans (c.mono ?_)
      have := hnw c
      unfold q0
      omega
  let W : I0 → ℕ := fun c => (2 * HB c + 1) + (2 * (c.w * (2 * SB c + 1)) + 1)
  have hRn : ∀ c l a, (R c l a).1.length ≤ c.n ∧ (R c l a).2.length ≤ c.n := by
    intro c l a
    have h1 := hpl c a
    have h2 := hcount c a
    rw [(hRlen c l a).1, (hRlen c l a).2]; omega
  have hbound : ∀ c l a, (encSt (R c l a)).length ≤ W c := by
    intro c l a
    have a1 := (hview c (u c a) _ (hu_len c a) (hRn c l a).1 (hinv c l a).1).1
    have a2 : (pack (R c l a).2).length ≤ c.w * (2 * SB c + 1) :=
      (length_pack_le _ _ (hinv c l a).2).trans
        (Nat.mul_le_mul_right _ ((hRn c l a).2.trans (hnw c)))
    unfold encSt
    rw [List.length_append, length_packOne, length_packOne]
    simp only [W]
    omega
  -- polynomial bounds
  have pbHB : PB z HB := by
    have h2 : PB z (fun c => 2 * c.w + 1) := PB.add (PB.mul (PB.const z 2) hw) (PB.const z 1)
    exact PB.mul hw (PB.add (PB.add (PB.mul (PB.const z 2) (pb_msgB P hw)) (PB.const z 1)) h2)
  have pbSB : PB z SB := hS
  have pbW : PB z W :=
    PB.add (PB.add (PB.mul (PB.const z 2) pbHB) (PB.const z 1))
      (PB.add (PB.mul (PB.const z 2) (PB.mul hw (PB.add (PB.mul (PB.const z 2) pbSB)
        (PB.const z 1)))) (PB.const z 1))
  -- the step circuit
  let stp : ∀ c : I0, ℕ → (D c).α → Bits → Bits := fun c l a S =>
    if decide (2 * l + 1 < (unpack (rest c a)).length) then
      TightPQRepetition.Main.packOne ((unpack S).getD 0 [] ++
        TightPQRepetition.Main.packOne (simJoint E V c.p.lam c.p.k c.B c.o (u c a) l
          ((unpack (rest c a)).getD (2 * l) []) (unpack ((unpack S).getD 1 []))) ++
        TightPQRepetition.Main.packOne ((unpack (rest c a)).getD (2 * l + 1) [])) ++
      TightPQRepetition.Main.packOne ((unpack S).getD 1 [] ++
        TightPQRepetition.Main.packOne (c.B.toVerifier l
          ((TightPQRepetition.Main.packOne ((u c a).take c.B.tape) ++ ((unpack S).getD 0 [] ++
            TightPQRepetition.Main.packOne (simJoint E V c.p.lam c.p.k c.B c.o (u c a) l
              ((unpack (rest c a)).getD (2 * l) []) (unpack ((unpack S).getD 1 []))) ++
            TightPQRepetition.Main.packOne ((unpack (rest c a)).getD (2 * l + 1) []))).take
              (viewB P c.w))))
    else S
  have hstep : PS (fun x : Σ c : I0, Fin c.n => (D x.1).ext (W x.1)) (fun x => z x.1)
      (fun x p => stp x.1 x.2.val p.1 p.2.val) := by
    let g : (Σ c : I0, Fin c.n) → I0 := fun x => x.1
    set D' : (Σ c : I0, Fin c.n) → Dom := fun x => (D x.1).ext (W x.1) with hD'
    set z' : (Σ c : I0, Fin c.n) → ℕ := fun x => z x.1 with hz'
    have hn' : PB z' (fun x => (D' x).n) :=
      PB.comp (PB.add hn (PB.mul (PB.const z 2) pbW)) g
    have hlam' : PB z' (fun x => x.1.p.lam) := PB.comp hlam g
    have hk' : PB z' (fun x => x.1.p.k) := PB.comp hk g
    have hl : PB z' (fun x => x.2.val) := by
      refine PB.le (PB.comp hnn g) fun x => le_of_lt x.2.2
    have h2l : PB z' (fun x => 2 * x.2.val) := PB.mul (PB.const z' 2) hl
    have h2l1 : PB z' (fun x => 2 * x.2.val + 1) := PB.add h2l (PB.const z' 1)
    have hu' : PS D' z' (fun x p => u x.1 p.1) := PS.ext hu hn g W
    have hr' : PS D' z' (fun x p => rest x.1 p.1) := PS.ext hrest hn g W
    have hst : PS D' z' (fun _ p => p.2.val) :=
      PS.state (fun x : Σ c : I0, Fin c.n => W x.1) (PB.comp pbW g) (fun x => D x.1)
    have h0 := PS.item hn' hst (k := fun _ => 0) (PB.const z' 0)
    have h1 := PS.item hn' hst (k := fun _ => 1) (PB.const z' 1)
    have hq := PS.item hn' hr' (k := fun x => 2 * x.2.val) h2l
    have hp2 := PS.item hn' hr' (k := fun x => 2 * x.2.val + 1) h2l1
    have hg := PBl.hasItem hn' hr' (k := fun x => 2 * x.2.val + 1) h2l1
    have hm := simJoint_PS E V hE hV D' z' hn' (fun x => x.1) hlam' hk' (fun x => x.2.val) hl
      (fun x p => unpack ((unpack p.2.val).getD 1 [])) hu' hq h1 (fun _ _ => rfl)
    have hH := PS.append (PS.append h0 (PS.packOne hm)) (PS.packOne hp2)
    have hin' := PS.take (PS.append (PS.packOne (PS.take hu' (fun x => x.1.B.tape))) hH)
      (fun x => viewB P x.1.w)
    have hans := PS.call hin' (fun x => x.1.B.toVerifier x.2.val) (fun x => viewB P x.1.w)
      (fun x => SB x.1) (PB.comp pbSB g) (fun x p => List.length_take_le _ _) (fun x m hm => by
        refine computedBySize_mono (x.1.cc x.2.val m).2 (x.1.mono ?_)
        have := hnw x.1
        have := x.2.2
        unfold q0
        omega)
    exact PS.ite hg (PS.append (PS.packOne hH) (PS.packOne (PS.append h1 (PS.packOne hans)))) hst
  have heq : ∀ c l a, l < c.n → encSt (R c (l + 1) a) = stp c l a (encSt (R c l a)) := by
    intro c l a _
    rw [hRs]
    have hc : (l < (prs c a).length) ↔ 2 * l + 1 < (unpack (rest c a)).length := by
      rw [hpl]; omega
    simp only [stp]
    by_cases h : l < (prs c a).length
    swap
    · rw [dif_neg h, if_neg (by simpa using hc.not.1 h)]
    rw [dif_pos h, if_pos (by simpa using hc.1 h), (encSt_head _).1, (encSt_head _).2,
      unpack_pack]
    have hlen1 : (R c l a).1.length = l := by rw [(hRlen c l a).1]; omega
    have hnew := (hinv c (l + 1) a).1
    have hcnt := (hRn c (l + 1) a).1
    rw [hRs, dif_pos h] at hnew hcnt
    have hvl := (hview c (u c a) _ (hu_len c a) hcnt hnew).2
    have e1 : (prs c a)[l].1 = (unpack (rest c a)).getD (2 * l) [] := by rw [hpget c a l h]
    have e2 : (prs c a)[l].2 = (unpack (rest c a)).getD (2 * l + 1) [] := by rw [hpget c a l h]
    simp only [stepF, hlen1, e1, e2] at hvl ⊢
    unfold encSt
    have e3 : ∀ (m x : Bits), pack (flattenPairs ((R c l a).1 ++ [(m, x)])) =
        pack (flattenPairs (R c l a).1) ++ TightPQRepetition.Main.packOne m ++
          TightPQRepetition.Main.packOne x := by
      intro m x
      rw [flattenPairs_snoc, pack_append]
      simp [pack]
    have e4 : ∀ y : Bits, pack ((R c l a).2 ++ [y]) =
        pack (R c l a).2 ++ TightPQRepetition.Main.packOne y := by
      intro y; rw [pack_append, pack_one]
    unfold controllerView at hvl ⊢
    rw [pack_cons, e3] at hvl
    rw [e3, e4, pack_cons, e3, List.take_of_length_le hvl]
  have hiter : PS D z (fun c a => encSt (R c c.n a)) := by
    refine PS.iterate hn (T := fun c => c.n) (W := W) hnn pbW (fun c l a => encSt (R c l a)) stp
      ?_ (fun c l a _ => hbound c l a) hstep heq
    refine (PS.const (D := D) (z := z) (fun _ => encSt ([], [])) (M := fun _ => 2)
      (PB.const z 2) (fun _ => ?_)).congr fun c a => by rw [hR0]
    simp [encSt, flattenPairs, pack, TightPQRepetition.Main.packOne]
  have hfull : ∀ c a, R c c.n a = simReplay E V c.p.lam c.p.k c.B c.o (u c a) (prs c a) := by
    intro c a
    have : (prs c a).length ≤ c.n := by
      have h1 := hpl c a
      have h2 := hcount c a
      omega
    simp only [R, simReplay_eq]
    rw [List.take_of_length_le this]
  have hH := PS.item hn hiter (k := fun _ => 0) (PB.const z 0)
  have hA := PS.item hn hiter (k := fun _ => 1) (PB.const z 1)
  have hH' : PS D z (fun c a => pack (flattenPairs (R c c.n a).1)) :=
    hH.congr fun c a => (encSt_head _).1.symm
  have hA' : PS D z (fun c a => pack (R c c.n a).2) :=
    hA.congr fun c a => (encSt_head _).2.symm
  constructor
  · -- the message for the core
    have hq : PS D z (fun c a => (unpack (rest c a)).getLastD []) :=
      getLast_PS hn (fun c a => unpack (rest c a)) hrest (fun _ _ => rfl)
    have hqlen : ∀ c a, ((unpack (rest c a)).getLastD []).length ≤ c.n := by
      intro c a
      rcases List.eq_nil_or_concat (unpack (rest c a)) with h | ⟨l', x, h⟩
      · simp [h]
      · have : x ∈ unpack (rest c a) := by simp [h]
        rw [h]
        simpa using (length_le_of_mem_unpack _ x this).trans (hrest_len c a)
    have hm := simJoint_PS E V hE hV D z hn (fun c => c) hlam hk (fun c => c.j) hj
      (fun c a => (R c c.n a).2) hu hq hA' (fun _ _ => unpack_pack _)
    have hin' := PS.take (PS.append (PS.append (PS.packOne (PS.take hu (fun c => c.B.tape))) hH')
      (PS.packOne hm)) (fun c => viewB P c.w + (2 * msgB P c.w + 1))
    have hcall := PS.call hin' (fun c => c.B.toCore c.j)
      (fun c => viewB P c.w + (2 * msgB P c.w + 1)) SB pbSB (fun c a => List.length_take_le _ _)
      (fun c m hm => by
        refine computedBySize_mono (c.cc c.j m).1 (c.mono ?_)
        have : c.j ≤ c.w := by unfold CIx.w; omega
        unfold q0
        omega)
    refine hcall.congr fun c a => ?_
    show (simAdversary E V c.p.lam c.p.k c.B c.o).toCore c.j (v c a) = _
    simp only [simAdversary]
    have e1 : (unpack (v c a)).tail = unpack (rest c a) := (unpack_tailS _).symm
    rw [e1]
    show c.B.toCore c.j (pack (controllerView ((u c a).take c.B.tape)
        (simReplay E V c.p.lam c.p.k c.B c.o (u c a) (prs c a)).1 ++ [_])) = _
    rw [← hfull]
    congr 1
    have hvl := (hview c (u c a) _ (hu_len c a) (hRn c c.n a).1 (hinv c c.n a).1).2
    have hml := hmsg c c.j (hjw c) (u c a) ((unpack (rest c a)).getLastD []) (R c c.n a).2
      (hqlen c a)
    unfold controllerView at hvl ⊢
    rw [pack_append, pack_cons, pack_one]
    rw [pack_cons] at hvl
    have h5 := length_packOne (simJoint E V c.p.lam c.p.k c.B c.o (u c a) c.j
      ((unpack (rest c a)).getLastD []) (R c c.n a).2)
    rw [List.length_append] at hvl
    refine Eq.symm (List.take_of_length_le ?_)
    rw [List.length_append, List.length_append]
    omega
  · -- the answer
    have hlast : PS D z (fun c a => (R c c.n a).2.getLastD []) :=
      getLast_PS hn (fun c a => (R c c.n a).2) hA' (fun _ _ => unpack_pack _)
    have hSl : PB z (fun c => c.o.S.length) := PB.le hk fun c => c.wf.2.1
    let g : (Σ c : I0, Fin c.o.S.length) → I0 := fun x => x.1
    have hn' : PB (fun x : Σ c : I0, Fin c.o.S.length => z x.1) (fun x => (D x.1).n) :=
      PB.comp hn g
    have hidx : PB (fun x : Σ c : I0, Fin c.o.S.length => z x.1)
        (fun x => x.1.o.S.getD x.2.val 0) := by
      refine PB.le (PB.comp hk g) fun x => le_of_lt ?_
      have h : x.2.val < x.1.o.S.length := x.2.2
      rw [List.getD_eq_getElem _ _ h]
      exact x.1.wf.2.2.2.1 _ (List.getElem_mem h)
    have hbody := PS.packOne (PS.item (D := fun x : Σ c : I0, Fin c.o.S.length => D x.1)
      (z := fun x => z x.1) hn' (f := fun x a => (R x.1 x.1.n a).2.getLastD [])
      (PS.reindex hlast g) (k := fun x => x.1.o.S.getD x.2.val 0) hidx)
    have := PS.concat hn hSl (f := fun c l a => TightPQRepetition.Main.packOne
      ((unpack ((R c c.n a).2.getLastD [])).getD (c.o.S.getD l 0) [])) hbody
    refine this.congr fun c a => ?_
    show (simAdversary E V c.p.lam c.p.k c.B c.o).toVerifier c.j (v c a) = _
    simp only [simAdversary]
    show pack (c.o.S.map fun j => coordMsg j
        ((simReplay E V c.p.lam c.p.k c.B c.o (u c a) (pairUp (unpack (v c a)).tail)).2.getLastD
          [])) = _
    have e1 : (unpack (v c a)).tail = unpack (rest c a) := (unpack_tailS _).symm
    rw [e1]
    show pack (c.o.S.map fun j => coordMsg j
        ((simReplay E V c.p.lam c.p.k c.B c.o (u c a) (prs c a)).2.getLastD [])) = _
    rw [← hfull, pack_map_eq _ _ 0]
    rfl

variable {E V}

/-- A key chain has polynomially many bits. -/
lemma chain_bound (hE : E.IsEfficient) (hV : V.IsEfficient) :
    ∃ C : ℕ → ℕ, PolyBound C ∧ Monotone C ∧ ∀ lam, chainCoins E V lam ≤ C lam := by
  obtain ⟨sq, ⟨Q, hQ⟩, hq⟩ := qLen_bound V hV
  obtain ⟨_, ⟨Sk, hSk⟩, ⟨G, hG⟩, ⟨s, ⟨Se, hSe⟩, hs⟩, _, _, _, _, _⟩ := hE
  obtain ⟨⟨R, hR⟩, _⟩ := hV
  let T : Polynomial ℕ := R * (G + Se.comp (Polynomial.X + Q.comp (Polynomial.X + R)) +
    Se.comp (Polynomial.X + Sk))
  refine ⟨fun n => T.eval n, polyBound_eval T, fun a b h => eval_mono T h, fun lam => ?_⟩
  have hbl : ∀ l ∈ (List.range (V.rounds lam)).map (blockLen E V lam),
      l ≤ (G + Se.comp (Polynomial.X + Q.comp (Polynomial.X + R)) +
        Se.comp (Polynomial.X + Sk)).eval lam := by
    intro x hx
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hx
    have hl' := List.mem_range.1 hl
    have e1 : E.encCoins lam (V.qLen lam l) ≤
        (Se.comp (Polynomial.X + Q.comp (Polynomial.X + R))).eval lam := by
      refine (hs lam _).1.trans ((hSe _).trans ?_)
      rw [Polynomial.eval_comp]
      refine eval_mono _ ?_
      rw [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_comp]
      refine Nat.add_le_add_left ((hq lam l).trans ((hQ _).trans (eval_mono _ ?_))) _
      rw [Polynomial.eval_add, Polynomial.eval_X]
      have := hR lam
      omega
    have e2 : E.encCoins lam (E.skLen lam) ≤ (Se.comp (Polynomial.X + Sk)).eval lam := by
      refine (hs lam _).1.trans ((hSe _).trans ?_)
      rw [Polynomial.eval_comp]
      refine eval_mono _ ?_
      rw [Polynomial.eval_add, Polynomial.eval_X]
      exact Nat.add_le_add_left (hSk lam) _
    have e3 := hG lam
    unfold blockLen
    simp only [Polynomial.eval_add]
    split <;> omega
  unfold chainCoins blocksBefore
  refine (List.sum_le_card_nsmul _ _ hbl).trans ?_
  simp only [List.length_map, List.length_range, smul_eq_mul, T, Polynomial.eval_mul]
  exact Nat.mul_le_mul_right _ (hR lam)

/-- Part (a) of the lemma: the cost of `A_S`. -/
theorem sim_cost (hE : E.IsEfficient) (V : Verifier) (hV : V.IsEfficient) :
    ∃ q : ℕ → ℕ, PolyBound q ∧
      ∀ (p : PreParams) (o : PreOutput) (B : Strategy) (s : ℕ → ℕ),
        o.IsWellFormed V p → Monotone s → B.ControllerCost s →
        (simAdversary E V p.lam p.k B o).size ≤ B.size + q (p.lam + p.k) ∧
        (simAdversary E V p.lam p.k B o).ControllerCost
          (fun n => q (p.lam + p.k + n + s (q (p.lam + p.k + n)))) := by
  obtain ⟨P, hP⟩ := hatQuery_len E V hE hV
  obtain ⟨h1, h2⟩ := sim_PS E V hE hV P hP
  obtain ⟨S1, ⟨c1, d1, hS1⟩, k1⟩ := computed_of_PS (z := fun c : CIx E V => c.sz P)
    (n := fun c => c.n)
    (f := fun c x => (simAdversary E V c.p.lam c.p.k c.B c.o).toCore c.j x) h1
  obtain ⟨S2, ⟨c2, d2, hS2⟩, k2⟩ := computed_of_PS (z := fun c : CIx E V => c.sz P)
    (n := fun c => c.n)
    (f := fun c x => (simAdversary E V c.p.lam c.p.k c.B c.o).toVerifier c.j x) h2
  have hchain := chain_bound (E := E) (V := V) hE hV
  obtain ⟨C, hC, hCm, hCb⟩ := hchain
  let u : ℕ → ℕ := fun w => c1 * (w + 1) ^ d1 + c2 * (w + 1) ^ d2
  have hu : ∀ a b, a ≤ b → u a ≤ u b := fun a b h =>
    add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  have hq0m : ∀ a b, a ≤ b → q0 P a ≤ q0 P b := by
    intro a b h
    have hm : msgB P a ≤ msgB P b :=
      Nat.mul_le_mul h (by have := eval_mono P h; omega)
    have hv : viewB P a ≤ viewB P b := by
      unfold viewB
      exact add_le_add (by omega) (Nat.mul_le_mul h (by omega))
    unfold q0
    omega
  let q : ℕ → ℕ := fun w => w * C w + q0 P w + u w
  have hqm : ∀ a b, a ≤ b → q a ≤ q b := fun a b h =>
    add_le_add (add_le_add (Nat.mul_le_mul h (hCm h)) (hq0m a b h)) (hu a b h)
  have hqp : PolyBound q := by
    have pid : PolyBound (fun n => n) := polyBound_id
    have ppow : ∀ c d : ℕ, PolyBound (fun w => c * (w + 1) ^ d) := fun c d =>
      polyBound_mul (polyBound_const c) (polyBound_pow (polyBound_add pid (polyBound_const 1)) d)
    have pq0 : PolyBound (q0 P) := by
      have pP : PolyBound (fun n => P.eval n) := polyBound_eval P
      have pm : PolyBound (msgB P) :=
        polyBound_mul pid (polyBound_add (polyBound_mul (polyBound_const 2)
          (polyBound_add pid pP)) (polyBound_const 1))
      have p2 : PolyBound (fun w => 2 * w + 1) :=
        polyBound_add (polyBound_mul (polyBound_const 2) pid) (polyBound_const 1)
      have pm2 : PolyBound (fun w => 2 * msgB P w + 1) :=
        polyBound_add (polyBound_mul (polyBound_const 2) pm) (polyBound_const 1)
      have pv : PolyBound (viewB P) :=
        polyBound_add p2 (polyBound_mul pid (polyBound_add pm2 p2))
      exact polyBound_add (polyBound_add pid pv) pm2
    exact polyBound_add (polyBound_add (polyBound_mul pid hC) pq0)
      (polyBound_add (ppow c1 d1) (ppow c2 d2))
  refine ⟨q, hqp, fun p o B s hwf hmono hcc => ⟨?_, fun j n => ?_⟩⟩
  · have h1 : p.k * chainCoins E V p.lam ≤ q (p.lam + p.k) := by
      have : p.k * chainCoins E V p.lam ≤ (p.lam + p.k) * C (p.lam + p.k) :=
        Nat.mul_le_mul (Nat.le_add_left _ _) ((hCb _).trans (hCm (Nat.le_add_right _ _)))
      simp only [q]
      omega
    simp only [Strategy.size, simAdversary, simChunk]
    omega
  · let c : CIx E V := ⟨p, o, B, s, j, n, hwf, hmono, hcc⟩
    have hw : p.lam + p.k + (j + n) = c.w := by simp [CIx.w, c, Nat.add_assoc]
    have hz : c.sz P ≤ c.w + s (q c.w) := by
      refine Nat.add_le_add_left (hmono ?_) _
      show q0 P c.w ≤ q c.w
      simp only [q]; omega
    have key : u (c.sz P) ≤ q (p.lam + p.k + (j + n) + s (q (p.lam + p.k + (j + n)))) := by
      rw [hw]
      refine (hu _ _ hz).trans ?_
      show u _ ≤ _ * _ + _ + u _
      omega
    constructor
    · refine computedBySize_mono (k1 c) (le_trans ?_ key)
      exact (hS1 c).trans (Nat.le_add_right _ _)
    · refine computedBySize_mono (k2 c) (le_trans ?_ key)
      exact (hS2 c).trans (Nat.le_add_left _ _)

end Sim

end TightPQRepetition.Main.Dev.L37
end

section
set_option autoImplicit false

namespace TightPQRepetition.Main

theorem chk_lemma_3_7 (E : EncScheme) (hE : E.IsEfficient) (V : Verifier) (hV : V.IsEfficient) :
    ∃ T : Preprocessor, T.IsEfficient ∧
      (∃ q : ℕ → ℕ, PolyBound q ∧
        ∀ (p : PreParams) (o : PreOutput) (B : Strategy) (s : ℕ → ℕ),
          o.IsWellFormed V p → Monotone s → B.ControllerCost s →
          (simAdversary E V p.lam p.k B o).size ≤ B.size + q (p.lam + p.k) ∧
          (simAdversary E V p.lam p.k B o).ControllerCost
            (fun n => q (p.lam + p.k + n + s (q (p.lam + p.k + n))))) ∧
      ∀ (p : PreParams) (B : Strategy), B.Valid → 1 ≤ p.k → p.t ≤ p.k → 0 < p.ν → p.ν ≤ 1 →
        0 ≤ p.ε → p.ε ≤ 1 → ∀ aν aε : Bits,
        IsApprox p.ν (T.prec p.index) aν → IsApprox p.ε (T.prec p.index) aε →
        T.outputProb E V p aν aε B (fun o => o.IsWellFormed V p) = 1 ∧
        (binomTail p.k p.t p.ε + p.ν ≤ B.acceptProb (hatPar E V p.k p.t) p.lam →
          1 - (1 / 2 : ℝ) ^ p.lam ≤
            T.outputProb E V p aν aε B (fun o => o.IsGood E V B p)) :=
  ⟨PreImpl.TP E V, PreImpl.preprocessor_efficient E V hE hV, Dev.L37.sim_cost hE V hV,
    fun p B hB hk htk hν0 hν1 hε0 hε1 aν aε haν haε =>
      PreImpl.preprocessor_correct E V p B hB hk htk hν0 hν1 hε0 hε1 aν aε haν haε⟩

end TightPQRepetition.Main
end

theorem solution : type_of% @TightPQRepetition.Main.chk_lemma_3_7 := @TightPQRepetition.Main.chk_lemma_3_7
