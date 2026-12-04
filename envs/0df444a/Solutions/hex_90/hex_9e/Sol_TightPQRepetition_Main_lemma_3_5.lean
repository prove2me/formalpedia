-- Prove2me | solution 1 for TightPQRepetition.Main.lemma_3_5
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T13:19:51.004539+00:00
-- url     : https://prove2.me/submissions/4291964a-c33f-4fd5-a0df-7b3fd77bd721

import Mathlib
import Definitions.hex_98.hex_5e.Def_TightPQRepetition_Main_Complexity
import Definitions.hex_60.hex_a1.Def_TightPQRepetition_Main_Quantum
import Definitions.hex_dd.hex_87.Def_TightPQRepetition_Main_Preprocess
import Definitions.hex_98.hex_5e.Def_TightPQRepetition_Main_Encryption
import Theorems.hex_eb.hex_e8.Thm_TightPQRepetition_Main_QFHESim_single_copy_completeness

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

lemma embedOp_mulVec {k n : ℕ} (M : Matrix (Qubits k) (Qubits k) ℂ) (w : Fin k ↪ Fin n)
    (v : Qubits n → ℂ) (y : Qubits n) :
    (embedOp M w *ᵥ v) y = ∑ u : Qubits k, M (y ∘ w) u * v (Function.extend w u y) := by
  classical
  have hfw : ∀ u : Qubits k, Function.extend w u y ∘ w = u := fun u =>
    funext fun b => w.injective.extend_apply u y b
  have hfo : ∀ (u : Qubits k) a, a ∉ Set.range w → Function.extend w u y a = y a :=
    fun u a ha => Function.extend_apply' u y a ha
  have hinj : Function.Injective (fun u : Qubits k => Function.extend w u y) := fun u u' h => by
    rw [← hfw u, ← hfw u']; exact congrArg (fun f => f ∘ w) h
  simp only [Matrix.mulVec, dotProduct]
  rw [← Finset.sum_subset (Finset.subset_univ
    (Finset.univ.image fun u : Qubits k => Function.extend w u y))]
  · rw [Finset.sum_image (fun a _ b _ h => hinj h)]
    refine Finset.sum_congr rfl fun u _ => ?_
    have h1 : ∀ a : Fin n, a ∉ Set.range w → y a = Function.extend w u y a :=
      fun a ha => (hfo u a ha).symm
    simp only [embedOp, Matrix.of_apply]
    rw [if_pos h1, hfw]
  · intro z _ hz
    simp only [embedOp, Matrix.of_apply]
    rw [if_neg, zero_mul]
    intro h1
    apply hz
    refine Finset.mem_image.2 ⟨z ∘ w, Finset.mem_univ _, ?_⟩
    funext a
    by_cases ha : a ∈ Set.range w
    · obtain ⟨b, rfl⟩ := ha
      exact w.injective.extend_apply _ _ _
    · rw [hfo _ a ha]; exact h1 a ha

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

lemma pack_map_range (k : ℕ) (g : ℕ → Bits) :
    pack ((List.range k).map g) =
      (List.range k).flatMap (fun j => TightPQRepetition.Main.packOne (g j)) := by
  simp [pack, List.flatMap_map]

/-! ## Bounds from `PolyBound` -/

variable {I : Type} {D : I → Dom} {z : I → ℕ}

lemma pb_poly {s : ℕ → ℕ} (hs : PolyBound s) {g : I → ℕ} (hg : PB z g) :
    ∃ h : I → ℕ, PB z h ∧ ∀ i m, m ≤ g i → s m ≤ h i := by
  obtain ⟨P, hP⟩ := hs
  refine ⟨fun i => P.eval (g i), PB.polyBound (polyBound_eval P) hg (fun i => le_rfl),
    fun i m hm => (hP m).trans (eval_mono P hm)⟩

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

end Hat

end TightPQRepetition.Main.Dev.L37
end

section
set_option autoImplicit false

/-! The cost of the simulating adversary `A_S`. -/

namespace TightPQRepetition.Main.Dev.L37

open TightPQRepetition.Main TightPQRepetition.Main.Dev.Circ MIPRE.SAT

variable {I : Type} {D : I → Dom} {z : I → ℕ}

lemma length_of_computed {f : Bits → Bits} {n s : ℕ} (h : ComputedBySize f n s) (x : Bits)
    (hx : x.length = n) : (f x).length ≤ s := by
  obtain ⟨L, C, hL, _, k⟩ := h
  have := (k x hx).1
  rw [length_packOne] at this
  omega

/-! ## The simulating adversary -/

section Sim

variable (E : EncScheme) (V : Verifier)

variable {E V}

variable (P : Polynomial ℕ)

variable (E V)

variable {E V}

variable (E V)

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

end Sim

end TightPQRepetition.Main.Dev.L37
end

section
set_option autoImplicit false

namespace TightPQRepetition.Main.Dev.Prob

open QAlgorithms Matrix TightPQRepetition.Main

lemma embedOp_mul_eq {k n : ℕ} (A B : Matrix (Qubits k) (Qubits k) ℂ) (w : Fin k ↪ Fin n) :
    embedOp (A * B) w = embedOp A w * embedOp B w := by
  classical
  ext y z
  simp only [embedOp, Matrix.mul_apply, Matrix.of_apply]
  by_cases hyz : ∀ a : Fin n, a ∉ Set.range w → y a = z a
  · rw [if_pos hyz]
    let f : Qubits k → Qubits n := fun u a =>
      if h : ∃ b, w b = a then u h.choose else y a
    have hfw : ∀ u, f u ∘ w = u := by
      intro u; funext b
      have h : ∃ b', w b' = w b := ⟨b, rfl⟩
      have : h.choose = b := w.injective h.choose_spec
      simp [f, h, this]
    have hfo : ∀ u a, a ∉ Set.range w → f u a = y a := by
      intro u a ha
      have : ¬ ∃ b, w b = a := fun h => ha h
      simp [f, this]
    have hinj : Function.Injective f := fun u v h => by
      rw [← hfw u, ← hfw v, h]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))]
    · rw [Finset.sum_image (fun a _ b _ h => hinj h)]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      have h1 : ∀ a : Fin n, a ∉ Set.range w → y a = f u a := fun a ha => (hfo u a ha).symm
      have h2 : ∀ a : Fin n, a ∉ Set.range w → f u a = z a := fun a ha => by
        rw [hfo u a ha]; exact hyz a ha
      rw [if_pos h1, if_pos h2, hfw]
    · intro x _ hx
      by_cases h1 : ∀ a : Fin n, a ∉ Set.range w → y a = x a
      · exfalso; apply hx
        refine Finset.mem_image.2 ⟨x ∘ w, Finset.mem_univ _, ?_⟩
        funext a
        by_cases ha : ∃ b, w b = a
        · simp only [f, dif_pos ha, Function.comp_apply, ha.choose_spec]
        · rw [hfo _ a ha]; exact h1 a ha
      · rw [if_neg h1, zero_mul]
  · rw [if_neg hyz]
    symm
    refine Finset.sum_eq_zero (fun x _ => ?_)
    split_ifs with h1 h2
    · exact absurd (fun a ha => (h1 a ha).trans (h2 a ha)) hyz
    all_goals simp

lemma embedOp_star {k n : ℕ} (A : Matrix (Qubits k) (Qubits k) ℂ) (w : Fin k ↪ Fin n) :
    star (embedOp A w) = embedOp (star A) w := by
  classical
  ext y z
  simp only [embedOp, Matrix.star_apply, Matrix.of_apply]
  have : (∀ a : Fin n, a ∉ Set.range w → z a = y a) ↔ (∀ a : Fin n, a ∉ Set.range w → y a = z a) :=
    ⟨fun h a ha => (h a ha).symm, fun h a ha => (h a ha).symm⟩
  by_cases h : ∀ a : Fin n, a ∉ Set.range w → y a = z a
  · rw [if_pos h, if_pos (this.2 h)]
  · rw [if_neg h, if_neg (mt this.1 h), star_zero]

lemma embedOp_unitary {k n : ℕ} {A : Matrix (Qubits k) (Qubits k) ℂ}
    (hA : A ∈ Matrix.unitaryGroup (Qubits k) ℂ) (w : Fin k ↪ Fin n) :
    embedOp A w ∈ Matrix.unitaryGroup (Qubits n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hA ⊢
  rw [embedOp_star, ← embedOp_mul_eq, hA, embedOp_one]

lemma circuit_unitary {n : ℕ} (c : QCircuit n) :
    c.unitary ∈ Matrix.unitaryGroup (Qubits n) ℂ := by
  unfold Circuit.unitary
  refine list_prod_mem (fun x hx => ?_)
  rw [List.mem_reverse, List.mem_map] at hx
  obtain ⟨g, _, rfl⟩ := hx
  exact embedOp_unitary g.mem.2 g.wires

lemma loadX_unitary {n : ℕ} (w : List (Fin n)) (x : Bits) :
    loadX w x ∈ Matrix.unitaryGroup (Qubits n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext y z
  simp only [Matrix.mul_apply, Matrix.star_apply, loadX, Matrix.of_apply]
  let m := flipMask w x
  have hx : ∀ y z : Qubits n, (y = fun a => xor (z a) (m a)) ↔ (y = fun a => xor (z a) (m a)) :=
    fun _ _ => Iff.rfl
  rw [Finset.sum_eq_single (fun a => xor (y a) (m a))]
  · rw [if_pos rfl]
    have : ((fun a => xor (y a) (m a)) = fun a => xor (z a) (m a)) ↔ y = z := by
      constructor
      · intro h; funext a
        have := congrFun h a
        simpa using this
      · rintro rfl; rfl
    by_cases h : y = z
    · subst h; simp [m]
    · rw [if_neg (mt this.1 h)]; simp [h]
  · intro b _ hb
    have : ¬ b = fun a => xor (y a) (flipMask w x a) := hb
    rw [if_neg this]; simp
  · simp

lemma norm_act_unitary {ι : Type*} [Fintype ι] [DecidableEq ι] {U : Matrix ι ι ℂ}
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) (v : EuclideanSpace ℂ ι) :
    ‖act U v‖ = ‖v‖ := by
  have h : act U v = Matrix.toEuclideanLin U v := rfl
  have hU' : Uᴴ * U = 1 := by
    have := Matrix.mem_unitaryGroup_iff'.1 hU
    simpa [Matrix.star_eq_conjTranspose] using this
  have key : ‖act U v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [h, ← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ),
      ← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    have : Matrix.toEuclideanLin Uᴴ (Matrix.toEuclideanLin U v) = v := by
      simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, hU']
    rw [this]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 key

lemma act_mul {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) :
    act (A * B) v = act A (act B v) := by
  simp [act, Matrix.mulVec_mulVec]

lemma sum_outcomeProj {n : ℕ} (w : List (Fin n)) (v : EuclideanSpace ℂ (Qubits n)) :
    ∑ c : Qubits w.length, ‖act (outcomeProj w (toBits c)) v‖ ^ 2 = ‖v‖ ^ 2 := by
  classical
  simp only [EuclideanSpace.norm_sq_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  have hv : ∀ c : Qubits w.length, (act (outcomeProj w (toBits c)) v) y =
      if w.map y = toBits c then v y else 0 := by
    intro c
    simp [act, outcomeProj, Matrix.mulVec_diagonal]
  simp only [hv]
  have : ∀ c : Qubits w.length, (w.map y = toBits c) ↔ c = fun i => y (w.get i) := by
    intro c
    have e : w.map y = List.ofFn (fun i => y (w.get i)) := by
      apply List.ext_getElem <;> simp
    rw [e]
    unfold toBits
    rw [List.ofFn_inj]
    exact eq_comm
  simp only [this, apply_ite (fun z : ℂ => ‖z‖ ^ 2), norm_zero]
  rw [Finset.sum_eq_single (fun i => y (w.get i))]
  · simp
  · intro b _ hb; rw [if_neg hb]; simp
  · simp

lemma outcomeList_snoc (S : Strategy) {m : ℕ} (f : S.Outcomes (m + 1)) :
    S.outcomeList f = S.outcomeList (m := m) (fun j => f j.castSucc) ++ [toBits (f (Fin.last m))] := by
  unfold Strategy.outcomeList
  rw [List.ofFn_succ']
  simp [List.concat_eq_append]

lemma run_append (S : Strategy) (query : ℕ → List Bits → Bits) (u : Bits) (cs : List Bits)
    (c : Bits) : S.run query u (cs ++ [c]) = S.runStep query u (S.run query u cs) c := by
  simp [Strategy.run, List.foldl_append]

lemma run_hist_length (S : Strategy) (query : ℕ → List Bits → Bits) (u : Bits) (cs : List Bits) :
    (S.run query u cs).hist.length = cs.length := by
  induction cs using List.reverseRecOn with
  | nil => rfl
  | append_singleton l c ih => rw [run_append]; simp [Strategy.runStep, ih]

lemma sum_step (S : Strategy) (hS : S.Valid) (query : ℕ → List Bits → Bits) (u : Bits)
    (st : RunState S.n) (j : ℕ) (hj : st.hist.length = j) :
    ∑ c : Qubits (S.outLen j), ‖(S.runStep query u st (toBits c)).ket‖ ^ 2 = ‖st.ket‖ ^ 2 := by
  subst hj
  simp only [Strategy.runStep, act_mul]
  have := sum_outcomeProj (S.stepAt st.hist.length).outW
    (act ((S.stepAt st.hist.length).op
      (S.toCore st.hist.length (pack (controllerView u st.hist ++
        [query st.hist.length st.answers])))) st.ket)
  refine this.trans ?_
  rw [norm_act_unitary]
  unfold RoundStep.op
  exact mul_mem (circuit_unitary _) (loadX_unitary _ _)

lemma sum_run (S : Strategy) (hS : S.Valid) (query : ℕ → List Bits → Bits) (u : Bits) (m : ℕ) :
    ∑ f : S.Outcomes m, ‖(S.run query u (S.outcomeList f)).ket‖ ^ 2 = 1 := by
  induction m with
  | zero =>
    rw [Fintype.sum_unique]
    have h0 : ∀ f : S.Outcomes 0, S.outcomeList f = [] := fun f => by simp [Strategy.outcomeList]
    simp only [h0]
    have : ‖S.init‖ = 1 := hS.1
    simp [Strategy.run, this]
  | succ m ih =>
    rw [← ih]
    let e := Fin.snocEquiv (fun j : Fin (m + 1) => Qubits (S.outLen j))
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun g _ => ?_)
    have := sum_step S hS query u (S.run query u (S.outcomeList g)) m
      (by rw [run_hist_length]; simp [Strategy.outcomeList])
    refine Eq.trans (Finset.sum_congr rfl (fun c _ => ?_)) this
    have hl : S.outcomeList (e (c, g)) = S.outcomeList g ++ [toBits c] := by
      rw [outcomeList_snoc]
      have h1 : (fun j : Fin m => e (c, g) j.castSucc) = g := by
        funext j; simp [e, Fin.snocEquiv]
      have h2 : e (c, g) (Fin.last m) = c := by simp [e, Fin.snocEquiv]
      rw [h1, h2]
    rw [hl, run_append]

lemma avgCoins_mono (c : ℕ) {g h : Bits → ℝ} (H : ∀ r, g r ≤ h r) : avgCoins c g ≤ avgCoins c h := by
  unfold avgCoins
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun r _ => H _)) (by positivity)

lemma avgCoins_const (c : ℕ) (a : ℝ) : avgCoins c (fun _ => a) = a := by
  unfold avgCoins
  simp [Finset.sum_const, Qubits]

open Classical in
lemma eventProb_le_one (S : Strategy) (hS : S.Valid) (V : Verifier) (lam : ℕ)
    (E : Bits → List (Bits × Bits) → Prop) : S.eventProb V lam E ≤ 1 := by
  unfold Strategy.eventProb
  refine le_trans (avgCoins_mono _ (h := fun _ => 1) (fun r => ?_)) (avgCoins_const _ _).le
  refine le_trans (avgCoins_mono _ (h := fun _ => 1) (fun u => ?_)) (avgCoins_const _ _).le
  refine le_trans (Finset.sum_le_sum (fun f _ => ?_))
    (sum_run S hS (V.query lam r) u (V.rounds lam)).le
  unfold Strategy.runAgainst
  split_ifs
  · exact le_rfl
  · positivity

lemma acceptProb_le_one (S : Strategy) (hS : S.Valid) (V : Verifier) (lam : ℕ) :
    S.acceptProb V lam ≤ 1 := eventProb_le_one S hS V lam _

end TightPQRepetition.Main.Dev.Prob
end

section
set_option autoImplicit false

/-! Claim 5.4.1: the hybrid argument. -/

namespace TightPQRepetition.Main.Dev.C541

open QAlgorithms TightPQRepetition.Main TightPQRepetition.Main.Dev.Circ
  TightPQRepetition.Main.Dev.Rev

/-! ## `unpack` -/

lemma unpackAux_pairs (x rest cur : Bits) :
    unpackAux (pairs x ++ rest) cur = unpackAux rest (x.reverse ++ cur) := by
  induction x generalizing cur with
  | nil => simp [pairs]
  | cons b x ih =>
    have : pairs (b :: x) ++ rest = true :: b :: (pairs x ++ rest) := by simp [pairs]
    rw [this, unpackAux, ih]
    simp

lemma unpack_pack (l : List Bits) : unpack (pack l) = l := by
  unfold unpack
  induction l with
  | nil => rfl
  | cons a l ih =>
    have : pack (a :: l) = pairs a ++ (false :: pack l) := by
      simp [pack, packOne_eq]
    rw [this, unpackAux_pairs, unpackAux, ih]
    simp

lemma pack_two (u v : Bits) : pack [u, v] = packOne u ++ packOne v := by simp [pack]

lemma length_pack_two (u v : Bits) : (pack [u, v]).length = 2 * u.length + 2 * v.length + 2 := by
  rw [pack_two, List.length_append, length_packOne, length_packOne]; omega

lemma ofFn_getD (s : Bits) (L : ℕ) (h : s.length = L) :
    List.ofFn (fun i : Fin L => s.getD i false) = s := by
  subst h
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  rw [List.getElem_ofFn, List.getD_eq_getElem _ _ h2]

/-! ## Averages over coins -/

lemma toBits_length {n : ℕ} (x : Qubits n) : (toBits x).length = n := by simp [toBits]

lemma avgCoins_congr (c : ℕ) {g h : Bits → ℝ} (H : ∀ r : Bits, r.length = c → g r = h r) :
    avgCoins c g = avgCoins c h := by
  unfold avgCoins
  rw [Finset.sum_congr rfl fun r _ => H (toBits r) (toBits_length r)]

lemma avgCoins_const (c : ℕ) (a : ℝ) : avgCoins c (fun _ => a) = a := by
  unfold avgCoins
  rw [Finset.sum_const, Finset.card_univ]
  simp

lemma avgCoins_comm (a b : ℕ) (f : Bits → Bits → ℝ) :
    avgCoins a (fun u => avgCoins b (fun v => f u v)) =
      avgCoins b (fun v => avgCoins a (fun u => f u v)) := by
  unfold avgCoins
  rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
  ring

lemma avgCoins_append (a b : ℕ) (f : Bits → ℝ) :
    avgCoins (a + b) f = avgCoins a (fun u => avgCoins b (fun v => f (u ++ v))) := by
  unfold avgCoins
  rw [← Finset.mul_sum, ← mul_assoc, ← mul_inv, ← pow_add, ← Fintype.sum_prod_type']
  congr 1
  refine (Fintype.sum_equiv (Fin.appendEquiv a b) _ _ (fun p => ?_)).symm
  simp [toBits, Fin.appendEquiv, List.ofFn_fin_append]

/-- Overwrite the bits of `r` from position `p` by `u`. -/
def splice (r : Bits) (p : ℕ) (u : Bits) : Bits := r.take p ++ (u ++ r.drop (p + u.length))

lemma avgCoins_resample (N p k : ℕ) (h : p + k ≤ N) (f : Bits → ℝ) :
    avgCoins N f = avgCoins N (fun r => avgCoins k (fun u => f (splice r p u))) := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le h
  have key : ∀ g : Bits → ℝ, avgCoins (p + k + q) g =
      avgCoins p (fun u1 => avgCoins k (fun u2 => avgCoins q (fun u3 => g (u1 ++ (u2 ++ u3))))) := by
    intro g
    rw [Nat.add_assoc, avgCoins_append]
    simp only [avgCoins_append k q]
  rw [key, key]
  refine avgCoins_congr p fun u1 h1 => ?_
  have e : avgCoins k (fun u2 => avgCoins q (fun u3 =>
        avgCoins k (fun u => f (splice (u1 ++ (u2 ++ u3)) p u)))) =
      avgCoins k (fun _ => avgCoins q (fun u3 => avgCoins k (fun u => f (u1 ++ (u ++ u3))))) := by
    refine avgCoins_congr k fun u2 h2 => ?_
    refine congrArg (avgCoins q) (funext fun u3 => ?_)
    refine avgCoins_congr k fun u hu => ?_
    have : splice (u1 ++ (u2 ++ u3)) p u = u1 ++ (u ++ u3) := by
      unfold splice
      rw [List.take_left' h1, ← List.append_assoc u1 u2, List.drop_left' (by simp [h1, h2, hu])]
    rw [this]
  rw [e, avgCoins_const, avgCoins_comm q k]

/-! ## Slices -/

def slice (r : Bits) (a n : ℕ) : Bits := (r.drop a).take n

lemma slice_splice_same (r u : Bits) (p : ℕ) (h : p + u.length ≤ r.length) :
    slice (splice r p u) p u.length = u := by
  unfold slice splice
  rw [List.drop_left' (by simp; omega), List.take_left' rfl]

lemma slice_splice_disj (r u : Bits) (p a n : ℕ) (h : p + u.length ≤ r.length)
    (hd : a + n ≤ p ∨ p + u.length ≤ a) : slice (splice r p u) a n = slice r a n := by
  have hp : (r.take p).length = p := by simp; omega
  refine List.ext_getElem? fun i => ?_
  simp only [slice, splice, List.getElem?_take, List.getElem?_drop]
  split_ifs with hi
  · rcases hd with hd | hd
    · rw [List.getElem?_append_left (by omega), List.getElem?_take_of_lt (by omega)]
    · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
        List.getElem?_drop, hp]
      congr 1; omega
  · rfl

/-! ## Blocks -/

section
variable (E : EncScheme) (V : Verifier) (lam : ℕ)

lemma blocksBefore_succ (ℓ : ℕ) :
    blocksBefore E V lam (ℓ + 1) = blocksBefore E V lam ℓ + blockLen E V lam ℓ := by
  simp [blocksBefore, List.range_succ]

lemma blocksBefore_mono : Monotone (blocksBefore E V lam) :=
  monotone_nat_of_le_succ fun n => by rw [blocksBefore_succ]; omega

lemma block_le (t : ℕ) (ht : t < V.rounds lam) :
    blocksBefore E V lam t + blockLen E V lam t ≤ chainCoins E V lam := by
  rw [← blocksBefore_succ]
  exact blocksBefore_mono E V lam ht

lemma blockAt_splice_ne (r u : Bits) (p t ℓ : ℕ) (hr : r.length = chainCoins E V lam)
    (ht : t < V.rounds lam) (hp : blocksBefore E V lam t ≤ p)
    (hu : p + u.length ≤ blocksBefore E V lam t + blockLen E V lam t) (hne : ℓ ≠ t) :
    blockAt E V lam ℓ (splice r p u) = blockAt E V lam ℓ r := by
  refine slice_splice_disj r u p _ _ (by have := block_le E V lam t ht; omega) ?_
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · left
    have := blocksBefore_mono E V lam (Nat.succ_le_of_lt h)
    rw [blocksBefore_succ] at this
    omega
  · right
    have := blocksBefore_mono E V lam (Nat.succ_le_of_lt h)
    rw [blocksBefore_succ] at this
    omega

/-! ## The hybrids -/

end

/-! ## The reduction test -/

/-! ## Negligibility -/

lemma negligible_mul (δ f : ℕ → ℝ) (hδ : Negligible δ) (hf0 : ∀ n, 0 ≤ f n) (P : Polynomial ℕ)
    (g : ℕ → ℝ) (hg0 : ∀ n, 0 ≤ g n) (hg : ∀ n, g n ≤ f n * δ n)
    (hf : ∀ n, f n ≤ ((P.eval n : ℕ) : ℝ)) : Negligible g := by
  obtain ⟨k, K, hK⟩ : ∃ k K : ℕ, ∀ n : ℕ, P.eval n ≤ K * (n + 1) ^ k := by
    refine ⟨P.natDegree, ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i, fun n => ?_⟩
    rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => Nat.mul_le_mul_left _ ?_
    have : i ≤ P.natDegree := by
      have := Finset.mem_range.1 hi; omega
    exact (Nat.pow_le_pow_left (Nat.le_succ n) i).trans (Nat.pow_le_pow_right (Nat.succ_pos n) this)
  refine ⟨hg0, fun c => ?_⟩
  obtain ⟨N, hN⟩ := hδ.2 (c + k + 1)
  refine ⟨max N (K + 1), fun n hn => ?_⟩
  have h1 := hN n (le_trans (le_max_left _ _) hn)
  have h2 : K + 1 ≤ n := le_trans (le_max_right _ _) hn
  have x0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hfK : f n ≤ (K : ℝ) * ((n : ℝ) + 1) ^ k := by
    refine (hf n).trans ?_
    exact_mod_cast hK n
  have hKx : (K : ℝ) < (n : ℝ) + 1 := by exact_mod_cast (by omega : K < n + 1)
  calc g n ≤ f n * δ n := hg n
    _ ≤ ((K : ℝ) * ((n : ℝ) + 1) ^ k) * (1 / ((n : ℝ) + 1) ^ (c + k + 1)) :=
        mul_le_mul hfK h1.le (hδ.1 n) (by positivity)
    _ = (K : ℝ) / ((n : ℝ) + 1) * (1 / ((n : ℝ) + 1) ^ c) := by
        rw [pow_succ, pow_add]
        field_simp
    _ < 1 * (1 / ((n : ℝ) + 1) ^ c) := by
        refine mul_lt_mul_of_pos_right ?_ (by positivity)
        rw [div_lt_one x0]; exact hKx
    _ = _ := one_mul _

/-! ## The claim -/

end TightPQRepetition.Main.Dev.C541

namespace TightPQRepetition.Main

end TightPQRepetition.Main
end

section
set_option autoImplicit false

/-! The `k`-fold power of a prover against the threshold repetition: the copies are independent. -/

namespace TightPQRepetition.Main.Dev.L35

open QAlgorithms Matrix TightPQRepetition.Main TightPQRepetition.Main.Dev.Prob
  TightPQRepetition.Main.Dev.C541 TightPQRepetition.Main.Dev.Rev

/-! ## Tensor vectors over copies -/

section Tensor

variable {k n : ℕ}

/-- The `i`-th copy's part of a basis index. -/
def part (i : Fin k) (y : Qubits (k * n)) : Qubits n := fun a => y (copyWire i a)

def tens (v : Fin k → Qubits n → ℂ) : Qubits (k * n) → ℂ := fun y => ∏ i, v i (part i y)

lemma copyWire_inj2 {i j : Fin k} {a b : Fin n} (h : copyWire i a = copyWire j b) :
    i = j ∧ a = b := by
  have := finProdFinEquiv.injective h
  exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

lemma part_extend_ne {m : ℕ} (w : Fin m ↪ Fin n) (i j : Fin k) (h : j ≠ i) (u : Qubits m)
    (y : Qubits (k * n)) :
    part j (Function.extend (w.trans ⟨copyWire i, copyWire_injective i⟩) u y) = part j y := by
  funext a
  unfold part
  rw [Function.extend_apply']
  rintro ⟨b, hb⟩
  exact h (copyWire_inj2 hb).1.symm

lemma part_extend_same {m : ℕ} (w : Fin m ↪ Fin n) (i : Fin k) (u : Qubits m)
    (y : Qubits (k * n)) :
    part i (Function.extend (w.trans ⟨copyWire i, copyWire_injective i⟩) u y) =
      Function.extend w u (part i y) := by
  funext a
  unfold part
  by_cases ha : ∃ b, w b = a
  · obtain ⟨b, rfl⟩ := ha
    rw [w.injective.extend_apply]
    exact (w.trans ⟨copyWire i, copyWire_injective i⟩).injective.extend_apply u y b
  · rw [Function.extend_apply' _ _ _ ha, Function.extend_apply']
    rintro ⟨b, hb⟩
    exact ha ⟨b, (copyWire_inj2 hb).2⟩

lemma tens_update (v : Fin k → Qubits n → ℂ) (i : Fin k) (g : Qubits n → ℂ)
    (y : Qubits (k * n)) :
    tens (Function.update v i g) y =
      g (part i y) * ∏ j ∈ Finset.univ.erase i, v j (part j y) := by
  unfold tens
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

lemma gate_tens (i : Fin k) (g : GateApp smallGates n) (v : Fin k → Qubits n → ℂ) :
    embedOp (copyGate i g).gate.mat (copyGate i g).wires *ᵥ tens v =
      tens (Function.update v i (embedOp g.gate.mat g.wires *ᵥ v i)) := by
  funext y
  show (embedOp g.gate.mat (g.wires.trans ⟨copyWire i, copyWire_injective i⟩) *ᵥ tens v) y = _
  rw [tens_update, embedOp_mulVec (k := g.gate.arity) g.gate.mat
      (g.wires.trans ⟨copyWire i, copyWire_injective i⟩) (tens v) y,
    embedOp_mulVec (k := g.gate.arity) g.gate.mat g.wires (v i), Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  have h1 : y ∘ (g.wires.trans ⟨copyWire i, copyWire_injective i⟩) = part i y ∘ g.wires := rfl
  have h2 : tens v (Function.extend (g.wires.trans ⟨copyWire i, copyWire_injective i⟩) u y) =
      v i (Function.extend g.wires u (part i y)) *
        ∏ j ∈ Finset.univ.erase i, v j (part j y) := by
    unfold tens
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), part_extend_same]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [part_extend_ne _ _ _ (Finset.ne_of_mem_erase hj)]
  change g.gate.mat (y ∘ (g.wires.trans ⟨copyWire i, copyWire_injective i⟩)) u *
    tens v (Function.extend (g.wires.trans ⟨copyWire i, copyWire_injective i⟩) u y) = _
  rw [h1, h2, mul_assoc]

lemma unitary_cons {m : ℕ} (g : GateApp smallGates m) (c : QCircuit m) :
    Circuit.unitary (g :: c) = Circuit.unitary c * embedOp g.gate.mat g.wires := by
  simp [Circuit.unitary]

lemma unitary_append {m : ℕ} (c d : QCircuit m) :
    Circuit.unitary (c ++ d) = Circuit.unitary d * Circuit.unitary c := by
  simp [Circuit.unitary]

lemma copy_tens (i : Fin k) (c : QCircuit n) (v : Fin k → Qubits n → ℂ) :
    Circuit.unitary (c.map (copyGate i)) *ᵥ tens v =
      tens (Function.update v i (c.unitary *ᵥ v i)) := by
  induction c generalizing v with
  | nil => simp [Circuit.unitary]
  | cons g c ih =>
    rw [List.map_cons, unitary_cons, ← mulVec_mulVec, gate_tens, ih]
    rw [Function.update_self, Function.update_idem, unitary_cons, ← mulVec_mulVec]

lemma copies_tens (c : QCircuit n) (l : List (Fin k)) (hl : l.Nodup) (v : Fin k → Qubits n → ℂ) :
    Circuit.unitary (l.flatMap fun i => c.map (copyGate i)) *ᵥ tens v =
      tens (fun i => if i ∈ l then c.unitary *ᵥ v i else v i) := by
  induction l generalizing v with
  | nil => simp [Circuit.unitary]
  | cons a l ih =>
    rw [List.flatMap_cons, unitary_append, ← mulVec_mulVec, copy_tens,
      ih (List.nodup_cons.1 hl).2]
    congr 1
    funext i
    by_cases h : i = a
    · subst h
      have := (List.nodup_cons.1 hl).1
      simp [this]
    · simp [h]

end Tensor

/-! ## Loading and measuring -/

lemma loadX_mulVec {n : ℕ} (w : List (Fin n)) (x : Bits) (v : Qubits n → ℂ) (y : Qubits n) :
    (loadX w x *ᵥ v) y = v (fun a => xor (y a) (flipMask w x a)) := by
  have key : ∀ z : Qubits n, (y = fun a => xor (z a) (flipMask w x a)) ↔
      z = fun a => xor (y a) (flipMask w x a) := by
    intro z
    constructor
    · intro h; funext a
      have := congrFun h a
      simp [this]
    · intro h; funext a
      simp [h]
  show ∑ z : Qubits n, (if y = (fun a => xor (z a) (flipMask w x a)) then (1 : ℂ) else 0) * v z = _
  simp only [key, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- The chunk of copy `i` in a string of `k` blocks of length `L`. -/
abbrev chunk (L i : ℕ) (c : Bits) : Bits := coordCoins L i c

lemma length_padTo (n : ℕ) (x : Bits) : (padTo n x).length = n := by
  simp [padTo, zeros]

lemma zip_padTo_any {α : Type} (w : List α) (x : Bits) (p : α → Bool) :
    (w.zip (padTo w.length x)).any (fun q => p q.1 && q.2) =
      (w.zip x).any (fun q => p q.1 && q.2) := by
  induction w generalizing x with
  | nil => simp [padTo]
  | cons a w ih =>
    cases x with
    | nil =>
      have e : padTo (a :: w).length [] = false :: padTo w.length [] := by
        simp [padTo, zeros, List.replicate_succ]
      rw [e]
      simp [ih]
    | cons b x =>
      have e : padTo (a :: w).length (b :: x) = b :: padTo w.length x := by
        simp only [padTo, zeros, List.length_cons, List.cons_append, List.take_succ_cons]
        congr 1
        rw [List.take_append, List.take_append]
        congr 1
        rw [List.take_replicate, List.take_replicate]
        congr 1
        omega
      rw [e]
      simp [ih]

lemma zip_flatMap {α β ι : Type} (l : List ι) (f : ι → List α) (g : ι → List β)
    (h : ∀ i ∈ l, (f i).length = (g i).length) :
    (l.flatMap f).zip (l.flatMap g) = l.flatMap (fun i => (f i).zip (g i)) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_cons,
      List.zip_append (h a (by simp)), ih (fun i hi => h i (by simp [hi]))]

lemma flipMask_power {k n : ℕ} (w : List (Fin n)) (x : Fin k → Bits) (X : Bits)
    (hX : X = (List.finRange k).flatMap (fun i => padTo w.length (x i))) (i : Fin k) (a : Fin n) :
    flipMask ((List.finRange k).flatMap fun i => w.map (copyWire i)) X (copyWire i a) =
      flipMask w (x i) a := by
  subst hX
  unfold flipMask
  rw [zip_flatMap _ _ _ (fun i _ => by simp [length_padTo])]
  rw [List.any_flatMap]
  have key : ∀ j : Fin k, ((w.map (copyWire j)).zip (padTo w.length (x j))).any
      (fun p => decide (p.1 = copyWire i a) && p.2) =
      (decide (j = i) && (w.zip (x j)).any (fun p => decide (p.1 = a) && p.2)) := by
    intro j
    rw [List.zip_map_left, List.any_map]
    by_cases h : j = i
    · subst h
      rw [← zip_padTo_any w (x j) (fun b => decide (b = a))]
      simp only [decide_true, Bool.true_and]
      congr 1
      funext p
      have : (copyWire j p.1 = copyWire j a) = (p.1 = a) :=
        propext ⟨fun h => (copyWire_inj2 h).2, fun h => by rw [h]⟩
      simp [Prod.map, this]
    · simp only [h, decide_false, Bool.false_and]
      rw [List.any_eq_false]
      intro p _
      have : ¬ copyWire j p.1 = copyWire i a := fun e => h (copyWire_inj2 e).1
      simp [Prod.map, this]
  simp only [key]
  rw [Bool.eq_iff_iff, List.any_eq_true]
  constructor
  · rintro ⟨j, _, hj⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hj
    obtain ⟨rfl, hj⟩ := hj
    exact hj
  · intro h
    exact ⟨i, List.mem_finRange _, by simp [h]⟩

lemma load_tens {k n : ℕ} (w : List (Fin n)) (x : Fin k → Bits) (v : Fin k → Qubits n → ℂ) :
    loadX ((List.finRange k).flatMap fun i => w.map (copyWire i))
        ((List.finRange k).flatMap (fun i => padTo w.length (x i))) *ᵥ tens v =
      tens (fun i => loadX w (x i) *ᵥ v i) := by
  funext y
  rw [loadX_mulVec]
  unfold tens
  refine Finset.prod_congr rfl fun i _ => ?_
  change _ = (loadX w (x i) *ᵥ v i) (part i y)
  rw [loadX_mulVec]
  congr 1
  funext a
  unfold part
  dsimp only
  rw [flipMask_power w x _ rfl]

lemma flatMap_eq_flatMap_iff {ι β : Type} (l : List ι) (f g : ι → List β)
    (h : ∀ i ∈ l, (f i).length = (g i).length) :
    l.flatMap f = l.flatMap g ↔ ∀ i ∈ l, f i = g i := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons, List.flatMap_cons]
    have ha := h a (by simp)
    have ih' := ih (fun i hi => h i (by simp [hi]))
    constructor
    · intro e
      obtain ⟨e1, e2⟩ := List.append_inj e ha
      intro i hi
      rcases List.mem_cons.1 hi with rfl | hi
      · exact e1
      · exact ih'.1 e2 i hi
    · intro e
      rw [e a (by simp), ih'.2 (fun i hi => e i (by simp [hi]))]

lemma chunks_concat (k L : ℕ) (c : Bits) (h : c.length = k * L) :
    c = (List.range k).flatMap (fun i => chunk L i c) := by
  have key : ∀ m, (List.range m).flatMap (fun i => chunk L i c) = c.take (m * L) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.flatMap_append, ih, Nat.add_mul, one_mul, List.take_add]
      simp [chunk, coordCoins]
  rw [key, List.take_of_length_le (le_of_eq h)]

lemma finRange_flatMap_val (k : ℕ) (f : ℕ → Bits) :
    (List.finRange k).flatMap (fun i => f i.val) = (List.range k).flatMap f := by
  rw [← List.map_coe_finRange_eq_range, List.flatMap_map]

lemma length_chunk (k L : ℕ) (c : Bits) (h : c.length = k * L) (i : ℕ) (hi : i < k) :
    (chunk L i c).length = L := by
  unfold chunk coordCoins
  rw [List.length_take, List.length_drop, h]
  have : (i + 1) * L ≤ k * L := Nat.mul_le_mul_right _ hi
  rw [Nat.add_mul, one_mul] at this
  omega

lemma outcome_tens {k n : ℕ} (w : List (Fin n)) (c : Bits) (hc : c.length = k * w.length)
    (v : Fin k → Qubits n → ℂ) :
    outcomeProj ((List.finRange k).flatMap fun i => w.map (copyWire i)) c *ᵥ tens v =
      tens (fun i => outcomeProj w (chunk w.length i c) *ᵥ v i) := by
  funext y
  unfold outcomeProj tens
  rw [mulVec_diagonal]
  have iff : ((List.finRange k).flatMap fun i => w.map (copyWire i)).map y = c ↔
      ∀ i : Fin k, w.map (part i y) = chunk w.length i c := by
    have e1 : ((List.finRange k).flatMap fun i => w.map (copyWire i)).map y =
        (List.finRange k).flatMap (fun i => w.map (part i y)) := by
      rw [List.map_flatMap]
      congr 1
      funext i
      rw [List.map_map]
      rfl
    have e2 : c = (List.finRange k).flatMap (fun i => chunk w.length i.val c) := by
      rw [finRange_flatMap_val k (fun i => chunk w.length i c)]
      exact chunks_concat _ _ _ hc
    have hlen : ∀ i ∈ List.finRange k, (w.map (part i y)).length =
        (chunk w.length i.val c).length := by
      intro i _
      rw [List.length_map, length_chunk k _ _ hc _ i.2]
    rw [e1]
    conv_lhs => rw [e2]
    rw [flatMap_eq_flatMap_iff _ _ _ hlen]
    exact ⟨fun h i => h i (List.mem_finRange _), fun h i _ => h i⟩
  simp only [mulVec_diagonal]
  by_cases h : ∀ i : Fin k, w.map (part i y) = chunk w.length i c
  · rw [if_pos (iff.2 h), one_mul]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [if_pos (h i), one_mul]
  · rw [if_neg (mt iff.1 h), zero_mul]
    obtain ⟨i, hi⟩ := not_forall.1 h
    symm
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [if_neg hi, zero_mul]

/-- Splitting a basis index of `k` copies. -/
def splitEquiv (k n : ℕ) : Qubits (k * n) ≃ (Fin k → Qubits n) :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl Bool)).trans (Equiv.curry _ _ _)

lemma splitEquiv_apply (k n : ℕ) (y : Qubits (k * n)) (i : Fin k) :
    splitEquiv k n y i = part i y := rfl

lemma norm_tens {k n : ℕ} (v : Fin k → Qubits n → ℂ) :
    ‖(WithLp.toLp 2 (tens v) : EuclideanSpace ℂ (Qubits (k * n)))‖ ^ 2 =
      ∏ i, ‖(WithLp.toLp 2 (v i) : EuclideanSpace ℂ (Qubits n))‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq]
  rw [Fintype.prod_sum fun i (x : Qubits n) => ‖v i x‖ ^ 2]
  refine Fintype.sum_equiv (splitEquiv k n) _ _ fun y => ?_
  simp only [tens, norm_prod, ← Finset.prod_pow, splitEquiv_apply]

/-! ## The view of one copy -/

/-- The parts of the history that belong to copy `i`. -/
def histCopy (S : Strategy) (i : ℕ) : ℕ → List (Bits × Bits) → List (Bits × Bits)
  | _, [] => []
  | j, p :: l => (coordMsg i p.1, chunk (S.outLen j) i p.2) :: histCopy S i (j + 1) l

def viewMap (S : Strategy) (i : ℕ) (p : Bits × ℕ) : Bits :=
  if p.2 = 0 then coordCoins S.tape i p.1
  else if p.2 % 2 = 1 then coordMsg i p.1
  else coordCoins (S.outLen (p.2 / 2 - 1)) i p.1

lemma viewMap_odd (S : Strategy) (i j : ℕ) (x : Bits) :
    viewMap S i (x, 2 * j + 1) = coordMsg i x := by
  unfold viewMap
  rw [if_neg (by simp), if_pos (by simp [Nat.add_mod])]

lemma viewMap_even (S : Strategy) (i j : ℕ) (x : Bits) :
    viewMap S i (x, 2 * j + 2) = chunk (S.outLen j) i x := by
  unfold viewMap
  rw [if_neg (by simp), if_neg (by simp [Nat.add_mod])]
  have : (2 * j + 2) / 2 - 1 = j := by omega
  simp only [this]

lemma view_tail (S : Strategy) (i : ℕ) (hist : List (Bits × Bits)) (extra : List Bits) (j : ℕ) :
    ((flattenPairs hist ++ extra).zipIdx (2 * j + 1)).map (viewMap S i) =
      flattenPairs (histCopy S i j hist) ++
        (extra.zipIdx (2 * (j + hist.length) + 1)).map (viewMap S i) := by
  induction hist generalizing j with
  | nil => simp [flattenPairs, histCopy]
  | cons p l ih =>
    have e : flattenPairs (p :: l) ++ extra = p.1 :: p.2 :: (flattenPairs l ++ extra) := by
      simp [flattenPairs]
    have e2 : flattenPairs (histCopy S i j (p :: l)) = coordMsg i p.1 ::
        chunk (S.outLen j) i p.2 :: flattenPairs (histCopy S i (j + 1) l) := by
      simp [flattenPairs, histCopy]
    have e3 : 2 * j + 1 + 1 + 1 = 2 * (j + 1) + 1 := by ring
    have e4 : j + (p :: l).length = j + 1 + l.length := by simp; omega
    rw [e, e2, e4, List.zipIdx_cons, List.zipIdx_cons, List.map_cons, List.map_cons, e3,
      ih (j + 1), viewMap_odd, show 2 * j + 1 + 1 = 2 * j + 2 by ring, viewMap_even]
    rfl

lemma copyView_eq (S : Strategy) (i : ℕ) (u : Bits) (hist : List (Bits × Bits))
    (extra : List Bits) :
    S.copyView i (pack (controllerView u hist ++ extra)) =
      pack (controllerView (coordCoins S.tape i u) (histCopy S i 0 hist) ++
        (extra.zipIdx (2 * hist.length + 1)).map (viewMap S i)) := by
  unfold Strategy.copyView
  rw [unpack_pack]
  congr 1
  show ((controllerView u hist ++ extra).zipIdx).map (viewMap S i) = _
  unfold controllerView
  rw [List.cons_append, List.zipIdx_cons, List.map_cons]
  rw [show 0 + 1 = 2 * 0 + 1 by rfl, view_tail, Nat.zero_add]
  simp [viewMap]

lemma histCopy_append (S : Strategy) (i j : ℕ) (l : List (Bits × Bits)) (p : Bits × Bits) :
    histCopy S i j (l ++ [p]) =
      histCopy S i j l ++ [(coordMsg i p.1, chunk (S.outLen (j + l.length)) i p.2)] := by
  induction l generalizing j with
  | nil => simp [histCopy]
  | cons a l ih =>
    simp only [List.cons_append, histCopy, ih, List.length_cons]
    have e : j + 1 + l.length = j + (l.length + 1) := by omega
    rw [e]

/-! ## The run of the power -/

section Run

variable (S : Strategy) (V : Verifier) (k t : ℕ → ℕ) (lam K : ℕ)

lemma power_stepAt (j : ℕ) : (S.power K).stepAt j = RoundStep.power K (S.stepAt j) := by
  show (S.steps.map (RoundStep.power K)).getD j default = RoundStep.power K (S.steps.getD j default)
  have e : (default : RoundStep (K * S.n)) = RoundStep.power K (default : RoundStep S.n) := by
    show (⟨[], [], []⟩ : RoundStep (K * S.n)) = _
    unfold RoundStep.power
    congr 1
    · exact (List.flatMap_eq_nil_iff.2 fun _ _ => rfl).symm
    · exact (List.flatMap_eq_nil_iff.2 fun _ _ => rfl).symm
    · exact (List.flatMap_eq_nil_iff.2 fun _ _ => rfl).symm
  rw [e]
  exact List.getD_map (l := S.steps) (d := (default : RoundStep S.n)) (n := j)
    (RoundStep.power K)

lemma power_outLen (j : ℕ) : (S.power K).outLen j = K * S.outLen j := by
  unfold Strategy.outLen
  rw [power_stepAt]
  show ((List.finRange K).flatMap fun i => (S.stepAt j).outW.map (copyWire i)).length = _
  rw [List.length_flatMap]
  simp

/-- The joint query of the repeated verifier. -/
def pq (r : Bits) (j : ℕ) (as : List Bits) : Bits :=
  pack (List.ofFn fun i : Fin K =>
    V.query lam (coordCoins (V.coins lam) i r) j (coordAnswers i as))

/-- The core outcomes of copy `i`. -/
def csCopy (i : ℕ) (cs : List Bits) : List Bits :=
  cs.zipIdx.map fun p => chunk (S.outLen p.2) i p.1

lemma csCopy_append (i : ℕ) (cs : List Bits) (c : Bits) :
    csCopy S i (cs ++ [c]) = csCopy S i cs ++ [chunk (S.outLen cs.length) i c] := by
  simp [csCopy, List.zipIdx_append]

/-- The run of copy `i` alone. -/
noncomputable def single (r u : Bits) (cs : List Bits) (i : ℕ) : RunState S.n :=
  S.run (V.query lam (coordCoins (V.coins lam) i r)) (coordCoins S.tape i u) (csCopy S i cs)

structure Rel (r u : Bits) (cs : List Bits) (st : RunState (S.power K).n) : Prop where
  ket : WithLp.ofLp (show EuclideanSpace ℂ (Qubits (K * S.n)) from st.ket) =
    tens (fun i : Fin K => WithLp.ofLp (single S V lam r u cs i).ket)
  len : st.hist.length = cs.length
  hist : ∀ i < K, (single S V lam r u cs i).hist = histCopy S i 0 st.hist
  ans : ∀ i < K, (single S V lam r u cs i).answers = coordAnswers i st.answers

lemma run_rel (r u : Bits) (cs : List Bits)
    (hcs : ∀ p ∈ cs.zipIdx, p.1.length = K * S.outLen p.2) :
    Rel S V lam K r u cs ((S.power K).run (pq V lam K r) u cs) := by
  induction cs using List.reverseRecOn with
  | nil =>
    refine ⟨?_, rfl, fun i _ => rfl, fun i _ => rfl⟩
    show _ = tens (fun _ : Fin K => WithLp.ofLp S.init)
    rfl
  | append_singleton cs c ih =>
    have hcs' : ∀ p ∈ cs.zipIdx, p.1.length = K * S.outLen p.2 := fun p hp =>
      hcs p (by rw [List.zipIdx_append]; exact List.mem_append_left _ hp)
    have hc : c.length = K * S.outLen cs.length := by
      have := hcs (c, cs.length) (by rw [List.zipIdx_append]; simp)
      exact this
    have h := ih hcs'
    rw [run_append]
    set st := (S.power K).run (pq V lam K r) u cs with hst
    set j := cs.length with hj
    have hlen : st.hist.length = j := h.len
    have hsl : ∀ i, (single S V lam r u cs i).hist.length = j := by
      intro i
      unfold single
      rw [run_hist_length]
      simp [csCopy, hj]
    have hsingle : ∀ i, single S V lam r u (cs ++ [c]) i =
        S.runStep (V.query lam (coordCoins (V.coins lam) i r)) (coordCoins S.tape i u)
          (single S V lam r u cs i) (chunk (S.outLen j) i c) := by
      intro i
      unfold single
      rw [csCopy_append, run_append]
    -- the queries
    set q := pq V lam K r j st.answers with hq
    have hqi : ∀ i < K, coordMsg i q =
        V.query lam (coordCoins (V.coins lam) i r) j (single S V lam r u cs i).answers := by
      intro i hi
      rw [h.ans i hi, hq]
      unfold pq coordMsg
      rw [unpack_pack, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_ofFn]
    set v := pack (controllerView u st.hist ++ [q]) with hv
    have hvi : ∀ i < K, S.copyView i v = pack (controllerView (coordCoins S.tape i u)
        (single S V lam r u cs i).hist ++
          [V.query lam (coordCoins (V.coins lam) i r) j (single S V lam r u cs i).answers]) := by
      intro i hi
      rw [hv, copyView_eq, h.hist i hi]
      congr 2
      rw [List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil, viewMap_odd, hqi i hi]
    set hist' := st.hist ++ [(q, c)] with hh
    have hhist : ∀ i < K, (single S V lam r u (cs ++ [c]) i).hist = histCopy S i 0 hist' := by
      intro i hi
      rw [hsingle, hh, histCopy_append, Nat.zero_add, hlen, ← h.hist i hi]
      simp only [Strategy.runStep, hsl]
      rw [hqi i hi]
    have hans : ∀ i < K, (single S V lam r u (cs ++ [c]) i).answers =
        coordAnswers i (st.answers ++ [(S.power K).toVerifier j
          (pack (controllerView u hist'))]) := by
      intro i hi
      have e1 : coordMsg i ((S.power K).toVerifier j (pack (controllerView u hist'))) =
          S.toVerifier j (S.copyView i (pack (controllerView u hist'))) := by
        show (unpack (pack ((List.range K).map fun i =>
          S.toVerifier j (S.copyView i (pack (controllerView u hist')))))).getD i [] = _
        rw [unpack_pack, List.getD_eq_getElem _ _ (by simpa using hi)]
        simp
      have e2 : S.copyView i (pack (controllerView u hist')) =
          pack (controllerView (coordCoins S.tape i u)
            (single S V lam r u (cs ++ [c]) i).hist) := by
        have := copyView_eq S i u hist' []
        rw [List.append_nil] at this
        rw [this, hhist i hi]
        simp
      unfold coordAnswers
      rw [List.map_append, List.map_cons, List.map_nil, e1, e2]
      change _ = coordAnswers i st.answers ++ _
      rw [← h.ans i hi, hsingle]
      simp only [Strategy.runStep, hsl]
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- the state
      simp only [Strategy.runStep, hlen, ← hq, ← hv]
      have hs : (S.power K).stepAt j = RoundStep.power K (S.stepAt j) := power_stepAt S K j
      rw [hs]
      set s := S.stepAt j with hsdef
      have hx : (S.power K).toCore j v = (List.finRange K).flatMap (fun i =>
          padTo s.inW.length (S.toCore j (S.copyView i.val v))) := by
        show (List.range K).flatMap (fun i =>
          padTo (S.stepAt j).inW.length (S.toCore j (S.copyView i v))) = _
        exact (finRange_flatMap_val K (fun i =>
          padTo s.inW.length (S.toCore j (S.copyView i v)))).symm
      have hc' : c.length = K * s.outW.length := hc
      show (outcomeProj (RoundStep.power K s).outW c *
          (RoundStep.power K s).op ((S.power K).toCore j v)) *ᵥ _ = _
      rw [h.ket, hx]
      unfold RoundStep.op
      rw [← mulVec_mulVec, ← mulVec_mulVec]
      show outcomeProj ((List.finRange K).flatMap fun i => s.outW.map (copyWire i)) c *ᵥ
        (Circuit.unitary ((List.finRange K).flatMap fun i => s.circ.map (copyGate i)) *ᵥ
          (loadX ((List.finRange K).flatMap fun i => s.inW.map (copyWire i)) _ *ᵥ _)) = _
      rw [load_tens s.inW (fun i : Fin K => S.toCore j (S.copyView i.val v)),
        copies_tens s.circ _ (List.nodup_finRange K), outcome_tens s.outW c hc']
      congr 1
      funext i
      rw [if_pos (List.mem_finRange i), hsingle]
      simp only [Strategy.runStep, hsl]
      show _ = (outcomeProj s.outW (chunk s.outW.length i c) *
        s.op (S.toCore j (pack (controllerView (coordCoins S.tape i u)
          (single S V lam r u cs i).hist ++ [_])))) *ᵥ _
      rw [← hvi i.val i.2]
      unfold RoundStep.op
      rw [← mulVec_mulVec, ← mulVec_mulVec]
    · simp only [Strategy.runStep, List.length_append, hlen, List.length_singleton, hj]
    · intro i hi
      rw [hhist i hi]
      simp only [Strategy.runStep, hlen, ← hq, ← hh]
    · intro i hi
      rw [hans i hi]
      simp only [Strategy.runStep, hlen, ← hq, ← hh]

end Run

/-! ## Independence -/

/-- The probability of the pattern `b` under independent bits of bias `p`. -/
noncomputable def bern {K : ℕ} (p : ℝ) (b : Fin K → Bool) : ℝ :=
  ∏ i, if b i then p else 1 - p

noncomputable def bsum {K : ℕ} (p : ℝ) (A : (Fin K → Bool) → ℝ) : ℝ := ∑ b, A b * bern p b

lemma bsum_succ {K : ℕ} (p : ℝ) (A : (Fin (K + 1) → Bool) → ℝ) :
    bsum p A = p * bsum p (fun b => A (Fin.cons true b)) +
      (1 - p) * bsum p (fun b => A (Fin.cons false b)) := by
  unfold bsum
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (K + 1) => Bool)), Fintype.sum_prod_type,
    Fintype.sum_bool]
  have key : ∀ (x : Bool) (b : Fin K → Bool),
      bern p (Fin.cons x b : Fin (K + 1) → Bool) = (if x then p else 1 - p) * bern p b := by
    intro x b
    unfold bern
    rw [Fin.prod_univ_succ]
    simp
  rw [Finset.mul_sum, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun b _ => ?_
  · change A (Fin.cons true b) * bern p (Fin.cons true b : Fin (K + 1) → Bool) = _
    rw [key, if_pos rfl]; ring
  · change A (Fin.cons false b) * bern p (Fin.cons false b : Fin (K + 1) → Bool) = _
    rw [key, if_neg Bool.false_ne_true]; ring

lemma bsum_bounds {K : ℕ} (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) (A : (Fin K → Bool) → ℝ)
    (hA : ∀ b, 0 ≤ A b ∧ A b ≤ 1) : 0 ≤ bsum p A ∧ bsum p A ≤ 1 := by
  induction K with
  | zero =>
    unfold bsum bern
    simpa using hA _
  | succ K ih =>
    rw [bsum_succ]
    have a := ih (fun b => A (Fin.cons true b)) (fun b => hA _)
    have b := ih (fun b => A (Fin.cons false b)) (fun b => hA _)
    have h2 : 0 ≤ 1 - p := by linarith
    constructor
    · exact add_nonneg (mul_nonneg h0 a.1) (mul_nonneg h2 b.1)
    · have := mul_le_mul_of_nonneg_left a.2 h0
      have := mul_le_mul_of_nonneg_left b.2 h2
      linarith

lemma bsum_lip {K : ℕ} (p q : ℝ) (p0 : 0 ≤ p) (p1 : p ≤ 1) (q0 : 0 ≤ q) (q1 : q ≤ 1)
    (A : (Fin K → Bool) → ℝ) (hA : ∀ b, 0 ≤ A b ∧ A b ≤ 1) :
    |bsum p A - bsum q A| ≤ K * |p - q| := by
  induction K with
  | zero => unfold bsum bern; simp
  | succ K ih =>
    rw [bsum_succ p, bsum_succ q]
    have a := ih (fun b => A (Fin.cons true b)) (fun b => hA _)
    have b := ih (fun b => A (Fin.cons false b)) (fun b => hA _)
    have c := bsum_bounds q q0 q1 (fun b => A (Fin.cons true b)) (fun b => hA _)
    have d := bsum_bounds q q0 q1 (fun b => A (Fin.cons false b)) (fun b => hA _)
    set x := bsum p (fun b : Fin K → Bool => A (Fin.cons true b))
    set y := bsum p (fun b : Fin K → Bool => A (Fin.cons false b))
    set x' := bsum q (fun b : Fin K → Bool => A (Fin.cons true b))
    set y' := bsum q (fun b : Fin K → Bool => A (Fin.cons false b))
    have e : p * x + (1 - p) * y - (q * x' + (1 - q) * y') =
        (p * (x - x') + (1 - p) * (y - y')) + (p - q) * (x' - y') := by ring
    have h2 : 0 ≤ 1 - p := by linarith
    have t1 : |p * (x - x') + (1 - p) * (y - y')| ≤ K * |p - q| := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg p0, abs_of_nonneg h2]
      have := mul_le_mul_of_nonneg_left a p0
      have := mul_le_mul_of_nonneg_left b h2
      nlinarith
    have t2 : |(p - q) * (x' - y')| ≤ |p - q| := by
      rw [abs_mul]
      refine mul_le_of_le_one_right (abs_nonneg _) (abs_le.2 ⟨?_, ?_⟩)
      · linarith [c.1, d.2]
      · linarith [c.2, d.1]
    rw [e]
    refine (abs_add_le _ _).trans ?_
    push_cast
    nlinarith

/-! ## Averages of products -/

lemma avgCoins_sum {ι : Type} (c : ℕ) (s : Finset ι) (f : ι → Bits → ℝ) :
    avgCoins c (fun r => ∑ i ∈ s, f i r) = ∑ i ∈ s, avgCoins c (f i) := by
  unfold avgCoins
  rw [Finset.sum_comm, Finset.mul_sum]

lemma avgCoins_mul_left (c : ℕ) (a : ℝ) (f : Bits → ℝ) :
    avgCoins c (fun r => a * f r) = a * avgCoins c f := by
  unfold avgCoins
  rw [← Finset.mul_sum]
  ring

lemma avgCoins_prod (c K : ℕ) (g : Fin K → Bits → ℝ) :
    avgCoins (K * c) (fun r => ∏ i, g i (coordCoins c i r)) = ∏ i, avgCoins c (g i) := by
  induction K with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    exact C541.avgCoins_const _ _
  | succ K ih =>
    have e : (K + 1) * c = c + K * c := by ring
    rw [e, avgCoins_append, Fin.prod_univ_succ]
    have key : ∀ x : Bits, x.length = c → avgCoins (K * c) (fun v =>
        ∏ i : Fin (K + 1), g i (coordCoins c i (x ++ v))) =
        g 0 x * ∏ i : Fin K, avgCoins c (g i.succ) := by
      intro x hx
      have : ∀ v : Bits, ∏ i : Fin (K + 1), g i (coordCoins c i (x ++ v)) =
          g 0 x * ∏ i : Fin K, g i.succ (coordCoins c i v) := by
        intro v
        rw [Fin.prod_univ_succ]
        congr 1
        · congr 1
          simp [coordCoins, ← hx]
        · refine Finset.prod_congr rfl fun i _ => ?_
          congr 1
          unfold coordCoins
          congr 1
          rw [Fin.val_succ, Nat.add_mul, one_mul, ← hx, List.drop_append,
            List.drop_eq_nil_of_le (by omega), List.nil_append, Nat.add_sub_cancel]
      simp only [this]
      rw [avgCoins_mul_left, ih (fun i => g i.succ)]
    rw [avgCoins_congr c key]
    have : (fun x : Bits => g 0 x * ∏ i : Fin K, avgCoins c (g i.succ)) =
        fun x => (∏ i : Fin K, avgCoins c (g i.succ)) * g 0 x := funext fun x => mul_comm _ _
    rw [this, avgCoins_mul_left, mul_comm]

/-! ## The success probability of the power -/

section Accept

variable (S : Strategy) (V : Verifier) (k t : ℕ → ℕ) (lam : ℕ)

end Accept

lemma accept_eq_sum (S : Strategy) (V : Verifier) (lam : ℕ) :
    S.acceptProb V lam = avgCoins (V.coins lam) fun r => avgCoins S.tape fun u =>
      ∑ f : S.Outcomes (V.rounds lam),
        if V.verdict lam r (transcriptOf (S.run (V.query lam r) u (S.outcomeList f))) = true then
          ‖(S.run (V.query lam r) u (S.outcomeList f)).ket‖ ^ 2 else 0 := by
  unfold Strategy.acceptProb Strategy.eventProb Strategy.runAgainst
  refine congrArg (avgCoins _) (funext fun r => congrArg (avgCoins _) (funext fun u => ?_))
  refine Finset.sum_congr rfl fun f _ => ?_
  split_ifs <;> rfl

/-- The probability that the verdict is `b`. -/
lemma bit_prob (S : Strategy) (hS : S.Valid) (V : Verifier) (lam : ℕ) (b : Bool) :
    (avgCoins (V.coins lam) fun r => avgCoins S.tape fun u =>
      ∑ f : S.Outcomes (V.rounds lam),
        if V.verdict lam r (transcriptOf (S.run (V.query lam r) u (S.outcomeList f))) = b then
          ‖(S.run (V.query lam r) u (S.outcomeList f)).ket‖ ^ 2 else 0) =
      if b then S.acceptProb V lam else 1 - S.acceptProb V lam := by
  cases b
  · rw [if_neg (by simp), eq_sub_iff_add_eq, accept_eq_sum]
    unfold avgCoins
    rw [← mul_add, ← Finset.sum_add_distrib]
    have key : ∀ r : Bits,
        (((2 : ℝ) ^ S.tape)⁻¹ * ∑ u : Qubits S.tape, ∑ f : S.Outcomes (V.rounds lam),
          if V.verdict lam r (transcriptOf (S.run (V.query lam r) (toBits u)
              (S.outcomeList f))) = false then
            ‖(S.run (V.query lam r) (toBits u) (S.outcomeList f)).ket‖ ^ 2 else 0) +
        (((2 : ℝ) ^ S.tape)⁻¹ * ∑ u : Qubits S.tape, ∑ f : S.Outcomes (V.rounds lam),
          if V.verdict lam r (transcriptOf (S.run (V.query lam r) (toBits u)
              (S.outcomeList f))) = true then
            ‖(S.run (V.query lam r) (toBits u) (S.outcomeList f)).ket‖ ^ 2 else 0) = 1 := by
      intro r
      rw [← mul_add, ← Finset.sum_add_distrib]
      have : ∀ u : Bits, (∑ f : S.Outcomes (V.rounds lam),
          if V.verdict lam r (transcriptOf (S.run (V.query lam r) u (S.outcomeList f))) = false
          then ‖(S.run (V.query lam r) u (S.outcomeList f)).ket‖ ^ 2 else 0) +
          (∑ f : S.Outcomes (V.rounds lam),
          if V.verdict lam r (transcriptOf (S.run (V.query lam r) u (S.outcomeList f))) = true
          then ‖(S.run (V.query lam r) u (S.outcomeList f)).ket‖ ^ 2 else 0) = 1 := by
        intro u
        rw [← Finset.sum_add_distrib, ← sum_run S hS (V.query lam r) u (V.rounds lam)]
        refine Finset.sum_congr rfl fun f _ => ?_
        cases V.verdict lam r (transcriptOf (S.run (V.query lam r) u (S.outcomeList f))) <;> simp
      simp only [this, Finset.sum_const, Finset.card_univ]
      simp
    simp only [key, Finset.sum_const, Finset.card_univ]
    simp
  · rw [if_pos rfl, accept_eq_sum]

lemma countP_coord (V : Verifier) (lam K : ℕ) (r : Bits) (τ : List (Bits × Bits)) :
    (List.range K).countP (fun i => V.coordVerdict lam i r τ) =
      (Finset.univ.filter fun i : Fin K => V.coordVerdict lam i r τ = true).card := by
  have : (List.range K).countP (fun i => V.coordVerdict lam i r τ) =
      (List.finRange K).countP (fun i => V.coordVerdict lam i.val r τ) := by
    rw [← List.map_coe_finRange_eq_range, List.countP_map]
    rfl
  rw [this, List.countP_eq_length_filter]
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange K).filter _)]
  congr 1
  ext i
  simp

lemma transcript_copy (S : Strategy) (i : ℕ) (j : ℕ) (hist : List (Bits × Bits))
    (ans : List Bits) :
    ((histCopy S i j hist).map Prod.fst).zip (coordAnswers i ans) =
      coordTranscript i ((hist.map Prod.fst).zip ans) := by
  induction hist generalizing j ans with
  | nil => simp [histCopy, coordTranscript]
  | cons p l ih =>
    cases ans with
    | nil => simp [coordAnswers, coordTranscript]
    | cons a ans =>
      simp only [histCopy, List.map_cons, coordAnswers, List.zip_cons_cons, coordTranscript]
      congr 1
      exact ih (j + 1) ans

/-- The acceptance pattern probability of the threshold. -/
noncomputable def thr (K T : ℕ) (b : Fin K → Bool) : ℝ :=
  if T ≤ (Finset.univ.filter fun i => b i = true).card then 1 else 0

lemma thr_bounds (K T : ℕ) (b : Fin K → Bool) : 0 ≤ thr K T b ∧ thr K T b ≤ 1 := by
  unfold thr; split_ifs <;> norm_num

lemma power_accept (S : Strategy) (hS : S.Valid) (V : Verifier) (k t : ℕ → ℕ) (lam : ℕ) :
    (S.power (k lam)).acceptProb (V.parallel k t) lam =
      bsum (S.acceptProb V lam) (thr (k lam) (t lam)) := by
  set K := k lam with hK
  set m := V.rounds lam with hm
  -- outcomes of the power are tuples of outcomes of the copies
  have hL : ∀ j : Fin m, (S.power K).outLen j = K * S.outLen j := fun j => power_outLen S K j
  let e : (S.power K).Outcomes m ≃ (Fin K → S.Outcomes m) :=
    (Equiv.piCongrRight fun j : Fin m =>
      ((Equiv.arrowCongr (finCongr (hL j)) (Equiv.refl Bool)).trans
        (splitEquiv K (S.outLen j)))).trans (Equiv.piComm _)
  have hchunk : ∀ (f : (S.power K).Outcomes m) (j : Fin m) (i : Fin K),
      chunk (S.outLen j) i (toBits (f j)) = toBits (e f i j) := by
    intro f j i
    have hlen : (toBits (f j)).length = K * S.outLen j := by rw [toBits_length, hL]
    refine List.ext_getElem ?_ fun a h1 h2 => ?_
    · rw [length_chunk K _ _ hlen i.val i.2, toBits_length]
    · have ha : a < S.outLen j := by simpa [toBits] using h2
      have hb : a + S.outLen j * i.val < (S.power K).outLen j := by
        have h3 : S.outLen j * (i.val + 1) ≤ S.outLen j * K := Nat.mul_le_mul_left _ i.2
        rw [hL, Nat.mul_comm K]
        rw [Nat.mul_add, mul_one] at h3
        omega
      have r1 : (toBits (e f i j))[a] = f j ⟨a + S.outLen j * i.val, hb⟩ := by
        exact (List.getElem_ofFn _).trans rfl
      rw [r1]
      simp only [chunk, coordCoins, List.getElem_take, List.getElem_drop, toBits,
        List.getElem_ofFn]
      congr 1
      exact Fin.ext (by simp [Nat.mul_comm, Nat.add_comm])
  have hcs : ∀ (f : (S.power K).Outcomes m) (i : Fin K),
      csCopy S i ((S.power K).outcomeList f) = S.outcomeList (e f i) := by
    intro f i
    refine List.ext_getElem (by simp [csCopy, Strategy.outcomeList]) fun j h1 h2 => ?_
    have hj : j < m := by simpa [Strategy.outcomeList] using h2
    simp only [csCopy, Strategy.outcomeList, List.getElem_map, List.getElem_zipIdx,
      List.getElem_ofFn, Nat.zero_add]
    exact hchunk f ⟨j, hj⟩ i
  have hrel : ∀ (r u : Bits) (f : (S.power K).Outcomes m),
      Rel S V lam K r u ((S.power K).outcomeList f)
        ((S.power K).run (pq V lam K r) u ((S.power K).outcomeList f)) := by
    intro r u f
    refine run_rel S V lam K r u _ fun p hp => ?_
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.1 hp
    rw [List.getElem_zipIdx] at he
    subst he
    simp only [Strategy.outcomeList, List.getElem_ofFn, toBits_length, Nat.zero_add]
    exact power_outLen S K i
  rw [accept_eq_sum]
  have hcoins : (V.parallel k t).coins lam = K * V.coins lam := rfl
  have htape : (S.power K).tape = K * S.tape := rfl
  have hrounds : (V.parallel k t).rounds lam = m := rfl
  have hquery : ∀ r, (V.parallel k t).query lam r = pq V lam K r := fun r => rfl
  rw [hcoins, htape, hrounds]
  simp only [hquery]
  -- one outcome of the power
  let W : Fin K → Bool → Bits → Bits → ℝ := fun _ b r u =>
    ∑ f : S.Outcomes m,
      if V.verdict lam r (transcriptOf (S.run (V.query lam r) u (S.outcomeList f))) = b then
        ‖(S.run (V.query lam r) u (S.outcomeList f)).ket‖ ^ 2 else 0
  have step : ∀ r u : Bits,
      (∑ f : (S.power K).Outcomes m,
        if (V.parallel k t).verdict lam r (transcriptOf
            ((S.power K).run (pq V lam K r) u ((S.power K).outcomeList f))) = true then
          ‖((S.power K).run (pq V lam K r) u ((S.power K).outcomeList f)).ket‖ ^ 2 else 0) =
      ∑ b : Fin K → Bool, thr K (t lam) b *
        ∏ i : Fin K, W i (b i) (coordCoins (V.coins lam) i r) (coordCoins S.tape i u) := by
    intro r u
    let R : Fin K → S.Outcomes m → RunState S.n := fun i g =>
      S.run (V.query lam (coordCoins (V.coins lam) i r)) (coordCoins S.tape i u)
        (S.outcomeList g)
    let bit : Fin K → S.Outcomes m → Bool := fun i g =>
      V.verdict lam (coordCoins (V.coins lam) i r) (transcriptOf (R i g))
    have one : ∀ f : (S.power K).Outcomes m,
        (if (V.parallel k t).verdict lam r (transcriptOf
            ((S.power K).run (pq V lam K r) u ((S.power K).outcomeList f))) = true then
          ‖((S.power K).run (pq V lam K r) u ((S.power K).outcomeList f)).ket‖ ^ 2 else 0) =
        thr K (t lam) (fun i => bit i (e f i)) * ∏ i, ‖(R i (e f i)).ket‖ ^ 2 := by
      intro f
      have h := hrel r u f
      set st := (S.power K).run (pq V lam K r) u ((S.power K).outcomeList f) with hst
      have hsing : ∀ i : Fin K, single S V lam r u ((S.power K).outcomeList f) i = R i (e f i) := by
        intro i
        unfold single
        rw [hcs]
      have hnorm : ‖st.ket‖ ^ 2 = ∏ i, ‖(R i (e f i)).ket‖ ^ 2 := by
        have e1 : (st.ket : EuclideanSpace ℂ (Qubits (K * S.n))) =
            WithLp.toLp 2 (tens fun i : Fin K => WithLp.ofLp (R i (e f i)).ket) := by
          have := congrArg (WithLp.toLp 2) h.ket
          simp only [hsing] at this
          exact this
        refine (congrArg (fun x : EuclideanSpace ℂ (Qubits (K * S.n)) => ‖x‖ ^ 2) e1).trans ?_
        rw [norm_tens]
      have hv : ∀ i < K, V.coordVerdict lam i r (transcriptOf st) =
          V.verdict lam (coordCoins (V.coins lam) i r)
            (transcriptOf (single S V lam r u ((S.power K).outcomeList f) i)) := by
        intro i hi
        unfold Verifier.coordVerdict transcriptOf
        rw [h.hist i hi, h.ans i hi, transcript_copy]
      have hver : ((V.parallel k t).verdict lam r (transcriptOf st) = true) ↔
          t lam ≤ (Finset.univ.filter fun i : Fin K => bit i (e f i) = true).card := by
        show decide (t lam ≤ V.acceptCount lam (List.range K) r (transcriptOf st)) = true ↔ _
        rw [decide_eq_true_eq]
        unfold Verifier.acceptCount
        rw [countP_coord]
        have : (fun i : Fin K => V.coordVerdict lam i r (transcriptOf st) = true) =
            fun i : Fin K => bit i (e f i) = true := by
          funext i
          rw [hv i.val i.2, hsing]
        simp only [this]
      unfold thr
      by_cases hc : t lam ≤ (Finset.univ.filter fun i : Fin K => bit i (e f i) = true).card
      · rw [if_pos (hver.2 hc), if_pos hc, one_mul, hnorm]
      · rw [if_neg (mt hver.1 hc), if_neg hc, zero_mul]
    rw [Finset.sum_congr rfl fun f _ => one f]
    rw [Equiv.sum_comp e (fun F : Fin K → S.Outcomes m =>
      thr K (t lam) (fun i => bit i (F i)) * ∏ i, ‖(R i (F i)).ket‖ ^ 2)]
    have expand : ∀ F : Fin K → S.Outcomes m,
        thr K (t lam) (fun i => bit i (F i)) * ∏ i, ‖(R i (F i)).ket‖ ^ 2 =
        ∑ b : Fin K → Bool, thr K (t lam) b *
          ∏ i, if bit i (F i) = b i then ‖(R i (F i)).ket‖ ^ 2 else 0 := by
      intro F
      rw [Finset.sum_eq_single (fun i => bit i (F i))]
      · simp
      · intro b _ hb
        obtain ⟨i, hi⟩ := Function.ne_iff.1 hb
        rw [Finset.prod_eq_zero (Finset.mem_univ i), mul_zero]
        rw [if_neg (Ne.symm hi)]
      · simp
    rw [Finset.sum_congr rfl fun F _ => expand F, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    exact (Fintype.prod_sum fun i (g : S.Outcomes m) =>
      if bit i g = b i then ‖(R i g).ket‖ ^ 2 else 0).symm
  simp only [step]
  unfold bsum
  have inner : ∀ r : Bits, avgCoins (K * S.tape) (fun u => ∑ b : Fin K → Bool, thr K (t lam) b *
      ∏ i : Fin K, W i (b i) (coordCoins (V.coins lam) i r) (coordCoins S.tape i u)) =
      ∑ b : Fin K → Bool, thr K (t lam) b *
        ∏ i : Fin K, avgCoins S.tape (W i (b i) (coordCoins (V.coins lam) i r)) := by
    intro r
    rw [avgCoins_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [avgCoins_mul_left, avgCoins_prod S.tape K
      (fun i => W i (b i) (coordCoins (V.coins lam) i r))]
  simp only [inner]
  rw [avgCoins_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [avgCoins_mul_left, avgCoins_prod (V.coins lam) K
    (fun i x => avgCoins S.tape (W i (b i) x))]
  congr 1
  unfold bern
  exact Finset.prod_congr rfl fun i _ => bit_prob S hS V lam (b i)

lemma acceptProb_nonneg (S : Strategy) (V : Verifier) (lam : ℕ) : 0 ≤ S.acceptProb V lam := by
  rw [accept_eq_sum]
  unfold avgCoins
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun r _ => ?_)
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun u _ => ?_)
  refine Finset.sum_nonneg fun f _ => ?_
  split_ifs
  · positivity
  · rfl

/-- Equal single-copy success up to negligible gives equal threshold success of the powers. -/
theorem power_same (A A' : ℕ → Strategy) (V V' : Verifier) (hA : ∀ lam, (A lam).Valid)
    (hA' : ∀ lam, (A' lam).Valid) (h : SameUpToNegl A V A' V') (k t : ℕ → ℕ) (hk : PolyBound k) :
    SameUpToNegl (fun lam => (A lam).power (k lam)) (V.parallel k t)
      (fun lam => (A' lam).power (k lam)) (V'.parallel k t) := by
  obtain ⟨μ, hμ, h⟩ := h
  obtain ⟨P, hP⟩ := hk
  refine ⟨fun lam => k lam * μ lam, ?_, fun lam => ?_⟩
  · exact negligible_mul μ (fun n => (k n : ℝ)) hμ (fun n => by positivity) P _
      (fun n => mul_nonneg (by positivity) (hμ.1 n)) (fun n => le_rfl)
      (fun n => by exact_mod_cast hP n)
  · rw [power_accept _ (hA lam), power_accept _ (hA' lam)]
    refine (bsum_lip _ _ (acceptProb_nonneg _ _ _) (acceptProb_le_one _ (hA lam) _ _)
      (acceptProb_nonneg _ _ _) (acceptProb_le_one _ (hA' lam) _ _) _ (thr_bounds _ _)).trans ?_
    exact mul_le_mul_of_nonneg_left (h lam) (by positivity)

end TightPQRepetition.Main.Dev.L35
end

section
set_option autoImplicit false

/-! Lemma 3.5, part (1): a prover against `V̂` gives a prover against `V`. -/

namespace TightPQRepetition.Main.Dev.L35

open QAlgorithms Matrix TightPQRepetition.Main TightPQRepetition.Main.Dev.Circ
  TightPQRepetition.Main.Dev.Prob TightPQRepetition.Main.Dev.C541 TightPQRepetition.Main.Dev.L37

/-- The index of the controller circuits. -/
structure Ix where
  lam : ℕ
  j : ℕ
  n : ℕ

def Ix.z (i : Ix) : ℕ := i.lam + i.j + i.n

lemma pb_lam : PB Ix.z Ix.lam :=
  PB.le (PB.self Ix.z) fun i => by unfold Ix.z; omega

lemma pb_j : PB Ix.z Ix.j :=
  PB.le (PB.self Ix.z) fun i => by unfold Ix.z; omega

lemma pb_n : PB Ix.z Ix.n :=
  PB.le (PB.self Ix.z) fun i => by unfold Ix.z; omega

abbrev IxD : Ix → Dom := fun i => Dom.str i.n

lemma pb_dom : PB Ix.z (fun i => (IxD i).n) := pb_n

lemma ps_input : PS IxD Ix.z (fun _ a => a.1) :=
  PS.input (z := Ix.z) (n := fun i => i.n) pb_n

lemma polyBound_pow_succ (c d : ℕ) : PolyBound (fun w => c * (w + 1) ^ d) :=
  polyBound_mul (polyBound_const c) (polyBound_pow (polyBound_add polyBound_id (polyBound_const 1)) d)

lemma efficient₂_of_PS (f : ℕ → ℕ → Bits → Bits)
    (h : PS IxD Ix.z (fun i a => f i.lam i.j a.1)) : Efficient₂ f := by
  obtain ⟨S, ⟨c, d, hS⟩, k⟩ := computed_of_PS (z := Ix.z) (n := fun i => i.n)
    (f := fun i x => f i.lam i.j x) h
  refine ⟨fun w => c * (w + 1) ^ d, polyBound_pow_succ c d, fun lam j n => ?_⟩
  exact computedBySize_mono (k ⟨lam, j, n⟩) (hS ⟨lam, j, n⟩)

/-! ## The simulating prover -/

section Sim

variable (E : EncScheme) (V : Verifier) (hE : E.IsEfficient) (hV : V.IsEfficient)

/-- The secret key of round `l` from the blocks. -/
noncomputable def skB (lam : ℕ) (blocks : Bits) (l : ℕ) : Bits :=
  (E.gen lam (genPart E lam (blockAt E V lam l blocks))).2

/-- The message of round `l` of `V̂` for the plaintext query `q`. -/
noncomputable def msgOf (lam : ℕ) (blocks : Bits) (l : ℕ) (q : Bits) : Bits :=
  hatMessage E V lam l (blockAt E V lam l blocks) q (skB E V lam blocks (l - 1))

noncomputable def hatItem (lam T : ℕ) (u : Bits) (p : Bits × ℕ) : Bits :=
  if p.2 = 0 then u.take T
  else if p.2 % 2 = 1 then msgOf E V lam (u.drop T) (p.2 / 2) p.1
  else p.1

noncomputable def hatView (lam T : ℕ) (v : Bits) : Bits :=
  pack ((unpack v).zipIdx.map (hatItem E V lam T ((unpack v).headD [])))

noncomputable def adv (Ahat : ℕ → Strategy) (lam : ℕ) : Strategy where
  n := (Ahat lam).n
  init := (Ahat lam).init
  steps := (Ahat lam).steps
  tape := (Ahat lam).tape + chainCoins E V lam
  toCore j v := (Ahat lam).toCore j (hatView E V lam (Ahat lam).tape v)
  toVerifier j v :=
    E.dec lam (skB E V lam (((unpack v).headD []).drop (Ahat lam).tape) j)
      ((Ahat lam).toVerifier j (hatView E V lam (Ahat lam).tape v))

/-! ### The view -/

noncomputable def hatHist (lam : ℕ) (blocks : Bits) : ℕ → List (Bits × Bits) → List (Bits × Bits)
  | _, [] => []
  | j, p :: l => (msgOf E V lam blocks j p.1, p.2) :: hatHist lam blocks (j + 1) l

lemma length_hatHist (lam : ℕ) (blocks : Bits) (j : ℕ) (l : List (Bits × Bits)) :
    (hatHist E V lam blocks j l).length = l.length := by
  induction l generalizing j with
  | nil => rfl
  | cons p l ih => simp [hatHist, ih]

lemma hatHist_append (lam : ℕ) (blocks : Bits) (j : ℕ) (l : List (Bits × Bits)) (p : Bits × Bits) :
    hatHist E V lam blocks j (l ++ [p]) =
      hatHist E V lam blocks j l ++ [(msgOf E V lam blocks (j + l.length) p.1, p.2)] := by
  induction l generalizing j with
  | nil => simp [hatHist]
  | cons a l ih =>
    simp only [List.cons_append, hatHist, ih, List.length_cons]
    have e : j + 1 + l.length = j + (l.length + 1) := by omega
    rw [e]

lemma hatItem_odd (lam T j : ℕ) (u x : Bits) :
    hatItem E V lam T u (x, 2 * j + 1) = msgOf E V lam (u.drop T) j x := by
  unfold hatItem
  rw [if_neg (by simp), if_pos (by simp [Nat.add_mod])]
  have : (2 * j + 1) / 2 = j := by omega
  simp only [this]

lemma hatItem_even (lam T j : ℕ) (u x : Bits) :
    hatItem E V lam T u (x, 2 * j + 2) = x := by
  unfold hatItem
  rw [if_neg (by simp), if_neg (by simp [Nat.add_mod])]

lemma hatView_tail (lam T : ℕ) (u : Bits) (hist : List (Bits × Bits)) (extra : List Bits) (j : ℕ) :
    ((flattenPairs hist ++ extra).zipIdx (2 * j + 1)).map (hatItem E V lam T u) =
      flattenPairs (hatHist E V lam (u.drop T) j hist) ++
        (extra.zipIdx (2 * (j + hist.length) + 1)).map (hatItem E V lam T u) := by
  induction hist generalizing j with
  | nil => simp [flattenPairs, hatHist]
  | cons p l ih =>
    have e : flattenPairs (p :: l) ++ extra = p.1 :: p.2 :: (flattenPairs l ++ extra) := by
      simp [flattenPairs]
    have e2 : flattenPairs (hatHist E V lam (u.drop T) j (p :: l)) =
        msgOf E V lam (u.drop T) j p.1 :: p.2 ::
          flattenPairs (hatHist E V lam (u.drop T) (j + 1) l) := by
      simp [flattenPairs, hatHist]
    have e3 : 2 * j + 1 + 1 + 1 = 2 * (j + 1) + 1 := by ring
    have e4 : j + (p :: l).length = j + 1 + l.length := by simp; omega
    rw [e, e2, e4, List.zipIdx_cons, List.zipIdx_cons, List.map_cons, List.map_cons, e3,
      ih (j + 1), hatItem_odd, show 2 * j + 1 + 1 = 2 * j + 2 by ring, hatItem_even]
    rfl

lemma hatView_eq (lam T : ℕ) (u : Bits) (hist : List (Bits × Bits)) (extra : List Bits) :
    hatView E V lam T (pack (controllerView u hist ++ extra)) =
      pack (controllerView (u.take T) (hatHist E V lam (u.drop T) 0 hist) ++
        (extra.zipIdx (2 * hist.length + 1)).map (hatItem E V lam T u)) := by
  unfold hatView
  rw [L37.unpack_pack]
  congr 1
  have hh : (controllerView u hist ++ extra).headD [] = u := rfl
  rw [hh]
  unfold controllerView
  rw [List.cons_append, List.zipIdx_cons, List.map_cons]
  rw [show 0 + 1 = 2 * 0 + 1 by rfl, hatView_tail, Nat.zero_add]
  simp [hatItem]

lemma head_view (u : Bits) (hist : List (Bits × Bits)) (extra : List Bits) :
    (unpack (pack (controllerView u hist ++ extra))).headD [] = u := by
  rw [L37.unpack_pack]; rfl

/-! ### The run -/

noncomputable def decList (lam : ℕ) (blocks : Bits) (as : List Bits) : List Bits :=
  as.zipIdx.map fun p => E.dec lam (skB E V lam blocks p.2) p.1

lemma decList_append (lam : ℕ) (blocks : Bits) (as : List Bits) (a : Bits) :
    decList E V lam blocks (as ++ [a]) =
      decList E V lam blocks as ++ [E.dec lam (skB E V lam blocks as.length) a] := by
  simp [decList, List.zipIdx_append]

lemma length_decList (lam : ℕ) (blocks : Bits) (as : List Bits) :
    (decList E V lam blocks as).length = as.length := by simp [decList]

lemma plain_eq (lam : ℕ) (r : Bits) (as : List Bits) :
    plainAnswers E V lam r as = decList E V lam (hatBlocks V lam r) as := rfl

lemma hatV_query (lam : ℕ) (rq blocks : Bits) (h : rq.length = V.coins lam) (j : ℕ)
    (as : List Bits) :
    (hatV E V).query lam (rq ++ blocks) j as =
      msgOf E V lam blocks j (V.query lam rq j (decList E V lam blocks as)) := by
  have h1 : hatQueryCoins V lam (rq ++ blocks) = rq := List.take_left' h
  have h2 : hatBlocks V lam (rq ++ blocks) = blocks := List.drop_left' h
  show hatMessage E V lam j (blockAt E V lam j (hatBlocks V lam (rq ++ blocks)))
    (V.query lam (hatQueryCoins V lam (rq ++ blocks)) j
      (plainAnswers E V lam (rq ++ blocks) as))
    (hatKeys E V lam (rq ++ blocks) (j - 1)).2 = _
  unfold hatKeys
  rw [plain_eq, h1, h2]
  rfl

structure ARel (Ahat : ℕ → Strategy) (lam : ℕ) (rq blocks : Bits) (m : ℕ)
    (st : RunState (adv E V Ahat lam).n) (sh : RunState (Ahat lam).n) : Prop where
  ket : st.ket = sh.ket
  len : st.hist.length = m
  hist : sh.hist = hatHist E V lam blocks 0 st.hist
  alen : sh.answers.length = m
  ans : st.answers = decList E V lam blocks sh.answers
  q : st.hist.map Prod.fst =
    (List.range m).map fun i => V.query lam rq i (st.answers.take i)

lemma adv_rel (Ahat : ℕ → Strategy) (lam : ℕ) (rq blocks uh : Bits)
    (hrq : rq.length = V.coins lam) (huh : uh.length = (Ahat lam).tape) (cs : List Bits) :
    ARel E V Ahat lam rq blocks cs.length
      ((adv E V Ahat lam).run (V.query lam rq) (uh ++ blocks) cs)
      ((Ahat lam).run ((hatV E V).query lam (rq ++ blocks)) uh cs) := by
  induction cs using List.reverseRecOn with
  | nil =>
    have h1 : (adv E V Ahat lam).run (V.query lam rq) (uh ++ blocks) [] =
        (⟨(Ahat lam).init, [], []⟩ : RunState (adv E V Ahat lam).n) := rfl
    have h2 : (Ahat lam).run ((hatV E V).query lam (rq ++ blocks)) uh [] =
        (⟨(Ahat lam).init, [], []⟩ : RunState (Ahat lam).n) := rfl
    rw [h1, h2]
    constructor
    · rfl
    · rfl
    · simp [hatHist]
    · rfl
    · simp [decList]
    · simp
  | append_singleton cs c ih =>
    have ha : (adv E V Ahat lam).run (V.query lam rq) (uh ++ blocks) (cs ++ [c]) =
        (adv E V Ahat lam).runStep (V.query lam rq) (uh ++ blocks)
          ((adv E V Ahat lam).run (V.query lam rq) (uh ++ blocks) cs) c :=
      run_append _ _ _ _ _
    rw [ha, run_append]
    set st : RunState (adv E V Ahat lam).n :=
      (adv E V Ahat lam).run (V.query lam rq) (uh ++ blocks) cs with hst
    set sh := (Ahat lam).run ((hatV E V).query lam (rq ++ blocks)) uh cs with hsh
    set m := cs.length with hm
    have hlen : st.hist.length = m := ih.len
    have hlen' : sh.hist.length = m := by rw [ih.hist, length_hatHist, hlen]
    set q := V.query lam rq m st.answers with hq
    have hqh : (hatV E V).query lam (rq ++ blocks) m sh.answers = msgOf E V lam blocks m q := by
      rw [hatV_query E V lam rq blocks hrq, ← ih.ans]
    have htake : (uh ++ blocks).take (Ahat lam).tape = uh := List.take_left' huh
    have hdrop : (uh ++ blocks).drop (Ahat lam).tape = blocks := List.drop_left' huh
    have hv1 : hatView E V lam (Ahat lam).tape (pack (controllerView (uh ++ blocks) st.hist ++ [q]))
        = pack (controllerView uh sh.hist ++ [msgOf E V lam blocks m q]) := by
      rw [hatView_eq, htake, hdrop, ih.hist]
      rw [List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil, hatItem_odd, hdrop, hlen]
    have hv2 : hatView E V lam (Ahat lam).tape
          (pack (controllerView (uh ++ blocks) (st.hist ++ [(q, c)])))
        = pack (controllerView uh (sh.hist ++ [(msgOf E V lam blocks m q, c)])) := by
      have := hatView_eq E V lam (Ahat lam).tape (uh ++ blocks) (st.hist ++ [(q, c)]) []
      rw [List.append_nil] at this
      rw [this, htake, hdrop, hatHist_append, Nat.zero_add, hlen, ih.hist]
      simp
    have hhd : (unpack (pack (controllerView (uh ++ blocks) (st.hist ++ [(q, c)])))).headD [] =
        uh ++ blocks := by
      have := head_view (uh ++ blocks) (st.hist ++ [(q, c)]) []
      rwa [List.append_nil] at this
    have hA : (adv E V Ahat lam).toVerifier m
          (pack (controllerView (uh ++ blocks) (st.hist ++ [(q, c)]))) =
        E.dec lam (skB E V lam blocks m) ((Ahat lam).toVerifier m
          (pack (controllerView uh (sh.hist ++ [(msgOf E V lam blocks m q, c)])))) := by
      show E.dec lam (skB E V lam (((unpack _).headD []).drop (Ahat lam).tape) m)
        ((Ahat lam).toVerifier m (hatView E V lam (Ahat lam).tape _)) = _
      rw [hhd, hdrop, hv2]
    have hC : (adv E V Ahat lam).toCore m (pack (controllerView (uh ++ blocks) st.hist ++ [q])) =
        (Ahat lam).toCore m (pack (controllerView uh sh.hist ++ [msgOf E V lam blocks m q])) := by
      show (Ahat lam).toCore m (hatView E V lam (Ahat lam).tape _) = _
      rw [hv1]
    have e1 : (adv E V Ahat lam).runStep (V.query lam rq) (uh ++ blocks) st c =
        { ket := act (outcomeProj ((Ahat lam).stepAt m).outW c *
              ((Ahat lam).stepAt m).op ((Ahat lam).toCore m
                (pack (controllerView uh sh.hist ++ [msgOf E V lam blocks m q])))) st.ket
          hist := st.hist ++ [(q, c)]
          answers := st.answers ++ [E.dec lam (skB E V lam blocks m) ((Ahat lam).toVerifier m
            (pack (controllerView uh (sh.hist ++ [(msgOf E V lam blocks m q, c)]))))] } := by
      unfold Strategy.runStep
      dsimp only
      simp only [hlen, ← hq]
      rw [← hC, ← hA]
      rfl
    have e2 : (Ahat lam).runStep ((hatV E V).query lam (rq ++ blocks)) uh sh c =
        { ket := act (outcomeProj ((Ahat lam).stepAt m).outW c *
              ((Ahat lam).stepAt m).op ((Ahat lam).toCore m
                (pack (controllerView uh sh.hist ++ [msgOf E V lam blocks m q])))) sh.ket
          hist := sh.hist ++ [(msgOf E V lam blocks m q, c)]
          answers := sh.answers ++ [(Ahat lam).toVerifier m
            (pack (controllerView uh (sh.hist ++ [(msgOf E V lam blocks m q, c)])))] } := by
      unfold Strategy.runStep
      dsimp only
      simp only [hlen', hqh]
    have hcl : (cs ++ [c]).length = m + 1 := by simp [hm]
    have ansl : st.answers.length = m := by rw [ih.ans, length_decList, ih.alen]
    rw [e1, e2, hcl]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact congrArg (act (outcomeProj ((Ahat lam).stepAt m).outW c *
          ((Ahat lam).stepAt m).op ((Ahat lam).toCore m
            (pack (controllerView uh sh.hist ++ [msgOf E V lam blocks m q]))))) ih.ket
    · simp [hlen]
    · show sh.hist ++ _ = hatHist E V lam blocks 0 (st.hist ++ [(q, c)])
      rw [hatHist_append, Nat.zero_add, hlen, ih.hist]
    · simp [ih.alen]
    · show st.answers ++ _ = decList E V lam blocks (sh.answers ++ _)
      rw [decList_append, ← ih.ans, ih.alen]
    · generalize E.dec lam (skB E V lam blocks m) ((Ahat lam).toVerifier m
          (pack (controllerView uh (sh.hist ++ [(msgOf E V lam blocks m q, c)])))) = a
      dsimp only
      rw [List.range_succ, List.map_append, List.map_append, ih.q]
      congr 1
      · refine List.map_congr_left fun i hi => ?_
        have := List.mem_range.1 hi
        rw [List.take_append_of_le_length (by omega)]
      · simp only [List.map_cons, List.map_nil]
        rw [List.take_left' ansl]

lemma verdict_rel (Ahat : ℕ → Strategy) (lam : ℕ) (rq blocks : Bits)
    (hrq : rq.length = V.coins lam) (m : ℕ) (st : RunState (adv E V Ahat lam).n)
    (sh : RunState (Ahat lam).n) (h : ARel E V Ahat lam rq blocks m st sh) :
    (hatV E V).verdict lam (rq ++ blocks) (transcriptOf sh) =
      V.verdict lam rq (transcriptOf st) := by
  have h1 : hatQueryCoins V lam (rq ++ blocks) = rq := List.take_left' hrq
  have h2 : hatBlocks V lam (rq ++ blocks) = blocks := List.drop_left' hrq
  have hsl : sh.hist.length = m := by rw [h.hist, length_hatHist, h.len]
  have hτl : (transcriptOf sh).length = m := by simp [transcriptOf, hsl, h.alen]
  have hsnd : (transcriptOf sh).map Prod.snd = sh.answers := by
    unfold transcriptOf
    rw [List.map_snd_zip]
    simp [hsl, h.alen]
  have ansl : st.answers.length = m := by rw [h.ans, length_decList, h.alen]
  show V.verdict lam (hatQueryCoins V lam (rq ++ blocks)) _ = _
  rw [h1, plain_eq, h2, hsnd, ← h.ans, hτl]
  congr 1
  unfold transcriptOf
  rw [h.q]
  refine List.ext_getElem (by simp [ansl]) fun i a b => ?_
  have hi : i < m := by simpa using a
  simp [hi, ansl]

lemma adv_accept (Ahat : ℕ → Strategy) (lam : ℕ) :
    (adv E V Ahat lam).acceptProb V lam = (Ahat lam).acceptProb (hatV E V) lam := by
  rw [accept_eq_sum, accept_eq_sum]
  have hc : (hatV E V).coins lam = V.coins lam + chainCoins E V lam := rfl
  have ht : (adv E V Ahat lam).tape = (Ahat lam).tape + chainCoins E V lam := rfl
  have hr : (hatV E V).rounds lam = V.rounds lam := rfl
  rw [hc, ht, hr, avgCoins_append (V.coins lam) (chainCoins E V lam)]
  refine avgCoins_congr _ fun rq hrq => ?_
  rw [avgCoins_comm (chainCoins E V lam) (Ahat lam).tape, avgCoins_append]
  refine avgCoins_congr _ fun uh huh => ?_
  refine congrArg (avgCoins _) (funext fun blocks => ?_)
  have key : ∀ f : (Ahat lam).Outcomes (V.rounds lam),
      (if V.verdict lam rq (transcriptOf ((adv E V Ahat lam).run (V.query lam rq) (uh ++ blocks)
          ((Ahat lam).outcomeList f))) = true then
        ‖((adv E V Ahat lam).run (V.query lam rq) (uh ++ blocks) ((Ahat lam).outcomeList f)).ket‖ ^ 2
          else 0) =
      (if (hatV E V).verdict lam (rq ++ blocks) (transcriptOf ((Ahat lam).run
          ((hatV E V).query lam (rq ++ blocks)) uh ((Ahat lam).outcomeList f))) = true then
        ‖((Ahat lam).run ((hatV E V).query lam (rq ++ blocks)) uh ((Ahat lam).outcomeList f)).ket‖ ^ 2
          else 0) := by
    intro f
    have h := adv_rel E V Ahat lam rq blocks uh hrq huh ((Ahat lam).outcomeList f)
    have hv := verdict_rel E V Ahat lam rq blocks hrq _ _ _ h
    have hk : ‖((adv E V Ahat lam).run (V.query lam rq) (uh ++ blocks)
        ((Ahat lam).outcomeList f)).ket‖ ^ 2 =
        ‖((Ahat lam).run ((hatV E V).query lam (rq ++ blocks)) uh
          ((Ahat lam).outcomeList f)).ket‖ ^ 2 :=
      congrArg (fun x : EuclideanSpace ℂ (Qubits (Ahat lam).n) => ‖x‖ ^ 2) h.ket
    rw [hk, hv]
  exact Finset.sum_congr rfl fun f _ => key f

/-! ### Efficiency -/

include hE in
lemma msgOf_PS {D : Ix → Dom} (hn : PB Ix.z (fun i => (D i).n)) {J : Type} (g : J → Ix)
    {l : J → ℕ} (blocks q : ∀ j, (D (g j)).α → Bits)
    (hb : PS (fun j => D (g j)) (fun j => (g j).z) blocks)
    (hq : PS (fun j => D (g j)) (fun j => (g j).z) q) :
    PS (fun j => D (g j)) (fun j => (g j).z)
      (fun j a => msgOf E V (g j).lam (blocks j a) (l j) (q j a)) := by
  have hn' : PB (fun j => (g j).z) (fun j => (D (g j)).n) := PB.comp hn g
  have hlam : PB (fun j => (g j).z) (fun j => (g j).lam) := PB.comp pb_lam g
  have hblk : ∀ m : J → ℕ, PS (fun j => D (g j)) (fun j => (g j).z)
      (fun j a => blockAt E V (g j).lam (m j) (blocks j a)) := fun m =>
    PS.take (PS.drop hb (fun j => blocksBefore E V (g j).lam (m j)))
      (fun j => blockLen E V (g j).lam (m j))
  have hkeys : ∀ m : J → ℕ, PS (fun j => D (g j)) (fun j => (g j).z)
      (fun j a => pack [(E.gen (g j).lam (genPart E (g j).lam
          (blockAt E V (g j).lam (m j) (blocks j a)))).1,
        (E.gen (g j).lam (genPart E (g j).lam
          (blockAt E V (g j).lam (m j) (blocks j a)))).2]) := fun m =>
    gen_PS E hE hlam (PS.take (hblk m) (fun j => E.genCoins (g j).lam))
  have hpk : PS (fun j => D (g j)) (fun j => (g j).z)
      (fun j a => (E.gen (g j).lam (genPart E (g j).lam
        (blockAt E V (g j).lam (l j) (blocks j a)))).1) :=
    (PS.item hn' (hkeys l) (k := fun _ => 0) (PB.const _ 0)).congr fun j a => by
      rw [L37.unpack_pack]; rfl
  have hsk : PS (fun j => D (g j)) (fun j => (g j).z)
      (fun j a => skB E V (g j).lam (blocks j a) (l j - 1)) :=
    (PS.item hn' (hkeys (fun j => l j - 1)) (k := fun _ => 1) (PB.const _ 1)).congr fun j a => by
      rw [L37.unpack_pack]; rfl
  have hencP : PS (fun j => D (g j)) (fun j => (g j).z)
      (fun j a => encPart E V (g j).lam (l j) (blockAt E V (g j).lam (l j) (blocks j a))) :=
    PS.take (PS.drop (hblk l) (fun j => E.genCoins (g j).lam))
      (fun j => E.encCoins (g j).lam (V.qLen (g j).lam (l j)))
  have hskP : PS (fun j => D (g j)) (fun j => (g j).z)
      (fun j a => skEncPart E V (g j).lam (l j) (blockAt E V (g j).lam (l j) (blocks j a))) :=
    PS.drop (hblk l) (fun j => E.genCoins (g j).lam + E.encCoins (g j).lam (V.qLen (g j).lam (l j)))
  have h3 := PS.ite (PBl.const (D := fun j => D (g j)) (z := fun j => (g j).z)
    (fun j => decide (l j = 0))) PS.nil (enc_PS E hE hlam hpk hsk hskP)
  have all := PS.append (PS.append (PS.packOne hpk)
    (PS.packOne (enc_PS E hE hlam hpk hq hencP))) (PS.packOne h3)
  refine all.congr fun j a => ?_
  unfold msgOf hatMessage
  simp [pack]

include hE in
lemma hatView_PS (T : ℕ → ℕ) :
    PS IxD Ix.z (fun i a => hatView E V i.lam (T i.lam) a.1) := by
  have hv := ps_input
  have hu : PS IxD Ix.z (fun _ a => (unpack a.1).headD []) := PS.headD hv
  obtain ⟨M, hM, hlen⟩ := hv.width
  let g : (Σ i, Fin (M i)) → Ix := fun x => x.1
  have hn' : PB (fun x : Σ i, Fin (M i) => x.1.z) (fun x => (IxD x.1).n) := PB.comp pb_dom g
  have hidx : PB (fun x : Σ i, Fin (M i) => x.1.z) (fun x => x.2.val) := by
    obtain ⟨c, d, k⟩ := hM
    exact ⟨c, d, fun x => le_trans (le_of_lt x.2.2) (k x.1)⟩
  have hv' := PS.reindex hv g
  have hu' := PS.reindex hu g
  have hit : PS (fun x : Σ i, Fin (M i) => IxD x.1) (fun x => x.1.z)
      (fun x a => (unpack a.1).getD x.2.val []) :=
    PS.item (D := fun x : Σ i, Fin (M i) => IxD x.1) hn'
      (f := fun _ a => a.1) hv' hidx
  have hguard : PBl (fun x : Σ i, Fin (M i) => IxD x.1) (fun x => x.1.z)
      (fun x a => decide (x.2.val < (unpack a.1).length)) :=
    PBl.hasItem (D := fun x : Σ i, Fin (M i) => IxD x.1) hn' (f := fun _ a => a.1) hv' hidx
  have hmsg := msgOf_PS E V hE (D := IxD) pb_dom g (l := fun x => x.2.val / 2)
    (fun x a => ((unpack a.1).headD []).drop (T x.1.lam))
    (fun x a => (unpack a.1).getD x.2.val [])
    (PS.drop (D := fun x : Σ i, Fin (M i) => IxD x.1) hu' (fun x => T x.1.lam)) hit
  have hitem := PS.ite (PBl.const (D := fun x : Σ i, Fin (M i) => IxD x.1)
      (z := fun x => x.1.z) (fun x => decide (x.2.val = 0)))
    (PS.take (D := fun x : Σ i, Fin (M i) => IxD x.1) hu' (fun x => T x.1.lam))
    (PS.ite (PBl.const (D := fun x : Σ i, Fin (M i) => IxD x.1) (z := fun x => x.1.z)
      (fun x => decide (x.2.val % 2 = 1))) hmsg hit)
  have hbody := PS.ite hguard (PS.packOne hitem) PS.nil
  have := PS.concat pb_dom hM (f := fun i l a => if decide (l < (unpack a.1).length) then
    TightPQRepetition.Main.packOne
      (if decide (l = 0) then ((unpack a.1).headD []).take (T i.lam)
       else if decide (l % 2 = 1) then
         msgOf E V i.lam (((unpack a.1).headD []).drop (T i.lam)) (l / 2) ((unpack a.1).getD l [])
       else (unpack a.1).getD l []) else []) hbody
  refine this.congr fun i a => ?_
  have hle : (unpack a.1).length ≤ M i := (length_unpack_le _).trans (hlen i a)
  rw [flatMap_range_guard _ _ hle]
  unfold hatView
  have e : (unpack a.1).zipIdx.map (hatItem E V i.lam (T i.lam) ((unpack a.1).headD [])) =
      (List.range (unpack a.1).length).map (fun l =>
        hatItem E V i.lam (T i.lam) ((unpack a.1).headD []) ((unpack a.1).getD l [], l)) := by
    refine List.ext_getElem (by simp) fun l h1 h2 => ?_
    have hl : l < (unpack a.1).length := by simpa using h1
    simp [hl]
  rw [e, pack_map_range]
  congr 1
  funext l
  unfold hatItem
  simp only [decide_eq_true_eq]

lemma qpt_len {A : ℕ → Strategy} (hA : IsQPT A) :
    ∃ P : Polynomial ℕ, ∀ lam j v,
      ((A lam).toCore j v).length ≤ P.eval lam ∧ ((A lam).toVerifier j v).length ≤ P.eval lam := by
  obtain ⟨_, _, _, _, L, ⟨P, hP⟩, h⟩ := hA
  exact ⟨P, fun lam j v => ⟨(h lam j v).1.trans (hP _), (h lam j v).2.trans (hP _)⟩⟩

include hE hV in
lemma adv_qpt (Ahat : ℕ → Strategy) (hA : IsQPT Ahat) : IsQPT (adv E V Ahat) := by
  obtain ⟨P, hP⟩ := qpt_len hA
  obtain ⟨hval, hsize, ⟨sc, hsc, hcore⟩, ⟨sv, hsv, hver⟩, _⟩ := hA
  have hview := hatView_PS E V hE (fun lam => (Ahat lam).tape)
  have hlamj : PB Ix.z (fun i => i.lam + i.j) := PB.add pb_lam pb_j
  refine ⟨fun lam => hval lam, ?_, ?_, ?_, ?_⟩
  · obtain ⟨C, hC, _, hCb⟩ := chain_bound (E := E) (V := V) hE hV
    obtain ⟨Q, hQ⟩ := polyBound_add hsize hC
    refine ⟨Q, fun lam => le_trans ?_ (hQ lam)⟩
    have := hCb lam
    simp only [Strategy.size, adv]
    omega
  · refine efficient₂_of_PS _ ?_
    exact PS.callPoly hview (fun i x => (Ahat i.lam).toCore i.j x) hsc hlamj
      (fun i m => hcore i.lam i.j m)
  · refine efficient₂_of_PS _ ?_
    have ha : PS IxD Ix.z (fun i a => (Ahat i.lam).toVerifier i.j
        (hatView E V i.lam (Ahat i.lam).tape a.1)) :=
      PS.callPoly hview (fun i x => (Ahat i.lam).toVerifier i.j x) hsv hlamj
        (fun i m => hver i.lam i.j m)
    have hblocks : PS IxD Ix.z (fun i a => ((unpack a.1).headD []).drop (Ahat i.lam).tape) :=
      PS.drop (PS.headD ps_input) (fun i => (Ahat i.lam).tape)
    have hkeys : PS IxD Ix.z (fun i a => pack [(E.gen i.lam (genPart E i.lam
          (blockAt E V i.lam i.j (((unpack a.1).headD []).drop (Ahat i.lam).tape)))).1,
        (E.gen i.lam (genPart E i.lam
          (blockAt E V i.lam i.j (((unpack a.1).headD []).drop (Ahat i.lam).tape)))).2]) :=
      gen_PS E hE pb_lam (PS.take (PS.take (PS.drop hblocks
        (fun i => blocksBefore E V i.lam i.j)) (fun i => blockLen E V i.lam i.j))
        (fun i => E.genCoins i.lam))
    have hsk : PS IxD Ix.z (fun i a => skB E V i.lam
        (((unpack a.1).headD []).drop (Ahat i.lam).tape) i.j) :=
      (PS.item pb_dom hkeys (k := fun _ => 1) (PB.const _ 1)).congr fun i a => by
        rw [L37.unpack_pack]; rfl
    exact dec_PS E hE pb_lam hsk ha
  · obtain ⟨_, ⟨Sk, hSk⟩, _, _, hgl, _, _, _, ⟨s, ⟨S, hS⟩, hdec⟩⟩ := hE
    refine ⟨fun lam => P.eval lam +
      S.eval (lam + (2 * Sk.eval lam + 2 * P.eval lam + 2)), ?_, fun lam j v => ⟨?_, ?_⟩⟩
    · refine ⟨P + S.comp (Polynomial.X + (2 * Sk + 2 * P + 2)), fun n => le_of_eq ?_⟩
      simp [Polynomial.eval_comp]
    · exact ((hP lam j _).1).trans (Nat.le_add_right _ _)
    · refine le_trans ?_ (Nat.le_add_left _ _)
      set sk := skB E V lam (((unpack v).headD []).drop (Ahat lam).tape) j with hsk
      set ct := (Ahat lam).toVerifier j (hatView E V lam (Ahat lam).tape v) with hct
      show (E.dec lam sk ct).length ≤ _
      have h1 : sk.length = E.skLen lam := (hgl lam _).2
      have h2 : ct.length ≤ P.eval lam := (hP lam j _).2
      have h3 := length_of_computed (hdec lam (pack [sk, ct]).length) (pack [sk, ct]) rfl
      simp only [L37.unpack_pack, List.getD_cons_zero, List.getD_cons_succ] at h3
      refine h3.trans ((hS _).trans (eval_mono _ ?_))
      rw [length_pack_two, h1]
      have := hSk lam
      omega

include hE hV in
theorem part1 (Ahat : ℕ → Strategy) (hA : IsQPT Ahat) :
    ∃ A : ℕ → Strategy, IsQPT A ∧ SameUpToNegl Ahat (hatV E V) A V := by
  refine ⟨adv E V Ahat, adv_qpt E V hE hV Ahat hA, fun _ => 0, ⟨fun _ => le_rfl, fun c => ?_⟩,
    fun lam => ?_⟩
  · exact ⟨0, fun n _ => by positivity⟩
  · rw [adv_accept]
    simp

end Sim

end TightPQRepetition.Main.Dev.L35
end

section
set_option autoImplicit false

/-! Lemma 3.5, part (3): classical honest provers with classical FHE. -/

namespace TightPQRepetition.Main.Dev.L35

open QAlgorithms Matrix TightPQRepetition.Main TightPQRepetition.Main.Dev.Circ
  TightPQRepetition.Main.Dev.Prob TightPQRepetition.Main.Dev.C541 TightPQRepetition.Main.Dev.L37
  MIPRE.SAT

/-! ## Strings of a polynomial family as Boolean maps -/

lemma boolMaps {I : Type} (z n M : I → ℕ) (f : I → Bits → Bits)
    (h : PS (fun i => Dom.str (n i)) z (fun i a => f i a.1)) (hM : PB z M)
    (hlen : ∀ i (x : Bits), x.length = n i → (f i x).length = M i) :
    ∃ C : I → BoolMap, (∀ i, (C i).length = M i) ∧
      (∀ i (x : Bits), x.length = n i → boolMapEval (C i) x = f i x) ∧
      PB z (fun i => boolMapSize (C i)) := by
  obtain ⟨S, hS, k⟩ := computed_of_PS (z := z) (n := n) (f := f) h
  choose L Cc hL hsz hspec using k
  let C : I → BoolMap := fun i => List.ofFn fun m : Fin (M i) =>
    if h : 2 * m.val + 1 < L i then Cc i ⟨2 * m.val + 1, h⟩ else ⟨0, []⟩
  have hlt : ∀ i, ∀ m < M i, 2 * m + 1 < L i := by
    intro i m hm
    have h0 : (zeros (n i)).length = n i := by simp [zeros]
    have h1 := (hspec i _ h0).1
    rw [length_packOne, hlen i _ h0] at h1
    omega
  refine ⟨C, fun i => by simp [C], fun i x hx => ?_, ?_⟩
  · refine List.ext_getElem (by simp [boolMapEval, C, hlen i x hx]) fun m h1 h2 => ?_
    have hm : m < M i := by simpa [boolMapEval, C] using h1
    have h3 := hlt i m hm
    simp only [boolMapEval, C, List.getElem_map, List.getElem_ofFn, dif_pos h3]
    rw [← (hspec i x hx).2 ⟨_, h3⟩]
    simp only [getD_packOne_odd]
    exact List.getD_eq_getElem _ _ h2
  · refine PB.le (PB.add hM hS) fun i => ?_
    have e : boolMapSize (C i) = M i + ∑ m : Fin (M i), (if h : 2 * m.val + 1 < L i then
        (Cc i ⟨2 * m.val + 1, h⟩).size else 0) := by
      unfold boolMapSize
      simp only [C, List.map_ofFn, List.sum_ofFn, Function.comp_def, Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      split
      · rfl
      · rfl
    rw [e]
    refine Nat.add_le_add_left (le_trans ?_ (hsz i)) _
    have hinj : Function.Injective fun m : Fin (M i) => (⟨2 * m.val + 1, hlt i m.val m.2⟩ : Fin (L i)) :=
      fun a b hab => Fin.ext (by
        have := congrArg Fin.val hab
        simp only at this
        omega)
    have : ∑ m : Fin (M i), (if h : 2 * m.val + 1 < L i then
          (Cc i ⟨2 * m.val + 1, h⟩).size else 0) =
        ∑ w ∈ Finset.univ.image (fun m : Fin (M i) =>
          (⟨2 * m.val + 1, hlt i m.val m.2⟩ : Fin (L i))), (Cc i w).size := by
      rw [Finset.sum_image fun a _ b _ h => hinj h]
      exact Finset.sum_congr rfl fun m _ => dif_pos (hlt i m.val m.2)
    rw [this]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-! ## The data -/

section Classical

variable (F : ClassicalFHE) (V : Verifier) (P : ℕ → Strategy) (a : ℕ → ℕ → ℕ)
  (Pc : Polynomial ℕ)

def tau (lam : ℕ) : ℕ := (P lam).tape

def Qs (lam m : ℕ) : ℕ := ((List.range m).map (V.qLen lam)).sum

def Nm (lam j : ℕ) : ℕ := tau P lam + Qs V lam (j + 1)

def Km (lam j : ℕ) : ℕ := Pc.eval (lam + (Nm V P lam j + a lam j))

def padm (lam j : ℕ) (c : Bits) : Bits :=
  padTo (2 * Km V P a Pc lam j + 1) (TightPQRepetition.Main.packOne c)

def xl (lam j : ℕ) : ℕ := if j = 0 then tau P lam else 2 * Km V P a Pc lam (j - 1) + 1

def nin (lam j : ℕ) : ℕ :=
  V.qLen lam j + (if j = 0 then 0 else F.skLen lam) + xl V P a Pc lam j

/-- The new memory `u ++ q_0 ++ ⋯ ++ q_j` from the plaintext inputs of round `j`. -/
def memF (lam j : ℕ) (x : Bits) : Bits :=
  padTo (Nm V P lam j)
    (if j = 0 then x.drop (V.qLen lam j) ++ x.take (V.qLen lam j)
     else padTo (Nm V P lam (j - 1))
        (F.dec lam ((x.drop (V.qLen lam j)).take (F.skLen lam))
          (headS (x.drop (V.qLen lam j + F.skLen lam)))) ++ x.take (V.qLen lam j))

def qsl (lam : ℕ) (M : Bits) (l : ℕ) : Bits :=
  (M.drop (tau P lam + Qs V lam l)).take (V.qLen lam l)

def viewOf (lam j : ℕ) (M : Bits) : Bits :=
  pack (controllerView (M.take (tau P lam))
    ((List.range (j + 1)).map fun l => (qsl V P lam M l, [])))

def ansF (lam j : ℕ) (x : Bits) : Bits :=
  padTo (a lam j) ((P lam).toVerifier j (viewOf V P lam j (memF F V P lam j x)))

lemma padTo_of_length (n : ℕ) (x : Bits) (h : x.length = n) : padTo n x = x := by
  unfold padTo
  exact List.take_left' h

lemma padTo_eq_append (n : ℕ) (x : Bits) (h : x.length ≤ n) :
    padTo n x = x ++ zeros (n - x.length) := by
  unfold padTo zeros
  rw [List.take_append, List.take_of_length_le h, List.take_replicate]
  congr 2
  omega

lemma length_memF (lam j : ℕ) (x : Bits) : (memF F V P lam j x).length = Nm V P lam j :=
  length_padTo _ _

lemma length_ansF (lam j : ℕ) (x : Bits) : (ansF F V P a lam j x).length = a lam j :=
  length_padTo _ _

/-! ## Polynomial bounds -/

/-- The rounds that matter. -/
abbrev Rd := {i : ℕ × ℕ // i.2 < V.rounds i.1}

structure Good : Prop where
  F_valid : F.IsValid
  V_eff : V.IsEfficient
  P_qpt : IsQPT P
  P_ans : ∀ lam, (P lam).HasAnswerLen (a lam)
  compact : ∀ lam pk C cts r, ∀ ct ∈ F.eval lam pk C cts r,
    ct.length ≤ Pc.eval (lam + (C.map List.length).sum)

variable {F V P a Pc}

lemma bounds (G : Good F V P a Pc) :
    ∃ B : ℕ → ℕ, PolyBound B ∧ ∀ lam j, j < V.rounds lam →
      V.qLen lam j ≤ B lam ∧ Nm V P lam j ≤ B lam ∧ a lam j ≤ B lam ∧
        Km V P a Pc lam j ≤ B lam ∧ F.skLen lam ≤ B lam ∧ tau P lam ≤ B lam := by
  obtain ⟨⟨_, ⟨Sk, hSk⟩, _, _, _, _, _, _, _⟩, _⟩ := G.F_valid
  obtain ⟨⟨R, hR⟩, _, ⟨sq, ⟨Q, hQ⟩, hq⟩, _⟩ := G.V_eff
  obtain ⟨L, hL⟩ := qpt_len G.P_qpt
  obtain ⟨_, ⟨Sz, hSz⟩, _⟩ := G.P_qpt
  let N : Polynomial ℕ := Sz + R * Q
  let K : Polynomial ℕ := Pc.comp (Polynomial.X + (N + L))
  let B : Polynomial ℕ := Q + N + L + K + Sk + Sz
  refine ⟨fun n => B.eval n, polyBound_eval B, fun lam j hj => ?_⟩
  have h1 : V.qLen lam j ≤ Q.eval lam := (hq lam j hj).trans (hQ _)
  have htau : tau P lam ≤ Sz.eval lam := by
    refine le_trans ?_ (hSz lam)
    show (P lam).tape ≤ (P lam).size
    unfold Strategy.size
    omega
  have hQs : Qs V lam (j + 1) ≤ R.eval lam * Q.eval lam := by
    unfold Qs
    refine (List.sum_le_card_nsmul _ (Q.eval lam) fun x hx => ?_).trans ?_
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hx
      have := List.mem_range.1 hl
      exact (hq lam l (by omega)).trans (hQ _)
    · simp only [List.length_map, List.length_range, smul_eq_mul]
      exact Nat.mul_le_mul_right _ (le_trans (by omega) (hR lam))
  have h2 : Nm V P lam j ≤ N.eval lam := by
    simp only [Nm, N, Polynomial.eval_add, Polynomial.eval_mul]
    omega
  have h3 : a lam j ≤ L.eval lam := by
    rw [← G.P_ans lam j []]
    exact (hL lam j []).2
  have h4 : Km V P a Pc lam j ≤ K.eval lam := by
    simp only [Km, K, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X]
    exact eval_mono _ (by omega)
  have h5 : F.skLen lam ≤ Sk.eval lam := hSk lam
  simp only [B, Polynomial.eval_add]
  omega

lemma pb_of_poly {I : Type} {z lam : I → ℕ} (hlam : PB z lam) {B : ℕ → ℕ} (hB : PolyBound B)
    {g : I → ℕ} (h : ∀ i, g i ≤ B (lam i)) : PB z g :=
  PB.polyBound hB hlam h

/-! ## The circuits -/

lemma pb_dom_of {I : Type} {z lam n : I → ℕ} (hlam : PB z lam) {B : ℕ → ℕ} (hB : PolyBound B)
    (h : ∀ i, n i ≤ 5 * B (lam i) + 1) : PB z (fun i => (Dom.str (n i)).n) :=
  PB.le (PB.add (PB.mul (PB.const z 5) (pb_of_poly hlam hB fun _ => le_rfl)) (PB.const z 1)) h

lemma ps_zeros {I : Type} {D : I → Dom} {z : I → ℕ} {m : I → ℕ} (hm : PB z m) :
    PS D z (fun i _ => zeros (m i)) :=
  PS.const (fun i => zeros (m i)) hm (fun i => by simp [zeros])

lemma ps_padTo {I : Type} {D : I → Dom} {z : I → ℕ} {m : I → ℕ} (hm : PB z m)
    {f : ∀ i, (D i).α → Bits} (hf : PS D z f) : PS D z (fun i a => padTo (m i) (f i a)) :=
  PS.take (PS.append hf (ps_zeros hm)) m

lemma circuits (G : Good F V P a Pc) :
    ∃ Cm Ca : ℕ → ℕ → BoolMap,
      (∀ lam j, j < V.rounds lam → (Cm lam j).length = Nm V P lam j ∧
        (Ca lam j).length = a lam j) ∧
      (∀ lam j, j < V.rounds lam → ∀ x : Bits, x.length = nin F V P a Pc lam j →
        boolMapEval (Cm lam j) x = memF F V P lam j x ∧
        boolMapEval (Ca lam j) x = ansF F V P a lam j x) ∧
      ∃ B : ℕ → ℕ, PolyBound B ∧ ∀ lam j, j < V.rounds lam →
        boolBlockSize [Cm lam j, Ca lam j] ≤ B lam := by
  obtain ⟨B, hB, hb⟩ := bounds G
  obtain ⟨_, _, _, ⟨sv, hsv, hver⟩, _⟩ := G.P_qpt
  let I := Rd V
  let z : I → ℕ := fun i => i.1.1
  have hlam : PB z (fun i => i.1.1) := PB.self z
  have hj : PB z (fun i => i.1.2) := by
    obtain ⟨⟨R, hR⟩, _⟩ := G.V_eff
    exact pb_of_poly hlam (polyBound_eval R) fun i => le_trans (le_of_lt i.2) (hR _)
  let n : I → ℕ := fun i => nin F V P a Pc i.1.1 i.1.2
  have hbi := fun i : I => hb i.1.1 i.1.2 i.2
  have hprev : ∀ i : I, i.1.2 ≠ 0 → Nm V P i.1.1 (i.1.2 - 1) ≤ B i.1.1 ∧
      Km V P a Pc i.1.1 (i.1.2 - 1) ≤ B i.1.1 := by
    intro i hi
    have h := hb i.1.1 (i.1.2 - 1) (by have := i.2; omega)
    exact ⟨h.2.1, h.2.2.2.1⟩
  have hn : PB z (fun i => (Dom.str (n i)).n) := by
    refine pb_dom_of hlam hB fun i => ?_
    have h := hbi i
    show nin F V P a Pc i.1.1 i.1.2 ≤ _
    unfold nin xl
    by_cases h0 : i.1.2 = 0
    · rw [if_pos h0, if_pos h0]
      omega
    · rw [if_neg h0, if_neg h0]
      have := hprev i h0
      omega
  have pN : PB z (fun i => Nm V P i.1.1 i.1.2) := pb_of_poly hlam hB fun i => (hbi i).2.1
  have pN' : PB z (fun i : I => if i.1.2 = 0 then 0 else Nm V P i.1.1 (i.1.2 - 1)) := by
    refine pb_of_poly hlam hB fun i => ?_
    split
    · omega
    · exact (hprev i ‹_›).1
  have pa : PB z (fun i => a i.1.1 i.1.2) := pb_of_poly hlam hB fun i => (hbi i).2.2.1
  let D : I → Dom := fun i => Dom.str (n i)
  have hv : PS D z (fun _ x => x.1) := PS.input (z := z) (n := n) hn
  have hmem : PS D z (fun i x => memF F V P i.1.1 i.1.2 x.1) := by
    have hq : PS D z (fun i x => x.1.take (V.qLen i.1.1 i.1.2)) :=
      PS.take hv (fun i => V.qLen i.1.1 i.1.2)
    have h0 := PS.append (PS.drop hv (fun i : I => V.qLen i.1.1 i.1.2)) hq
    have hsk : PS D z (fun i x => (x.1.drop (V.qLen i.1.1 i.1.2)).take (F.skLen i.1.1)) :=
      PS.take (PS.drop hv (fun i : I => V.qLen i.1.1 i.1.2)) (fun i => F.skLen i.1.1)
    have hct : PS D z (fun i x => headS (x.1.drop (V.qLen i.1.1 i.1.2 + F.skLen i.1.1))) :=
      PS.headS (PS.drop hv (fun i : I => V.qLen i.1.1 i.1.2 + F.skLen i.1.1))
    have hd := dec_PS F.toEncScheme G.F_valid.1 hlam hsk hct
    have h1 := PS.append (ps_padTo pN' hd) hq
    have h := ps_padTo pN (PS.ite (PBl.const (D := D) (z := z) (fun i => decide (i.1.2 = 0))) h0 h1)
    refine h.congr fun i x => ?_
    unfold memF
    by_cases h0 : i.1.2 = 0
    · simp [h0]
    · simp [h0]
  have hans : PS D z (fun i x => ansF F V P a i.1.1 i.1.2 x.1) := by
    have hu : PS D z (fun i x => (memF F V P i.1.1 i.1.2 x.1).take (tau P i.1.1)) :=
      PS.take hmem (fun i => tau P i.1.1)
    have hT : PB z (fun i : I => i.1.2 + 1) := PB.add hj (PB.const z 1)
    let g : (Σ i : I, Fin (i.1.2 + 1)) → I := fun x => x.1
    have hmem' := PS.reindex hmem g
    have hq : PS (fun x : Σ i : I, Fin (i.1.2 + 1) => D x.1) (fun x => z x.1)
        (fun x y => qsl V P x.1.1.1 (memF F V P x.1.1.1 x.1.1.2 y.1) x.2.val) :=
      PS.take (PS.drop hmem' (fun x => tau P x.1.1.1 + Qs V x.1.1.1 x.2.val))
        (fun x => V.qLen x.1.1.1 x.2.val)
    have hitem := PS.append (PS.packOne hq) (PS.packOne
      (PS.nil (D := fun x : Σ i : I, Fin (i.1.2 + 1) => D x.1) (z := fun x => z x.1)))
    have hcat := PS.concat (D := D) (z := z) hn hT (f := fun i l y =>
      TightPQRepetition.Main.packOne (qsl V P i.1.1 (memF F V P i.1.1 i.1.2 y.1) l) ++
        TightPQRepetition.Main.packOne []) hitem
    have hview : PS D z (fun i x => viewOf V P i.1.1 i.1.2 (memF F V P i.1.1 i.1.2 x.1)) := by
      refine (PS.append (PS.packOne hu) hcat).congr fun i x => ?_
      unfold viewOf controllerView flattenPairs
      rw [pack_cons]
      congr 1
      unfold pack
      rw [List.flatMap_assoc, List.flatMap_map]
      congr 1
    have hcall := PS.callPoly hview (fun i y => (P i.1.1).toVerifier i.1.2 y) hsv
      (PB.add hlam hj) (fun i m => hver i.1.1 i.1.2 m)
    exact ps_padTo pa hcall
  obtain ⟨C1, l1, e1, s1⟩ := boolMaps z n (fun i => Nm V P i.1.1 i.1.2)
    (fun i x => memF F V P i.1.1 i.1.2 x) hmem pN (fun i x _ => length_memF _ _ _ _ _ _)
  obtain ⟨C2, l2, e2, s2⟩ := boolMaps z n (fun i => a i.1.1 i.1.2)
    (fun i x => ansF F V P a i.1.1 i.1.2 x) hans pa (fun i x _ => length_ansF _ _ _ _ _ _ _)
  refine ⟨fun lam j => if h : j < V.rounds lam then C1 ⟨(lam, j), h⟩ else [],
    fun lam j => if h : j < V.rounds lam then C2 ⟨(lam, j), h⟩ else [], ?_, ?_, ?_⟩
  · intro lam j h
    simp only [dif_pos h]
    exact ⟨l1 _, l2 _⟩
  · intro lam j h x hx
    simp only [dif_pos h]
    exact ⟨e1 ⟨(lam, j), h⟩ x hx, e2 ⟨(lam, j), h⟩ x hx⟩
  · obtain ⟨c, d, k⟩ := PB.add (PB.add s1 s2) (PB.const z 2)
    refine ⟨fun w => c * (w + 1) ^ d, polyBound_pow_succ c d, fun lam j h => ?_⟩
    refine le_trans ?_ (k ⟨(lam, j), h⟩)
    simp only [dif_pos h, boolBlockSize, boolMapSize, List.length_cons, List.length_nil,
      List.flatten_cons, List.flatten_nil, List.append_nil, List.map_append, List.sum_append]
    omega

/-! ## The prover -/

variable (F V P a Pc) (Cm Ca : ℕ → ℕ → BoolMap)

def Cs (lam j : ℕ) : List BoolMap := [Cm lam j, Ca lam j]

def zl (lam j : ℕ) : ℕ :=
  F.encCoins lam (xl V P a Pc lam j) + F.evalCoins lam (boolBlockSize (Cs Cm Ca lam j))

def zoff (lam j : ℕ) : ℕ := ((List.range j).map (zl F V P a Pc Cm Ca lam)).sum

def zb (lam j : ℕ) (Z : Bits) : Bits :=
  slice Z (zoff F V P a Pc Cm Ca lam j) (zl F V P a Pc Cm Ca lam j)

def ctsR (lam i : ℕ) (u ze hq prev : Bits) : List Bits :=
  [(unpack hq).getD 1 []] ++ (if i = 0 then [] else [(unpack hq).getD 2 []]) ++
    [F.enc lam ((unpack hq).getD 0 []) (if i = 0 then u else prev)
      (ze.take (F.encCoins lam (xl V P a Pc lam i)))]

def evR (lam i : ℕ) (u ze hq prev : Bits) : List Bits :=
  F.eval lam ((unpack hq).getD 0 []) (Cs Cm Ca lam i) (ctsR F V P a Pc lam i u ze hq prev)
    (ze.drop (F.encCoins lam (xl V P a Pc lam i)))

def prevAt (lam : ℕ) (u Z : Bits) (hq : ℕ → Bits) : ℕ → Bits
  | 0 => []
  | i + 1 => padm V P a Pc lam i
      ((evR F V P a Pc Cm Ca lam i u (zb F V P a Pc Cm Ca lam i Z) (hq i)
        (prevAt lam u Z hq i)).getD 0 [])

def evAt (lam : ℕ) (u Z : Bits) (hq : ℕ → Bits) (j : ℕ) : List Bits :=
  evR F V P a Pc Cm Ca lam j u (zb F V P a Pc Cm Ca lam j Z) (hq j)
    (prevAt F V P a Pc Cm Ca lam u Z hq j)

def ansHat (lam : ℕ) (u Z : Bits) (hq : ℕ → Bits) (j : ℕ) : Bits :=
  (evAt F V P a Pc Cm Ca lam u Z hq j).getD 1 []

noncomputable def phat (lam : ℕ) : Strategy where
  n := (P lam).n
  init := (P lam).init
  steps := []
  tape := tau P lam + zoff F V P a Pc Cm Ca lam (V.rounds lam)
  toCore _ _ := []
  toVerifier j v :=
    if j < V.rounds lam then
      ansHat F V P a Pc Cm Ca lam (((unpack v).headD []).take (tau P lam))
        (((unpack v).headD []).drop (tau P lam)) (fun i => (unpack v).getD (2 * i + 1) []) j
    else []

variable {F V P a Pc Cm Ca}

lemma prevAt_congr (lam : ℕ) (u Z Z' : Bits) (hq hq' : ℕ → Bits) (n : ℕ)
    (h : ∀ i < n, hq i = hq' i)
    (hz : ∀ i < n, zb F V P a Pc Cm Ca lam i Z = zb F V P a Pc Cm Ca lam i Z') :
    prevAt F V P a Pc Cm Ca lam u Z hq n = prevAt F V P a Pc Cm Ca lam u Z' hq' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold prevAt
    rw [ih (fun i hi => h i (by omega)) (fun i hi => hz i (by omega)), h n (by omega),
      hz n (by omega)]

lemma ansHat_congr (lam : ℕ) (u Z : Bits) (hq hq' : ℕ → Bits) (n : ℕ)
    (h : ∀ i ≤ n, hq i = hq' i) :
    ansHat F V P a Pc Cm Ca lam u Z hq n = ansHat F V P a Pc Cm Ca lam u Z hq' n := by
  unfold ansHat evAt
  rw [prevAt_congr lam u Z Z hq hq' n (fun i hi => h i (by omega)) (fun _ _ => rfl), h n le_rfl]

/-! ## Efficiency -/

/-- The data of the efficiency of `Eval`. -/
lemma evR_PS (G : Good F V P a Pc) {Bc : ℕ → ℕ} (hBc : PolyBound Bc)
    (hbc : ∀ lam j, j < V.rounds lam → boolBlockSize [Cm lam j, Ca lam j] ≤ Bc lam)
    {I : Type} {D : I → Dom} {z : I → ℕ} (lam l : I → ℕ) (hlam : PB z lam)
    (hl : ∀ i, l i < V.rounds (lam i))
    {u ze hq prev : ∀ i, (D i).α → Bits} (hn : PB z (fun i => (D i).n))
    (h1 : PS D z u) (h2 : PS D z ze) (h3 : PS D z hq) (h4 : PS D z prev) :
    PS D z (fun i x => pack (evR F V P a Pc Cm Ca (lam i) (l i) (u i x) (ze i x) (hq i x)
      (prev i x))) := by
  obtain ⟨_, ⟨s, hs, hev⟩, _⟩ := G.F_valid
  have hpk : PS D z (fun i x => (unpack (hq i x)).getD 0 []) :=
    PS.item hn h3 (k := fun _ => 0) (PB.const z 0)
  have hc1 : PS D z (fun i x => (unpack (hq i x)).getD 1 []) :=
    PS.item hn h3 (k := fun _ => 1) (PB.const z 1)
  have hc2 : PS D z (fun i x => (unpack (hq i x)).getD 2 []) :=
    PS.item hn h3 (k := fun _ => 2) (PB.const z 2)
  have hin := PS.ite (PBl.const (D := D) (z := z) (fun i => decide (l i = 0))) h1 h4
  have henc := enc_PS F.toEncScheme G.F_valid.1 hlam hpk hin
    (PS.take h2 (fun i => F.encCoins (lam i) (xl V P a Pc (lam i) (l i))))
  have hcts := PS.append (PS.append (PS.packOne hc1)
    (PS.ite (PBl.const (D := D) (z := z) (fun i => decide (l i = 0))) PS.nil (PS.packOne hc2)))
    (PS.packOne henc)
  have hrv := PS.drop h2 (fun i => F.encCoins (lam i) (xl V P a Pc (lam i) (l i)))
  have hall := PS.append (PS.append (PS.packOne hpk) (PS.packOne hcts)) (PS.packOne hrv)
  have pbc : PB z (fun i => boolBlockSize (Cs Cm Ca (lam i) (l i))) :=
    pb_of_poly hlam hBc fun i => hbc _ _ (hl i)
  have hcall := PS.callPoly hall (fun i x => pack (F.eval (lam i) ((unpack x).headD [])
      (Cs Cm Ca (lam i) (l i)) (unpack ((unpack x).getD 1 [])) ((unpack x).getD 2 [])))
    hs (PB.add hlam pbc) (fun i m => (hev (lam i) (Cs Cm Ca (lam i) (l i)) m).2)
  refine hcall.congr fun i x => ?_
  have e : ∀ p c r : Bits, TightPQRepetition.Main.packOne p ++ TightPQRepetition.Main.packOne c ++
      TightPQRepetition.Main.packOne r = pack [p, c, r] := by intro p c r; simp [pack]
  have ec : TightPQRepetition.Main.packOne ((unpack (hq i x)).getD 1 []) ++
        (if decide (l i = 0) = true then [] else
          TightPQRepetition.Main.packOne ((unpack (hq i x)).getD 2 [])) ++
        TightPQRepetition.Main.packOne (F.enc (lam i) ((unpack (hq i x)).getD 0 [])
          (if decide (l i = 0) = true then u i x else prev i x)
          ((ze i x).take (F.encCoins (lam i) (xl V P a Pc (lam i) (l i))))) =
      pack (ctsR F V P a Pc (lam i) (l i) (u i x) (ze i x) (hq i x) (prev i x)) := by
    unfold ctsR
    by_cases h0 : l i = 0 <;> simp [h0, pack]
  simp only [e, ec, L37.unpack_pack, List.headD_cons, List.getD_cons_zero,
    List.getD_cons_succ]
  rfl

lemma phat_PS (G : Good F V P a Pc) (hlen : ∀ lam j, j < V.rounds lam →
      (Cm lam j).length = Nm V P lam j ∧ (Ca lam j).length = a lam j)
    {Bc : ℕ → ℕ} (hBc : PolyBound Bc)
    (hbc : ∀ lam j, j < V.rounds lam → boolBlockSize [Cm lam j, Ca lam j] ≤ Bc lam) :
    PS (I := {i : Ix // i.j < V.rounds i.lam}) (fun i => Dom.str i.1.n) (fun i => i.1.z)
      (fun i x => (phat F V P a Pc Cm Ca i.1.lam).toVerifier i.1.j x.1) := by
  obtain ⟨B, hB, hb⟩ := bounds G
  set J := {i : Ix // i.j < V.rounds i.lam}
  let z : J → ℕ := fun i => i.1.z
  let D : J → Dom := fun i => Dom.str i.1.n
  have hlam : PB z (fun i => i.1.lam) := PB.comp pb_lam (fun i : J => i.1)
  have hj : PB z (fun i => i.1.j) := PB.comp pb_j (fun i : J => i.1)
  have hn : PB z (fun i => (D i).n) := PB.comp pb_n (fun i : J => i.1)
  have hv : PS D z (fun _ x => x.1) := PS.input (z := z) (n := fun i => i.1.n)
    (PB.comp pb_n (fun i : J => i.1))
  have htape := PS.headD hv
  have hu : PS D z (fun i x => ((unpack x.1).headD []).take (tau P i.1.lam)) :=
    PS.take htape (fun i => tau P i.1.lam)
  have hZ : PS D z (fun i x => ((unpack x.1).headD []).drop (tau P i.1.lam)) :=
    PS.drop htape (fun i => tau P i.1.lam)
  have pW : PB z (fun i => 2 * B i.1.lam + 1) :=
    PB.add (PB.mul (PB.const z 2) (pb_of_poly hlam hB fun _ => le_rfl)) (PB.const z 1)
  -- the memory ciphertexts
  have hprev : PS D z (fun i x => prevAt F V P a Pc Cm Ca i.1.lam
      (((unpack x.1).headD []).take (tau P i.1.lam))
      (((unpack x.1).headD []).drop (tau P i.1.lam))
      (fun t => (unpack x.1).getD (2 * t + 1) []) i.1.j) := by
    refine PS.iterate hn (T := fun i => i.1.j) (W := fun i => 2 * B i.1.lam + 1) hj pW
      (fun i l x => prevAt F V P a Pc Cm Ca i.1.lam
        (((unpack x.1).headD []).take (tau P i.1.lam))
        (((unpack x.1).headD []).drop (tau P i.1.lam))
        (fun t => (unpack x.1).getD (2 * t + 1) []) l)
      (fun i l x v => padm V P a Pc i.1.lam l
        ((evR F V P a Pc Cm Ca i.1.lam l (((unpack x.1).headD []).take (tau P i.1.lam))
          (zb F V P a Pc Cm Ca i.1.lam l (((unpack x.1).headD []).drop (tau P i.1.lam)))
          ((unpack x.1).getD (2 * l + 1) []) v).getD 0 []))
      PS.nil (fun i l x hl => ?_) ?_ (fun i l x _ => rfl)
    · cases l with
      | zero => simp [prevAt]
      | succ l =>
        unfold prevAt padm
        rw [length_padTo]
        have := (hb i.1.lam l (lt_of_lt_of_le (Nat.lt_of_succ_le hl) (le_of_lt i.2))).2.2.2.1
        omega
    · let g : (Σ i : J, Fin i.1.j) → J := fun x => x.1
      let D' : (Σ i : J, Fin i.1.j) → Dom := fun x => (D x.1).ext (2 * B x.1.1.lam + 1)
      let z' : (Σ i : J, Fin i.1.j) → ℕ := fun x => z x.1
      have hlam' : PB z' (fun x => x.1.1.lam) := PB.comp hlam g
      have hl' : ∀ x : (Σ i : J, Fin i.1.j), x.2.val < V.rounds x.1.1.lam :=
        fun x => lt_trans x.2.2 x.1.2
      have hidx : PB z' (fun x => x.2.val) := by
        obtain ⟨c, d, k⟩ := hj
        exact ⟨c, d, fun x => le_trans (le_of_lt x.2.2) (k x.1)⟩
      have hn' : PB z' (fun x => (D x.1).n) := PB.comp hn g
      have hnext : PB z' (fun x => (D' x).n) :=
        PB.add hn' (PB.mul (PB.const z' 2) (PB.comp pW g))
      have lift : ∀ f : ∀ i : J, (D i).α → Bits, PS D z f →
          PS D' z' (fun x p => f x.1 p.1) := fun f hf =>
        PS.ext (D := fun x : Σ i : J, Fin i.1.j => D x.1) (z := z') (f := fun x => f x.1)
          (PS.reindex hf g) hn' (fun x => x) (fun x => 2 * B x.1.1.lam + 1)
      have hstate : PS D' z' (fun _ p => p.2.val) :=
        PS.state (fun x : Σ i : J, Fin i.1.j => 2 * B x.1.1.lam + 1) (PB.comp pW g)
          (fun x => D x.1)
      have htape' := lift _ htape
      have hZ' := lift _ hZ
      have hzb : PS D' z' (fun x p => zb F V P a Pc Cm Ca x.1.1.lam x.2.val
          (((unpack p.1.1).headD []).drop (tau P x.1.1.lam))) :=
        PS.take (PS.drop hZ' (fun x => zoff F V P a Pc Cm Ca x.1.1.lam x.2.val))
          (fun x => zl F V P a Pc Cm Ca x.1.1.lam x.2.val)
      have hit : PS (fun x : Σ i : J, Fin i.1.j => D x.1) z'
          (fun x y => (unpack y.1).getD (2 * x.2.val + 1) []) :=
        PS.item (D := fun x : Σ i : J, Fin i.1.j => D x.1) hn'
          (f := fun _ y => y.1) (PS.reindex hv g)
          (k := fun x => 2 * x.2.val + 1) (PB.add (PB.mul (PB.const z' 2) hidx) (PB.const z' 1))
      have hit' : PS D' z' (fun x p => (unpack p.1.1).getD (2 * x.2.val + 1) []) :=
        PS.ext (D := fun x : Σ i : J, Fin i.1.j => D x.1) (z := z')
          (f := fun x y => (unpack y.1).getD (2 * x.2.val + 1) []) hit hn' (fun x => x)
          (fun x => 2 * B x.1.1.lam + 1)
      have hev := evR_PS (Cm := Cm) (Ca := Ca) G hBc hbc (D := D') (z := z')
        (fun x => x.1.1.lam) (fun x => x.2.val) hlam' hl' hnext
        (PS.take htape' (fun x => tau P x.1.1.lam)) hzb hit' hstate
      have h0 := PS.item hnext hev (k := fun _ => 0) (PB.const z' 0)
      have pK : PB z' (fun x => 2 * Km V P a Pc x.1.1.lam x.2.val + 1) :=
        PB.add (PB.mul (PB.const z' 2) (pb_of_poly hlam' hB fun x =>
          (hb _ _ (hl' x)).2.2.2.1)) (PB.const z' 1)
      refine (ps_padTo pK (PS.packOne h0)).congr fun x p => ?_
      unfold padm
      rw [L37.unpack_pack]
  have hzb : PS D z (fun i x => zb F V P a Pc Cm Ca i.1.lam i.1.j
      (((unpack x.1).headD []).drop (tau P i.1.lam))) :=
    PS.take (PS.drop hZ (fun i => zoff F V P a Pc Cm Ca i.1.lam i.1.j))
      (fun i => zl F V P a Pc Cm Ca i.1.lam i.1.j)
  have hit : PS D z (fun i x => (unpack x.1).getD (2 * i.1.j + 1) []) :=
    PS.item hn hv (k := fun i => 2 * i.1.j + 1)
      (PB.add (PB.mul (PB.const z 2) hj) (PB.const z 1))
  have hev := evR_PS (Cm := Cm) (Ca := Ca) G hBc hbc (D := D) (z := z)
    (fun i => i.1.lam) (fun i => i.1.j) hlam (fun i => i.2) hn hu hzb hit hprev
  have h1 := PS.item hn hev (k := fun _ => 1) (PB.const z 1)
  refine h1.congr fun i x => ?_
  rw [L37.unpack_pack]
  show (if i.1.j < V.rounds i.1.lam then _ else _) = _
  rw [if_pos i.2]
  rfl

lemma computed_nil (n s : ℕ) (hs : 1 ≤ s) : ComputedBySize (fun _ => []) n s := by
  refine ⟨1, fun _ => ⟨0, []⟩, hs, by simp [MIPRE.SAT.Circuit.size], fun x _ => ?_⟩
  refine ⟨by simp [TightPQRepetition.Main.packOne], fun i => ?_⟩
  have : i = 0 := Subsingleton.elim _ _
  subst this
  rfl

lemma phat_qpt (G : Good F V P a Pc) (hlen : ∀ lam j, j < V.rounds lam →
      (Cm lam j).length = Nm V P lam j ∧ (Ca lam j).length = a lam j)
    {Bc : ℕ → ℕ} (hBc : PolyBound Bc)
    (hbc : ∀ lam j, j < V.rounds lam → boolBlockSize [Cm lam j, Ca lam j] ≤ Bc lam)
    (Z : ℕ → ℕ) (hZ : PolyBound Z)
    (hZb : ∀ lam, zoff F V P a Pc Cm Ca lam (V.rounds lam) ≤ Z lam) :
    IsQPT (phat F V P a Pc Cm Ca) := by
  obtain ⟨B, hB, hb⟩ := bounds G
  have hps := phat_PS (Cm := Cm) (Ca := Ca) G hlen hBc hbc
  obtain ⟨hval, ⟨Sz, hSz⟩, _⟩ := G.P_qpt
  have htau : ∀ lam, (P lam).n + tau P lam ≤ Sz.eval lam := by
    intro lam
    refine le_trans ?_ (hSz lam)
    show (P lam).n + (P lam).tape ≤ (P lam).size
    unfold Strategy.size
    omega
  refine ⟨fun lam => ⟨(hval lam).1, fun _ hs => (List.not_mem_nil hs).elim⟩, ?_, ?_, ?_, ?_⟩
  · obtain ⟨Q, hQ⟩ := polyBound_add (polyBound_eval Sz) hZ
    refine ⟨Q, fun lam => le_trans ?_ (hQ lam)⟩
    have := hZb lam
    have := htau lam
    simp only [Strategy.size, phat, List.length_nil, List.map_nil, List.sum_nil]
    omega
  · exact ⟨fun _ => 1, polyBound_const 1, fun lam j n => computed_nil n 1 le_rfl⟩
  · obtain ⟨S, ⟨c, d, hS⟩, k⟩ := computed_of_PS
      (z := fun i : {i : Ix // i.j < V.rounds i.lam} => i.1.z) (n := fun i => i.1.n)
      (f := fun i x => (phat F V P a Pc Cm Ca i.1.lam).toVerifier i.1.j x) hps
    refine ⟨fun w => c * (w + 1) ^ d + 1, polyBound_add (polyBound_pow_succ c d)
      (polyBound_const 1), fun lam j n => ?_⟩
    by_cases hj : j < V.rounds lam
    · exact computedBySize_mono (k ⟨⟨lam, j, n⟩, hj⟩)
        (le_trans (hS ⟨⟨lam, j, n⟩, hj⟩) (Nat.le_succ _))
    · have e : (fun v => (phat F V P a Pc Cm Ca lam).toVerifier j v) = fun _ => [] := by
        funext v
        exact if_neg hj
      show ComputedBySize (fun v => (phat F V P a Pc Cm Ca lam).toVerifier j v) n _
      rw [e]
      exact computed_nil n _ (Nat.le_add_left 1 _)
  · refine ⟨B, hB, fun lam j v => ⟨by simp [phat], ?_⟩⟩
    show (if j < V.rounds lam then _ else _ : Bits).length ≤ B lam
    split
    · rename_i hj
      unfold ansHat evAt evR
      rw [List.getD_eq_getElem?_getD]
      refine le_trans ?_ (hb lam j hj).2.2.2.1
      cases h : (F.eval lam _ (Cs Cm Ca lam j) _ _)[1]? with
      | none => simp
      | some ct =>
        have := G.compact _ _ _ _ _ ct (List.mem_of_getElem? h)
        refine le_trans this (le_of_eq ?_)
        unfold Km Cs
        simp [(hlen lam j hj).1, (hlen lam j hj).2]
    · simp

/-! ## The two runs -/

/-- The run of a prover with no core outcomes. -/
lemma run_succ_nil (S : Strategy) (q : ℕ → List Bits → Bits) (u : Bits) (n : ℕ) :
    S.run q u (List.replicate (n + 1) []) =
      S.runStep q u (S.run q u (List.replicate n [])) [] := by
  rw [List.replicate_succ', run_append]

/-- The acceptance probability of a classical prover. -/
lemma accept_classical (S : Strategy) (hS : S.Valid) (hc : S.IsClassical) (W : Verifier)
    (lam : ℕ) :
    S.acceptProb W lam = avgCoins (W.coins lam) fun r => avgCoins S.tape fun u =>
      if W.verdict lam r (transcriptOf
        (S.run (W.query lam r) u (List.replicate (W.rounds lam) []))) = true then 1 else 0 := by
  rw [accept_eq_sum]
  refine congrArg (avgCoins _) (funext fun r => congrArg (avgCoins _) (funext fun u => ?_))
  have h0 : ∀ j, S.outLen j = 0 := by
    intro j
    unfold Strategy.outLen
    rcases h : (S.stepAt j).outW with _ | ⟨x, l⟩
    · rfl
    · exact absurd x.2 (by unfold Strategy.IsClassical at hc; omega)
  have huniq : Subsingleton (S.Outcomes (W.rounds lam)) := by
    refine ⟨fun f g => funext fun j => funext fun x => ?_⟩
    exact absurd x.2 (by have := h0 j; omega)
  have f0 : S.Outcomes (W.rounds lam) := fun _ _ => false
  have hl : S.outcomeList f0 = List.replicate (W.rounds lam) [] := by
    refine List.ext_getElem (by simp [Strategy.outcomeList]) fun j h1 h2 => ?_
    simp only [Strategy.outcomeList, List.getElem_ofFn, List.getElem_replicate]
    exact List.length_eq_zero_iff.1 (by rw [toBits_length]; exact h0 _)
  have hw := sum_run S hS (W.query lam r) u (W.rounds lam)
  have : (Finset.univ : Finset (S.Outcomes (W.rounds lam))) = {f0} := by
    ext f
    simp [huniq.elim f f0]
  rw [this, Finset.sum_singleton, hl] at hw
  rw [this, Finset.sum_singleton, hl, hw]

variable (V P) in
/-- The answers of the honest prover. -/
def pa (lam : ℕ) (rq u : Bits) : ℕ → List Bits
  | 0 => []
  | n + 1 => pa lam rq u n ++ [(P lam).toVerifier n (pack (controllerView u
      ((List.range (n + 1)).map fun t => (V.query lam rq t ((pa lam rq u n).take t), []))))]

lemma length_pa (lam : ℕ) (rq u : Bits) (n : ℕ) : (pa V P lam rq u n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pa, ih]

lemma take_pa (lam : ℕ) (rq u : Bits) (n t : ℕ) (h : t ≤ n) :
    (pa V P lam rq u n).take t = pa V P lam rq u t := by
  induction n with
  | zero =>
    have : t = 0 := by omega
    subst this; rfl
  | succ n ih =>
    rcases Nat.lt_or_ge t (n + 1) with h' | h'
    · have e : pa V P lam rq u (n + 1) = pa V P lam rq u n ++ [_] := rfl
      rw [e, List.take_append_of_le_length (by rw [length_pa]; omega), ih (by omega)]
    · have : t = n + 1 := by omega
      subst this
      exact List.take_of_length_le (le_of_eq (length_pa _ _ _ _))

variable (V P) in
def qa (lam : ℕ) (rq u : Bits) (t : ℕ) : Bits := V.query lam rq t (pa V P lam rq u t)

lemma pa_succ (lam : ℕ) (rq u : Bits) (n : ℕ) :
    pa V P lam rq u (n + 1) = pa V P lam rq u n ++ [(P lam).toVerifier n (pack (controllerView u
      ((List.range (n + 1)).map fun t => (qa V P lam rq u t, []))))] := by
  have e : ((List.range (n + 1)).map fun t =>
        (V.query lam rq t ((pa V P lam rq u n).take t), ([] : Bits))) =
      (List.range (n + 1)).map fun t => (qa V P lam rq u t, []) := by
    refine List.map_congr_left fun t ht => ?_
    have := List.mem_range.1 ht
    rw [take_pa _ _ _ _ _ (by omega)]
    rfl
  rw [← e]
  rfl

lemma run_P (lam : ℕ) (rq u : Bits) (n : ℕ) :
    ((P lam).run (V.query lam rq) u (List.replicate n [])).hist =
        (List.range n).map (fun t => (qa V P lam rq u t, [])) ∧
      ((P lam).run (V.query lam rq) u (List.replicate n [])).answers = pa V P lam rq u n := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    rw [run_succ_nil]
    have hl : ((P lam).run (V.query lam rq) u (List.replicate n [])).hist.length = n := by
      rw [h1]; simp
    have hh : ((P lam).run (V.query lam rq) u (List.replicate n [])).hist ++
        [(qa V P lam rq u n, [])] = (List.range (n + 1)).map (fun t => (qa V P lam rq u t, [])) := by
      rw [h1, List.range_succ, List.map_append]
      rfl
    unfold Strategy.runStep
    simp only [hl, h2]
    refine ⟨hh, ?_⟩
    rw [pa_succ]
    congr 3
    change pack (controllerView u (_ ++ [(qa V P lam rq u n, [])])) = _
    rw [hh]

variable (F V P a Pc Cm Ca) in
/-- The decrypted answers of `P̂`. -/
noncomputable def dA (lam : ℕ) (rq blocks u Z : Bits) : ℕ → List Bits
  | 0 => []
  | n + 1 => dA lam rq blocks u Z n ++ [F.dec lam (skB F.toEncScheme V lam blocks n)
      (ansHat F V P a Pc Cm Ca lam u Z (fun t => msgOf F.toEncScheme V lam blocks t
        (V.query lam rq t ((dA lam rq blocks u Z n).take t))) n)]

lemma length_dA (lam : ℕ) (rq blocks u Z : Bits) (n : ℕ) :
    (dA F V P a Pc Cm Ca lam rq blocks u Z n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [dA, ih]

lemma take_dA (lam : ℕ) (rq blocks u Z : Bits) (n t : ℕ) (h : t ≤ n) :
    (dA F V P a Pc Cm Ca lam rq blocks u Z n).take t =
      dA F V P a Pc Cm Ca lam rq blocks u Z t := by
  induction n with
  | zero =>
    have : t = 0 := by omega
    subst this; rfl
  | succ n ih =>
    rcases Nat.lt_or_ge t (n + 1) with h' | h'
    · have e : dA F V P a Pc Cm Ca lam rq blocks u Z (n + 1) =
          dA F V P a Pc Cm Ca lam rq blocks u Z n ++ [_] := rfl
      rw [e, List.take_append_of_le_length (by rw [length_dA]; omega), ih (by omega)]
    · have : t = n + 1 := by omega
      subst this
      exact List.take_of_length_le (le_of_eq (length_dA _ _ _ _ _ _))

variable (F V P a Pc Cm Ca) in
noncomputable def hqF (lam : ℕ) (rq blocks u Z : Bits) (t : ℕ) : Bits :=
  msgOf F.toEncScheme V lam blocks t
    (V.query lam rq t (dA F V P a Pc Cm Ca lam rq blocks u Z t))

lemma dA_succ (lam : ℕ) (rq blocks u Z : Bits) (n : ℕ) :
    dA F V P a Pc Cm Ca lam rq blocks u Z (n + 1) = dA F V P a Pc Cm Ca lam rq blocks u Z n ++
      [F.dec lam (skB F.toEncScheme V lam blocks n)
        (ansHat F V P a Pc Cm Ca lam u Z (hqF F V P a Pc Cm Ca lam rq blocks u Z) n)] := by
  have e := ansHat_congr (F := F) (V := V) (P := P) (a := a) (Pc := Pc) (Cm := Cm) (Ca := Ca)
    lam u Z (fun t => msgOf F.toEncScheme V lam blocks t
        (V.query lam rq t ((dA F V P a Pc Cm Ca lam rq blocks u Z n).take t)))
    (hqF F V P a Pc Cm Ca lam rq blocks u Z) n (fun t ht => by
      unfold hqF
      rw [take_dA _ _ _ _ _ _ _ ht])
  rw [← e]
  rfl

lemma run_hat (lam : ℕ) (rq blocks u Z : Bits) (hrq : rq.length = V.coins lam)
    (hu : u.length = tau P lam) (n : ℕ) (hn : n ≤ V.rounds lam) :
    ((phat F V P a Pc Cm Ca lam).run ((hatV F.toEncScheme V).query lam (rq ++ blocks)) (u ++ Z)
          (List.replicate n [])).hist =
        (List.range n).map (fun t => (hqF F V P a Pc Cm Ca lam rq blocks u Z t, [])) ∧
      ((phat F V P a Pc Cm Ca lam).run ((hatV F.toEncScheme V).query lam (rq ++ blocks)) (u ++ Z)
          (List.replicate n [])).answers =
        (List.range n).map (ansHat F V P a Pc Cm Ca lam u Z
          (hqF F V P a Pc Cm Ca lam rq blocks u Z)) ∧
      decList F.toEncScheme V lam blocks ((List.range n).map (ansHat F V P a Pc Cm Ca lam u Z
          (hqF F V P a Pc Cm Ca lam rq blocks u Z))) = dA F V P a Pc Cm Ca lam rq blocks u Z n := by
  induction n with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := ih (by omega)
    set hq := hqF F V P a Pc Cm Ca lam rq blocks u Z with hhq
    have hdec : decList F.toEncScheme V lam blocks
          ((List.range (n + 1)).map (ansHat F V P a Pc Cm Ca lam u Z hq)) =
        dA F V P a Pc Cm Ca lam rq blocks u Z (n + 1) := by
      rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, decList_append, h3,
        dA_succ, ← hhq]
      simp
    rw [run_succ_nil]
    set st := (phat F V P a Pc Cm Ca lam).run ((hatV F.toEncScheme V).query lam (rq ++ blocks))
      (u ++ Z) (List.replicate n []) with hst
    have hl : st.hist.length = n := by rw [h1]; simp
    have hquery : (hatV F.toEncScheme V).query lam (rq ++ blocks) n st.answers = hq n := by
      rw [hatV_query F.toEncScheme V lam rq blocks hrq, h2, h3]
      rfl
    have hh : st.hist ++ [(hq n, [])] = (List.range (n + 1)).map (fun t => (hq t, [])) := by
      rw [h1, List.range_succ, List.map_append]
      rfl
    have hver : (phat F V P a Pc Cm Ca lam).toVerifier n
          (pack (controllerView (u ++ Z) (st.hist ++ [(hq n, [])]))) =
        ansHat F V P a Pc Cm Ca lam u Z hq n := by
      rw [hh]
      show (if n < V.rounds lam then _ else _) = _
      rw [if_pos (by omega)]
      rw [L37.unpack_pack]
      have e1 : (controllerView (u ++ Z) ((List.range (n + 1)).map fun t => (hq t, []))).headD [] =
          u ++ Z := rfl
      rw [e1, List.take_left' hu, List.drop_left' hu]
      refine ansHat_congr lam u Z _ _ n fun i hi => ?_
      have key : ∀ (l : List (Bits × Bits)) (i : ℕ) (w : Bits), i < l.length →
          (controllerView w l).getD (2 * i + 1) [] = (l.getD i ([], [])).1 := by
        intro l
        induction l with
        | nil => intro i w h; simp at h
        | cons p l ih =>
          intro i w h
          cases i with
          | zero => simp [controllerView, flattenPairs]
          | succ i =>
            have := ih i p.2 (by simpa using h)
            have e : controllerView w (p :: l) = w :: p.1 :: controllerView p.2 l := by
              simp [controllerView, flattenPairs]
            rw [e, show 2 * (i + 1) + 1 = 2 * i + 1 + 1 + 1 by ring, List.getD_cons_succ,
              List.getD_cons_succ, this, List.getD_cons_succ]
      rw [key _ _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega)]
      simp
    unfold Strategy.runStep
    simp only [hl, hquery]
    refine ⟨hh, ?_, hdec⟩
    rw [hver, h2]
    simp [List.range_succ]

/-! ## Failures of evaluation -/

variable (F) in
/-- The probability that evaluation fails, as in the definition of correctness. -/
noncomputable def corrErr (lam : ℕ) (C : List BoolMap) (x : List Bits) : ℝ :=
  avgCoins (F.genCoins lam) fun rg =>
    avgCoins ((x.map fun m => F.encCoins lam m.length).sum) fun re =>
      avgCoins (F.evalCoins lam (boolBlockSize C)) fun rv =>
        let pk := (F.gen lam rg).1
        let sk := (F.gen lam rg).2
        let cts := x.zipIdx.map fun p =>
          F.enc lam pk p.1
            ((re.drop ((x.take p.2).map fun m => F.encCoins lam m.length).sum).take
              (F.encCoins lam p.1.length))
        let outs := F.eval lam pk C cts rv
        open Classical in
        if outs.map (F.dec lam sk) =
            C.map (fun Ci => boolMapEval Ci x.flatten) then 0 else 1

lemma corr (hF : F.IsCorrect) (C : ℕ → List BoolMap) (x : ℕ → List Bits)
    (h1 : PolyBound (fun lam => boolBlockSize (C lam)))
    (h2 : PolyBound (fun lam => (x lam).length + ((x lam).map List.length).sum)) :
    Negligible fun lam => corrErr F lam (C lam) (x lam) := hF C x h1 h2

variable (F V P a Pc) in
/-- Splitting the concatenated plaintext of round `j`. -/
def mkx (lam j : ℕ) (y : Bits) : List Bits :=
  if j = 0 then [y.take (V.qLen lam j), y.drop (V.qLen lam j)]
  else [y.take (V.qLen lam j), (y.drop (V.qLen lam j)).take (F.skLen lam),
    y.drop (V.qLen lam j + F.skLen lam)]

lemma worst (G : Good F V P a Pc) {Bc : ℕ → ℕ} (hBc : PolyBound Bc)
    (hbc : ∀ lam j, j < V.rounds lam → boolBlockSize [Cm lam j, Ca lam j] ≤ Bc lam) :
    ∃ μ : ℕ → ℝ, Negligible μ ∧ ∀ lam j, j < V.rounds lam →
      ∀ y : Bits, y.length = nin F V P a Pc lam j →
        corrErr F lam (Cs Cm Ca lam j) (mkx F V lam j y) ≤ μ lam := by
  obtain ⟨B, hB, hb⟩ := bounds G
  have hcor : F.IsCorrect := G.F_valid.2.2.1
  have hex : ∀ lam, ∃ (C : List BoolMap) (x : List Bits), boolBlockSize C ≤ Bc lam ∧
      x.length + (x.map List.length).sum ≤ 5 * B lam + 4 ∧
      ∀ j, j < V.rounds lam → ∀ y : Bits, y.length = nin F V P a Pc lam j →
        corrErr F lam (Cs Cm Ca lam j) (mkx F V lam j y) ≤ corrErr F lam C x := by
    intro lam
    by_cases h0 : V.rounds lam = 0
    · refine ⟨[], [], by simp [boolBlockSize, boolMapSize], by simp, fun j hj => by omega⟩
    let S : Finset (Σ j : ℕ, Qubits (nin F V P a Pc lam j)) :=
      (Finset.range (V.rounds lam)).sigma fun _ => Finset.univ
    have hS : S.Nonempty := ⟨⟨0, fun _ => false⟩, Finset.mem_sigma.2
      ⟨Finset.mem_range.2 (Nat.pos_of_ne_zero h0), Finset.mem_univ _⟩⟩
    obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image S
      (fun p => corrErr F lam (Cs Cm Ca lam p.1) (mkx F V lam p.1 (toBits p.2))) hS
    have hpj : p.1 < V.rounds lam := Finset.mem_range.1 (Finset.mem_sigma.1 hp).1
    refine ⟨Cs Cm Ca lam p.1, mkx F V lam p.1 (toBits p.2), hbc _ _ hpj, ?_, fun j hj y hy => ?_⟩
    · have hn : nin F V P a Pc lam p.1 ≤ 5 * B lam + 1 := by
        have h := hb lam p.1 hpj
        unfold nin xl
        by_cases h0 : p.1 = 0
        · rw [if_pos h0, if_pos h0]; omega
        · rw [if_neg h0, if_neg h0]
          have := (hb lam (p.1 - 1) (by omega)).2.2.2.1
          omega
      have hlen : (toBits p.2).length = nin F V P a Pc lam p.1 := toBits_length _
      unfold mkx
      split
      · simp [hlen]; omega
      · simp [hlen]; omega
    · have hmem : (⟨j, fun i => y.getD i.val false⟩ :
          Σ j : ℕ, Qubits (nin F V P a Pc lam j)) ∈ S :=
        Finset.mem_sigma.2 ⟨Finset.mem_range.2 hj, Finset.mem_univ _⟩
      have := hmax _ hmem
      have e : toBits (fun i : Fin (nin F V P a Pc lam j) => y.getD i.val false) = y :=
        ofFn_getD y _ hy
      simp only [e] at this
      exact this
  choose C x h1 h2 h3 using hex
  refine ⟨fun lam => corrErr F lam (C lam) (x lam), corr hcor C x ?_ ?_, h3⟩
  · obtain ⟨Q, hQ⟩ := hBc
    exact ⟨Q, fun n => (h1 n).trans (hQ n)⟩
  · obtain ⟨Q, hQ⟩ := polyBound_add (polyBound_mul (polyBound_const 5) hB) (polyBound_const 4)
    exact ⟨Q, fun n => (h2 n).trans (hQ n)⟩

variable (F V P a Pc Cm Ca) in
/-- The plaintexts of round `j` in the run. -/
noncomputable def xin (lam : ℕ) (rq blocks u Z : Bits) (j : ℕ) : List Bits :=
  [V.query lam rq j (dA F V P a Pc Cm Ca lam rq blocks u Z j)] ++
    (if j = 0 then [] else [skB F.toEncScheme V lam blocks (j - 1)]) ++
    [if j = 0 then u else prevAt F V P a Pc Cm Ca lam u Z (hqF F V P a Pc Cm Ca lam rq blocks u Z) j]

variable (F V P a Pc Cm Ca) in
def Bad (lam : ℕ) (rq blocks u Z : Bits) (j : ℕ) : Prop :=
  (evAt F V P a Pc Cm Ca lam u Z (hqF F V P a Pc Cm Ca lam rq blocks u Z) j).map
      (F.dec lam (skB F.toEncScheme V lam blocks j)) ≠
    (Cs Cm Ca lam j).map fun C => boolMapEval C
      (xin F V P a Pc Cm Ca lam rq blocks u Z j).flatten

lemma length_prevAt (lam : ℕ) (u Z : Bits) (hq : ℕ → Bits) (j : ℕ) (hj : j ≠ 0) :
    (prevAt F V P a Pc Cm Ca lam u Z hq j).length = 2 * Km V P a Pc lam (j - 1) + 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
  unfold prevAt padm
  rw [length_padTo]
  rfl

lemma length_skB (G : Good F V P a Pc) (lam : ℕ) (blocks : Bits) (l : ℕ) :
    (skB F.toEncScheme V lam blocks l).length = F.skLen lam := by
  obtain ⟨_, _, _, _, hgl, _⟩ := G.F_valid.1
  exact (hgl lam _).2

lemma length_query (G : Good F V P a Pc) (lam : ℕ) (r : Bits) (j : ℕ) (as : List Bits) :
    (V.query lam r j as).length = V.qLen lam j := G.V_eff.2.2.2.1 _ _ _ _

/-- The plaintexts have the shape `mkx` of their concatenation. -/
lemma xin_shape (G : Good F V P a Pc) (lam : ℕ) (rq blocks u Z : Bits) (hu : u.length = tau P lam)
    (j : ℕ) :
    (xin F V P a Pc Cm Ca lam rq blocks u Z j).flatten.length = nin F V P a Pc lam j ∧
      mkx F V lam j (xin F V P a Pc Cm Ca lam rq blocks u Z j).flatten =
        xin F V P a Pc Cm Ca lam rq blocks u Z j := by
  have hq := length_query G lam rq j (dA F V P a Pc Cm Ca lam rq blocks u Z j)
  unfold xin nin xl mkx
  by_cases h0 : j = 0
  · simp only [if_pos h0, List.append_nil, List.flatten_append, List.flatten_cons,
      List.flatten_nil, List.length_append, List.cons_append, List.nil_append]
    refine ⟨by rw [hq, hu]; omega, ?_⟩
    rw [List.take_left' hq, List.drop_left' hq]
  · have hs := length_skB G lam blocks (j - 1)
    have hp := length_prevAt (F := F) (V := V) (P := P) (a := a) (Pc := Pc) (Cm := Cm) (Ca := Ca)
      lam u Z (hqF F V P a Pc Cm Ca lam rq blocks u Z) j h0
    simp only [if_neg h0, List.flatten_append, List.flatten_cons, List.flatten_nil,
      List.append_nil, List.length_append, List.cons_append, List.nil_append]
    refine ⟨by rw [hq, hs, hp]; omega, ?_⟩
    have h2 : V.qLen lam j + F.skLen lam =
        (V.query lam rq j (dA F V P a Pc Cm Ca lam rq blocks u Z j) ++
          skB F.toEncScheme V lam blocks (j - 1)).length := by
      rw [List.length_append, hq, hs]
    rw [List.take_left' hq, List.drop_left' hq, List.take_left' hs, h2, ← List.append_assoc,
      List.drop_left]

/-- If no evaluation fails, the decrypted answers are those of the honest prover. -/
lemma no_bad (G : Good F V P a Pc) (hlen : ∀ lam j, j < V.rounds lam →
      (Cm lam j).length = Nm V P lam j ∧ (Ca lam j).length = a lam j)
    (hev : ∀ lam j, j < V.rounds lam → ∀ x : Bits, x.length = nin F V P a Pc lam j →
      boolMapEval (Cm lam j) x = memF F V P lam j x ∧
      boolMapEval (Ca lam j) x = ansF F V P a lam j x)
    (lam : ℕ) (rq blocks u Z : Bits) (hu : u.length = tau P lam)
    (hgood : ∀ j < V.rounds lam, ¬ Bad F V P a Pc Cm Ca lam rq blocks u Z j) :
    dA F V P a Pc Cm Ca lam rq blocks u Z (V.rounds lam) = pa V P lam rq u (V.rounds lam) := by
  let q := qa V P lam rq u
  let mem : ℕ → Bits := fun j => u ++ (List.range (j + 1)).flatMap q
  have hql : ∀ t, (q t).length = V.qLen lam t := fun t => length_query G _ _ _ _
  have hfl : ∀ m, ((List.range m).flatMap q).length = Qs V lam m := by
    intro m
    unfold Qs
    rw [List.length_flatMap]
    exact congrArg List.sum (List.map_congr_left fun t _ => hql t)
  have hmeml : ∀ j, (mem j).length = Nm V P lam j := by
    intro j
    simp only [mem, List.length_append, hfl, hu, Nm]
  have hmem_succ : ∀ j, mem (j + 1) = mem j ++ q (j + 1) := by
    intro j
    simp only [mem]
    rw [List.range_succ, List.flatMap_append, ← List.append_assoc]
    simp
  have hview : ∀ j, viewOf V P lam j (mem j) =
      pack (controllerView u ((List.range (j + 1)).map fun t => (q t, []))) := by
    intro j
    unfold viewOf
    have h1 : (mem j).take (tau P lam) = u := List.take_left' hu
    rw [h1]
    congr 2
    refine List.map_congr_left fun l hl => ?_
    have hl' := List.mem_range.1 hl
    have : qsl V P lam (mem j) l = q l := by
      unfold qsl
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hl')
      have e : mem j = (u ++ (List.range l).flatMap q) ++
          (q l ++ ((List.range d).map (l.succ + ·)).flatMap q) := by
        simp only [mem]
        rw [hd, List.range_add, List.flatMap_append, List.range_succ, List.flatMap_append]
        simp
      rw [e, List.drop_left' (by rw [List.length_append, hfl, hu]), List.take_left' (hql l)]
    rw [this]
  have main : ∀ n ≤ V.rounds lam,
      dA F V P a Pc Cm Ca lam rq blocks u Z n = pa V P lam rq u n ∧
      (n ≠ 0 → ∃ mc : Bits, mc.length ≤ Km V P a Pc lam (n - 1) ∧
        prevAt F V P a Pc Cm Ca lam u Z (hqF F V P a Pc Cm Ca lam rq blocks u Z) n =
          padm V P a Pc lam (n - 1) mc ∧
        F.dec lam (skB F.toEncScheme V lam blocks (n - 1)) mc = mem (n - 1)) := by
    intro n
    induction n with
    | zero => exact fun _ => ⟨rfl, fun h => absurd rfl h⟩
    | succ n ih =>
      intro hn
      have hnm : n < V.rounds lam := by omega
      obtain ⟨hdA, hprev⟩ := ih (by omega)
      have hb := hgood n hnm
      unfold Bad at hb
      rw [not_not] at hb
      set outs := evAt F V P a Pc Cm Ca lam u Z (hqF F V P a Pc Cm Ca lam rq blocks u Z) n with hout
      set X := (xin F V P a Pc Cm Ca lam rq blocks u Z n).flatten with hX
      have hXl : X.length = nin F V P a Pc lam n := (xin_shape G lam rq blocks u Z hu n).1
      have hqn : V.query lam rq n (dA F V P a Pc Cm Ca lam rq blocks u Z n) = q n := by
        rw [hdA]; rfl
      -- the memory computed by the circuit
      have hM : memF F V P lam n X = mem n := by
        unfold memF
        by_cases h0 : n = 0
        · have eX : X = q n ++ u := by
            simp only [hX, xin, hqn, if_pos h0, List.append_nil, List.flatten_append,
              List.flatten_cons, List.flatten_nil]
          rw [if_pos h0, eX, List.drop_left' (hql n), List.take_left' (hql n)]
          have e : u ++ q n = mem n := by
            subst h0
            simp [mem, List.range_succ]
          rw [e]
          exact padTo_of_length _ _ (hmeml n)
        · obtain ⟨mc, hmc, hp, hd⟩ := hprev h0
          have eX : X = q n ++ (skB F.toEncScheme V lam blocks (n - 1) ++
              padm V P a Pc lam (n - 1) mc) := by
            simp only [hX, xin, hqn, if_neg h0, hp, List.flatten_append, List.flatten_cons,
              List.flatten_nil, List.append_nil, List.append_assoc]
          have hs := length_skB G lam blocks (n - 1)
          have e1 : (X.drop (V.qLen lam n)).take (F.skLen lam) =
              skB F.toEncScheme V lam blocks (n - 1) := by
            rw [eX, List.drop_left' (hql n), List.take_left' hs]
          have e2 : headS (X.drop (V.qLen lam n + F.skLen lam)) = mc := by
            rw [eX, ← List.append_assoc, List.drop_left' (by rw [List.length_append, hql, hs])]
            unfold padm
            rw [padTo_eq_append _ _ (by rw [length_packOne]; omega)]
            exact (hasS_packOne mc _).2.1
          have e3 : X.take (V.qLen lam n) = q n := by rw [eX, List.take_left' (hql n)]
          rw [if_neg h0, e1, e2, e3, hd]
          have e4 : padTo (Nm V P lam (n - 1)) (mem (n - 1)) = mem (n - 1) :=
            padTo_of_length _ _ (hmeml _)
          rw [e4]
          have e5 : mem (n - 1) ++ q n = mem n := by
            obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
            exact (hmem_succ k).symm
          rw [e5]
          exact padTo_of_length _ _ (hmeml n)
      have hA : ansF F V P a lam n X =
          (P lam).toVerifier n (pack (controllerView u
            ((List.range (n + 1)).map fun t => (q t, [])))) := by
        unfold ansF
        rw [hM, hview]
        exact padTo_of_length _ _ (G.P_ans lam n _)
      have hCs : (Cs Cm Ca lam n).map (fun C => boolMapEval C X) =
          [mem n, (P lam).toVerifier n (pack (controllerView u
            ((List.range (n + 1)).map fun t => (q t, []))))] := by
        unfold Cs
        rw [List.map_cons, List.map_cons, List.map_nil, (hev lam n hnm X hXl).1,
          (hev lam n hnm X hXl).2, hM, hA]
      rw [hCs] at hb
      -- the two outputs
      have hlen2 : outs.length = 2 := by simpa using congrArg List.length hb
      obtain ⟨c0, c1, he⟩ := List.length_eq_two.1 hlen2
      rw [he] at hb
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hb
      have hans : ansHat F V P a Pc Cm Ca lam u Z (hqF F V P a Pc Cm Ca lam rq blocks u Z) n = c1 := by
        unfold ansHat
        rw [← hout, he]
        rfl
      constructor
      · rw [dA_succ, hans, hb.2, hdA, pa_succ]
      · intro _
        refine ⟨c0, ?_, ?_, by simpa using hb.1⟩
        · have hmem0 : c0 ∈ outs := by rw [he]; simp
          rw [hout] at hmem0
          have := G.compact _ _ _ _ _ c0 hmem0
          refine le_trans this (le_of_eq ?_)
          unfold Km Cs
          simp [(hlen lam n hnm).1, (hlen lam n hnm).2]
        · have : outs.getD 0 [] = c0 := by rw [he]; rfl
          show padm V P a Pc lam n _ = padm V P a Pc lam n c0
          rw [← this, hout]
          rfl
  exact (main _ le_rfl).1

/-! ## Resampling one round -/

lemma zoff_succ (lam j : ℕ) :
    zoff F V P a Pc Cm Ca lam (j + 1) =
      zoff F V P a Pc Cm Ca lam j + zl F V P a Pc Cm Ca lam j := by
  simp [zoff, List.range_succ]

lemma zoff_mono (lam : ℕ) : Monotone (zoff F V P a Pc Cm Ca lam) :=
  monotone_nat_of_le_succ fun n => by rw [zoff_succ]; omega

lemma zb_splice_ne (lam j l : ℕ) (Z w : Bits)
    (hZ : zoff F V P a Pc Cm Ca lam j + w.length ≤ Z.length)
    (hw : w.length = zl F V P a Pc Cm Ca lam j) (hl : l < j) :
    zb F V P a Pc Cm Ca lam l (splice Z (zoff F V P a Pc Cm Ca lam j) w) =
      zb F V P a Pc Cm Ca lam l Z := by
  refine slice_splice_disj Z w _ _ _ hZ (Or.inl ?_)
  rw [← zoff_succ]
  exact zoff_mono lam (Nat.succ_le_of_lt hl)

lemma dA_congr (lam : ℕ) (rq u blocks blocks' Z Z' : Bits) (j : ℕ)
    (hb : ∀ l < j, blockAt F.toEncScheme V lam l blocks' = blockAt F.toEncScheme V lam l blocks)
    (hz : ∀ l < j, zb F V P a Pc Cm Ca lam l Z' = zb F V P a Pc Cm Ca lam l Z) (n : ℕ)
    (hn : n ≤ j) :
    dA F V P a Pc Cm Ca lam rq blocks' u Z' n = dA F V P a Pc Cm Ca lam rq blocks u Z n ∧
    prevAt F V P a Pc Cm Ca lam u Z' (hqF F V P a Pc Cm Ca lam rq blocks' u Z') n =
      prevAt F V P a Pc Cm Ca lam u Z (hqF F V P a Pc Cm Ca lam rq blocks u Z) n := by
  have hsk : ∀ l < j, skB F.toEncScheme V lam blocks' l = skB F.toEncScheme V lam blocks l := by
    intro l hl
    unfold skB
    rw [hb l hl]
  have hmsg : ∀ t < j, ∀ q, msgOf F.toEncScheme V lam blocks' t q =
      msgOf F.toEncScheme V lam blocks t q := by
    intro t ht q
    unfold msgOf
    rw [hb t ht, hsk (t - 1) (by omega)]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => exact ⟨rfl, rfl⟩
    | succ n =>
      have hq : ∀ t ≤ n, hqF F V P a Pc Cm Ca lam rq blocks' u Z' t =
          hqF F V P a Pc Cm Ca lam rq blocks u Z t := by
        intro t ht
        unfold hqF
        rw [(ih t (by omega) (by omega)).1, hmsg t (by omega)]
      have hp : prevAt F V P a Pc Cm Ca lam u Z' (hqF F V P a Pc Cm Ca lam rq blocks' u Z') (n + 1) =
          prevAt F V P a Pc Cm Ca lam u Z (hqF F V P a Pc Cm Ca lam rq blocks u Z) (n + 1) :=
        prevAt_congr lam u Z' Z _ _ _ (fun i hi => hq i (by omega))
          (fun i hi => hz i (by omega))
      refine ⟨?_, hp⟩
      rw [dA_succ, dA_succ, (ih n (by omega) (by omega)).1, hsk n (by omega)]
      congr 3
      unfold ansHat evAt
      rw [hz n (by omega), hq n le_rfl,
        prevAt_congr lam u Z' Z _ _ n (fun i hi => hq i (by omega)) (fun i hi => hz i (by omega))]

open Classical in
/-- Resampling the fresh coins of round `j` gives the correctness experiment. -/
lemma round_eq (G : Good F V P a Pc) (lam : ℕ) (rq u blocks Z : Bits)
    (hu : u.length = tau P lam) (j : ℕ) (hj : j < V.rounds lam)
    (hbl : blocks.length = chainCoins F.toEncScheme V lam)
    (hZ : Z.length = zoff F V P a Pc Cm Ca lam (V.rounds lam)) :
    (avgCoins (blockLen F.toEncScheme V lam j) fun b =>
      avgCoins (zl F V P a Pc Cm Ca lam j) fun w =>
        if Bad F V P a Pc Cm Ca lam rq
          (splice blocks (blocksBefore F.toEncScheme V lam j) b) u
          (splice Z (zoff F V P a Pc Cm Ca lam j) w) j then (1 : ℝ) else 0) =
      corrErr F lam (Cs Cm Ca lam j) (xin F V P a Pc Cm Ca lam rq blocks u Z j) := by
  set p := blocksBefore F.toEncScheme V lam j with hp
  set p' := zoff F V P a Pc Cm Ca lam j with hp'
  have hfit : p + blockLen F.toEncScheme V lam j ≤ blocks.length := by
    rw [hbl]; exact block_le F.toEncScheme V lam j hj
  have hfit' : p' + zl F V P a Pc Cm Ca lam j ≤ Z.length := by
    rw [hZ, hp', ← zoff_succ]; exact zoff_mono lam hj
  -- the event after resampling
  have ev : ∀ b w : Bits, b.length = blockLen F.toEncScheme V lam j →
      w.length = zl F V P a Pc Cm Ca lam j →
      (Bad F V P a Pc Cm Ca lam rq (splice blocks p b) u (splice Z p' w) j ↔
        (F.eval lam (F.gen lam (genPart F.toEncScheme lam b)).1 (Cs Cm Ca lam j)
          ([F.enc lam (F.gen lam (genPart F.toEncScheme lam b)).1
              (V.query lam rq j (dA F V P a Pc Cm Ca lam rq blocks u Z j))
              (encPart F.toEncScheme V lam j b)] ++
            (if j = 0 then [] else [F.enc lam (F.gen lam (genPart F.toEncScheme lam b)).1
              (skB F.toEncScheme V lam blocks (j - 1)) (skEncPart F.toEncScheme V lam j b)]) ++
            [F.enc lam (F.gen lam (genPart F.toEncScheme lam b)).1
              (if j = 0 then u else prevAt F V P a Pc Cm Ca lam u Z
                (hqF F V P a Pc Cm Ca lam rq blocks u Z) j)
              (w.take (F.encCoins lam (xl V P a Pc lam j)))])
          (w.drop (F.encCoins lam (xl V P a Pc lam j)))).map
            (F.dec lam (F.gen lam (genPart F.toEncScheme lam b)).2) ≠
          (Cs Cm Ca lam j).map fun C => boolMapEval C
            (xin F V P a Pc Cm Ca lam rq blocks u Z j).flatten) := by
    intro b w hb hw
    have hbne : ∀ l, l ≠ j → blockAt F.toEncScheme V lam l (splice blocks p b) =
        blockAt F.toEncScheme V lam l blocks := fun l hl =>
      blockAt_splice_ne F.toEncScheme V lam blocks b p j l hbl hj le_rfl (by rw [hb]) hl
    have hbj : blockAt F.toEncScheme V lam j (splice blocks p b) = b := by
      have := slice_splice_same blocks b p (by rw [hb]; exact hfit)
      rw [hb] at this
      exact this
    have hzj : zb F V P a Pc Cm Ca lam j (splice Z p' w) = w := by
      have := slice_splice_same Z w p' (by rw [hw]; exact hfit')
      rw [hw] at this
      exact this
    have hz : ∀ l < j, zb F V P a Pc Cm Ca lam l (splice Z p' w) = zb F V P a Pc Cm Ca lam l Z :=
      fun l hl => zb_splice_ne lam j l Z w (by rw [hw]; exact hfit') hw hl
    have hc := fun n hn => dA_congr (F := F) (V := V) (P := P) (a := a) (Pc := Pc) (Cm := Cm)
      (Ca := Ca) lam rq u blocks (splice blocks p b) Z (splice Z p' w) j
      (fun l hl => hbne l (by omega)) hz n hn
    have hsk : j ≠ 0 → skB F.toEncScheme V lam (splice blocks p b) (j - 1) =
        skB F.toEncScheme V lam blocks (j - 1) := by
      intro h0
      unfold skB
      rw [hbne (j - 1) (by omega)]
    have hskj : skB F.toEncScheme V lam (splice blocks p b) j =
        (F.gen lam (genPart F.toEncScheme lam b)).2 := by
      unfold skB
      rw [hbj]
    have hx : xin F V P a Pc Cm Ca lam rq (splice blocks p b) u (splice Z p' w) j =
        xin F V P a Pc Cm Ca lam rq blocks u Z j := by
      unfold xin
      rw [(hc j le_rfl).1, (hc j le_rfl).2]
      by_cases h0 : j = 0
      · simp [h0]
      · simp only [if_neg h0, hsk h0]
    have hout : evAt F V P a Pc Cm Ca lam u (splice Z p' w)
          (hqF F V P a Pc Cm Ca lam rq (splice blocks p b) u (splice Z p' w)) j =
        F.eval lam (F.gen lam (genPart F.toEncScheme lam b)).1 (Cs Cm Ca lam j)
          ([F.enc lam (F.gen lam (genPart F.toEncScheme lam b)).1
              (V.query lam rq j (dA F V P a Pc Cm Ca lam rq blocks u Z j))
              (encPart F.toEncScheme V lam j b)] ++
            (if j = 0 then [] else [F.enc lam (F.gen lam (genPart F.toEncScheme lam b)).1
              (skB F.toEncScheme V lam blocks (j - 1)) (skEncPart F.toEncScheme V lam j b)]) ++
            [F.enc lam (F.gen lam (genPart F.toEncScheme lam b)).1
              (if j = 0 then u else prevAt F V P a Pc Cm Ca lam u Z
                (hqF F V P a Pc Cm Ca lam rq blocks u Z) j)
              (w.take (F.encCoins lam (xl V P a Pc lam j)))])
          (w.drop (F.encCoins lam (xl V P a Pc lam j))) := by
      have hmsg : hqF F V P a Pc Cm Ca lam rq (splice blocks p b) u (splice Z p' w) j =
          pack [(F.gen lam (genPart F.toEncScheme lam b)).1,
            F.enc lam (F.gen lam (genPart F.toEncScheme lam b)).1
              (V.query lam rq j (dA F V P a Pc Cm Ca lam rq blocks u Z j))
              (encPart F.toEncScheme V lam j b),
            if j = 0 then [] else F.enc lam (F.gen lam (genPart F.toEncScheme lam b)).1
              (skB F.toEncScheme V lam blocks (j - 1)) (skEncPart F.toEncScheme V lam j b)] := by
        unfold hqF msgOf hatMessage
        rw [(hc j le_rfl).1, hbj]
        by_cases h0 : j = 0
        · simp [h0]
        · rw [if_neg h0, if_neg h0, hsk h0]
      unfold evAt evR ctsR
      rw [hzj, (hc j le_rfl).2, hmsg]
      simp only [L37.unpack_pack, List.getD_cons_zero, List.getD_cons_succ]
      by_cases h0 : j = 0
      · simp [h0]
      · simp [h0]
    unfold Bad
    rw [hx, hskj, hout]
  -- split the coins
  have hbL : blockLen F.toEncScheme V lam j = F.genCoins lam +
      (F.encCoins lam (V.qLen lam j) + if j = 0 then 0 else F.encCoins lam (F.skLen lam)) := by
    unfold blockLen
    rw [Nat.add_assoc]
  have hq := length_query G lam rq j (dA F V P a Pc Cm Ca lam rq blocks u Z j)
  have hxl : (if j = 0 then u else prevAt F V P a Pc Cm Ca lam u Z
      (hqF F V P a Pc Cm Ca lam rq blocks u Z) j).length = xl V P a Pc lam j := by
    unfold xl
    by_cases h0 : j = 0
    · rw [if_pos h0, if_pos h0, hu]
    · rw [if_neg h0, if_neg h0, length_prevAt _ _ _ _ _ h0]
  set eq := F.encCoins lam (V.qLen lam j) with heq
  set es := (if j = 0 then 0 else F.encCoins lam (F.skLen lam)) with hes
  set ex := F.encCoins lam (xl V P a Pc lam j) with hex
  have hsum : ((xin F V P a Pc Cm Ca lam rq blocks u Z j).map
      fun m => F.encCoins lam m.length).sum = eq + es + ex := by
    unfold xin
    by_cases h0 : j = 0
    · rw [if_pos h0] at hxl
      simp only [if_pos h0, List.append_nil, List.cons_append, List.nil_append, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, hq, hxl]
      rw [hes, if_pos h0]
      omega
    · have hs := length_skB G lam blocks (j - 1)
      rw [if_neg h0] at hxl
      simp only [if_neg h0, List.cons_append, List.nil_append, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, hq, hs, hxl]
      rw [hes, if_neg h0]
      omega
  unfold corrErr
  rw [hbL, avgCoins_append]
  refine avgCoins_congr _ fun rg hrg => ?_
  rw [hsum, Nat.add_assoc eq es ex, avgCoins_append eq (es + ex), avgCoins_append eq es]
  refine avgCoins_congr _ fun r1 hr1 => ?_
  rw [avgCoins_append es ex]
  refine avgCoins_congr _ fun r2 hr2 => ?_
  have hzl : zl F V P a Pc Cm Ca lam j =
      ex + F.evalCoins lam (boolBlockSize (Cs Cm Ca lam j)) := rfl
  rw [hzl, avgCoins_append]
  refine avgCoins_congr _ fun r3 hr3 => ?_
  refine avgCoins_congr _ fun rv hrv => ?_
  have hb : (rg ++ (r1 ++ r2)).length = blockLen F.toEncScheme V lam j := by
    rw [hbL]; simp [hrg, hr1, hr2]
  have hw : (r3 ++ rv).length = zl F V P a Pc Cm Ca lam j := by
    rw [hzl]; simp [hr3, hrv]
  have g1 : genPart F.toEncScheme lam (rg ++ (r1 ++ r2)) = rg := List.take_left' hrg
  have g2 : encPart F.toEncScheme V lam j (rg ++ (r1 ++ r2)) = r1 := by
    unfold encPart
    rw [List.drop_left' hrg, List.take_left' hr1]
  have g3 : skEncPart F.toEncScheme V lam j (rg ++ (r1 ++ r2)) = r2 := by
    unfold skEncPart
    rw [← List.append_assoc, List.drop_left' (by rw [List.length_append, hrg, hr1])]
  have g4 : (r3 ++ rv).take ex = r3 := List.take_left' hr3
  have g5 : (r3 ++ rv).drop ex = rv := List.drop_left' hr3
  have hcts : (xin F V P a Pc Cm Ca lam rq blocks u Z j).zipIdx.map (fun m =>
        F.enc lam (F.gen lam rg).1 m.1
          (((r1 ++ (r2 ++ r3)).drop (((xin F V P a Pc Cm Ca lam rq blocks u Z j).take m.2).map
              fun m => F.encCoins lam m.length).sum).take (F.encCoins lam m.1.length))) =
      [F.enc lam (F.gen lam rg).1
          (V.query lam rq j (dA F V P a Pc Cm Ca lam rq blocks u Z j)) r1] ++
        (if j = 0 then [] else [F.enc lam (F.gen lam rg).1
          (skB F.toEncScheme V lam blocks (j - 1)) r2]) ++
        [F.enc lam (F.gen lam rg).1
          (if j = 0 then u else prevAt F V P a Pc Cm Ca lam u Z
            (hqF F V P a Pc Cm Ca lam rq blocks u Z) j) r3] := by
    unfold xin
    by_cases h0 : j = 0
    · rw [if_pos h0] at hxl
      have h2 : r2 = [] := by
        rw [hes, if_pos h0] at hr2
        exact List.length_eq_zero_iff.1 hr2
      simp only [if_pos h0, List.append_nil, List.cons_append, List.nil_append, List.zipIdx_cons,
        List.zipIdx_nil, List.map_cons, List.map_nil, List.take_zero, List.sum_nil,
        List.drop_zero, Nat.zero_add, List.take_succ_cons, List.sum_cons, Nat.add_zero, hq, hxl,
        ← heq, ← hex, h2]
      rw [List.take_left' hr1, List.drop_left' hr1, List.take_of_length_le (le_of_eq hr3)]
    · have hs := length_skB G lam blocks (j - 1)
      rw [if_neg h0] at hxl
      have hes' : es = F.encCoins lam (F.skLen lam) := by rw [hes, if_neg h0]
      simp only [if_neg h0, List.cons_append, List.nil_append, List.zipIdx_cons,
        List.zipIdx_nil, List.map_cons, List.map_nil, List.take_zero, List.sum_nil,
        List.drop_zero, Nat.zero_add, List.take_succ_cons, List.sum_cons, Nat.add_zero, hq, hs,
        hxl, ← heq, ← hex, ← hes']
      rw [List.take_left' hr1, List.drop_left' hr1, List.take_left' hr2, ← List.append_assoc,
        List.drop_left' (by rw [List.length_append, hr1, hr2]),
        List.take_of_length_le (le_of_eq hr3)]
  have := ev _ _ hb hw
  simp only [g1, g2, g3, g4, g5] at this
  simp only [hcts, this, ne_eq, ite_not]

/-! ## The error bound -/

lemma avgCoins_mono' (c : ℕ) {g h : Bits → ℝ} (H : ∀ r : Bits, r.length = c → g r ≤ h r) :
    avgCoins c g ≤ avgCoins c h := by
  unfold avgCoins
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => ?_) (by positivity)
  exact H _ (toBits_length r)

lemma avgCoins_abs_sub (c : ℕ) (g h e : Bits → ℝ)
    (H : ∀ r : Bits, r.length = c → |g r - h r| ≤ e r) :
    |avgCoins c g - avgCoins c h| ≤ avgCoins c e := by
  unfold avgCoins
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (by positivity : (0:ℝ) < (2 ^ c)⁻¹)]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun r _ => H _ (toBits_length r))) (by positivity)

open Classical in
lemma bad_prob (G : Good F V P a Pc) (lam : ℕ) (rq u : Bits) (hu : u.length = tau P lam)
    (j : ℕ) (hj : j < V.rounds lam) (ε : ℝ)
    (hε : ∀ y : Bits, y.length = nin F V P a Pc lam j →
      corrErr F lam (Cs Cm Ca lam j) (mkx F V lam j y) ≤ ε) :
    (avgCoins (chainCoins F.toEncScheme V lam) fun blocks =>
      avgCoins (zoff F V P a Pc Cm Ca lam (V.rounds lam)) fun Z =>
        if Bad F V P a Pc Cm Ca lam rq blocks u Z j then (1 : ℝ) else 0) ≤ ε := by
  set N := chainCoins F.toEncScheme V lam with hN
  set M := zoff F V P a Pc Cm Ca lam (V.rounds lam) with hM
  have hfit : blocksBefore F.toEncScheme V lam j + blockLen F.toEncScheme V lam j ≤ N :=
    block_le F.toEncScheme V lam j hj
  have hfit' : zoff F V P a Pc Cm Ca lam j + zl F V P a Pc Cm Ca lam j ≤ M := by
    rw [hM, ← zoff_succ]; exact zoff_mono lam hj
  let g : Bits → Bits → ℝ := fun blocks Z =>
    if Bad F V P a Pc Cm Ca lam rq blocks u Z j then (1 : ℝ) else 0
  show avgCoins N (fun blocks => avgCoins M (g blocks)) ≤ ε
  rw [avgCoins_resample N _ _ hfit (fun blocks => avgCoins M (g blocks))]
  have step : ∀ blocks : Bits,
      (avgCoins (blockLen F.toEncScheme V lam j) fun b =>
        avgCoins M (g (splice blocks (blocksBefore F.toEncScheme V lam j) b))) =
      avgCoins M fun Z => avgCoins (blockLen F.toEncScheme V lam j) fun b =>
        avgCoins (zl F V P a Pc Cm Ca lam j) fun w =>
          g (splice blocks (blocksBefore F.toEncScheme V lam j) b)
            (splice Z (zoff F V P a Pc Cm Ca lam j) w) := by
    intro blocks
    rw [avgCoins_comm M]
    refine congrArg (avgCoins _) (funext fun b => ?_)
    exact avgCoins_resample M _ _ hfit' _
  simp only [step]
  refine le_trans (avgCoins_mono' _ (h := fun _ => ε) fun blocks hbl => ?_)
    (C541.avgCoins_const _ _).le
  refine le_trans (avgCoins_mono' _ (h := fun _ => ε) fun Z hZ => ?_)
    (C541.avgCoins_const _ _).le
  refine (round_eq (Cm := Cm) (Ca := Ca) G lam rq u blocks Z hu j hj hbl hZ).le.trans ?_
  have h := xin_shape (Cm := Cm) (Ca := Ca) G lam rq blocks u Z hu j
  have := hε _ h.1
  rwa [h.2] at this

end Classical

/-- Part (3) of Lemma 3.5. -/
theorem part3 (V : Verifier) (hV : V.IsEfficient) (F : ClassicalFHE) (hF : F.IsValid)
    (P : ℕ → Strategy) (hP : IsQPT P) (hc : ∀ lam, (P lam).IsClassical)
    (a : ℕ → ℕ → ℕ) (ha : ∀ lam, (P lam).HasAnswerLen (a lam)) :
    ∃ Phat : ℕ → Strategy, IsQPT Phat ∧ (∀ lam, (Phat lam).IsClassical) ∧
      SameUpToNegl P V Phat (hatV F.toEncScheme V) := by
  obtain ⟨s, ⟨Pc, hPc⟩, hcomp⟩ := hF.2.2.2.1
  have G : Good F V P a Pc := ⟨hF, hV, hP, ha, fun lam pk C cts r ct hct =>
    (hcomp lam pk C cts r ct hct).trans (hPc _)⟩
  obtain ⟨Cm, Ca, hlen, hev, Bc, hBc, hbc⟩ := circuits G
  obtain ⟨B, hB, hb⟩ := bounds G
  -- the tape is polynomial
  have hZ : ∃ Z : ℕ → ℕ, PolyBound Z ∧
      ∀ lam, zoff F V P a Pc Cm Ca lam (V.rounds lam) ≤ Z lam := by
    obtain ⟨_, _, _, ⟨s1, ⟨S1, hS1⟩, henc⟩, _⟩ := hF.1
    obtain ⟨s2, ⟨S2, hS2⟩, hevc⟩ := hF.2.1
    obtain ⟨⟨R, hR⟩, _⟩ := hV
    obtain ⟨Qb, hQb⟩ := hB
    obtain ⟨Qc, hQc⟩ := hBc
    let T : Polynomial ℕ := S1.comp (Polynomial.X + (3 * Qb + 1)) + S2.comp (Polynomial.X + Qc)
    refine ⟨fun n => (R * T).eval n, polyBound_eval _, fun lam => ?_⟩
    have hzl : ∀ j < V.rounds lam, zl F V P a Pc Cm Ca lam j ≤ T.eval lam := by
      intro j hj
      have hx : xl V P a Pc lam j ≤ 3 * Qb.eval lam + 1 := by
        unfold xl
        split
        · have := (hb lam j hj).2.2.2.2.2
          have := hQb lam
          omega
        · have := (hb lam (j - 1) (by omega)).2.2.2.1
          have := hQb lam
          omega
      have h1 : F.encCoins lam (xl V P a Pc lam j) ≤
          (S1.comp (Polynomial.X + (3 * Qb + 1))).eval lam := by
        refine (henc lam _).1.trans ((hS1 _).trans ?_)
        rw [Polynomial.eval_comp]
        refine eval_mono _ ?_
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
          Polynomial.eval_one, Polynomial.eval_ofNat]
        omega
      have h2 : F.evalCoins lam (boolBlockSize (Cs Cm Ca lam j)) ≤
          (S2.comp (Polynomial.X + Qc)).eval lam := by
        refine (hevc lam (Cs Cm Ca lam j) 0).1.trans ((hS2 _).trans ?_)
        rw [Polynomial.eval_comp]
        refine eval_mono _ ?_
        rw [Polynomial.eval_add, Polynomial.eval_X]
        exact Nat.add_le_add_left ((hbc lam j hj).trans (hQc _)) _
      simp only [zl, T, Polynomial.eval_add]
      omega
    unfold zoff
    refine (List.sum_le_card_nsmul _ (T.eval lam) fun x hx => ?_).trans ?_
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
      exact hzl j (List.mem_range.1 hj)
    · simp only [List.length_map, List.length_range, smul_eq_mul, Polynomial.eval_mul]
      exact Nat.mul_le_mul_right _ (hR lam)
  obtain ⟨Z, hZp, hZb⟩ := hZ
  have hqpt : IsQPT (phat F V P a Pc Cm Ca) :=
    phat_qpt (Cm := Cm) (Ca := Ca) G hlen hBc hbc Z hZp hZb
  refine ⟨phat F V P a Pc Cm Ca, hqpt, fun lam => hc lam, ?_⟩
  obtain ⟨μ, hμ, hworst⟩ := worst (Cm := Cm) (Ca := Ca) G hBc hbc
  obtain ⟨⟨R, hR⟩, _⟩ := id hV
  refine ⟨fun lam => V.rounds lam * μ lam, ?_, fun lam => ?_⟩
  · exact negligible_mul μ (fun n => (V.rounds n : ℝ)) hμ (fun n => by positivity) R _
      (fun n => mul_nonneg (by positivity) (hμ.1 n)) (fun n => le_rfl)
      (fun n => by exact_mod_cast hR n)
  classical
  set E := F.toEncScheme with hE
  set m := V.rounds lam with hm
  set N := chainCoins E V lam with hN
  set M := zoff F V P a Pc Cm Ca lam (V.rounds lam) with hM
  -- the honest side
  let ver : Bits → Bits → Bool := fun rq u => V.verdict lam rq
    ((List.range m).map fun t => (qa V P lam rq u t, (pa V P lam rq u m).getD t []))
  have hP1 : (P lam).acceptProb V lam = avgCoins (V.coins lam) fun rq =>
      avgCoins (tau P lam) fun u => if ver rq u = true then (1 : ℝ) else 0 := by
    rw [accept_classical (P lam) (hP.1 lam) (hc lam)]
    refine congrArg (avgCoins _) (funext fun rq => ?_)
    refine congrArg (avgCoins _) (funext fun u => ?_)
    have h := run_P (V := V) (P := P) lam rq u m
    have e : transcriptOf ((P lam).run (V.query lam rq) u (List.replicate m [])) =
        (List.range m).map fun t => (qa V P lam rq u t, (pa V P lam rq u m).getD t []) := by
      unfold transcriptOf
      rw [h.1, h.2]
      refine List.ext_getElem (by simp [length_pa]) fun i h1 h2 => ?_
      have hi : i < m := by simpa using h2
      simp [length_pa, hi]
    rw [← hm, e]
  -- the encrypted side
  let verH : Bits → Bits → Bits → Bits → Bool := fun rq blocks u Zs => V.verdict lam rq
    ((List.range m).map fun t =>
      (V.query lam rq t ((dA F V P a Pc Cm Ca lam rq blocks u Zs m).take t),
        (dA F V P a Pc Cm Ca lam rq blocks u Zs m).getD t []))
  have hP2 : (phat F V P a Pc Cm Ca lam).acceptProb (hatV E V) lam =
      avgCoins (V.coins lam) fun rq => avgCoins N fun blocks =>
        avgCoins (tau P lam) fun u => avgCoins M fun Zs =>
          if verH rq blocks u Zs = true then (1 : ℝ) else 0 := by
    rw [accept_classical (phat F V P a Pc Cm Ca lam) (hqpt.1 lam) (hc lam)]
    have hcoins : (hatV E V).coins lam = V.coins lam + N := rfl
    have htape : (phat F V P a Pc Cm Ca lam).tape = tau P lam + M := rfl
    have hrounds : (hatV E V).rounds lam = m := rfl
    rw [hcoins, htape, hrounds, avgCoins_append]
    refine avgCoins_congr _ fun rq hrq => ?_
    refine congrArg (avgCoins _) (funext fun blocks => ?_)
    rw [avgCoins_append]
    refine avgCoins_congr _ fun u hu => ?_
    refine congrArg (avgCoins _) (funext fun Zs => ?_)
    have h := run_hat (F := F) (V := V) (P := P) (a := a) (Pc := Pc) (Cm := Cm) (Ca := Ca)
      lam rq blocks u Zs hrq hu m le_rfl
    set st := (phat F V P a Pc Cm Ca lam).run ((hatV E V).query lam (rq ++ blocks)) (u ++ Zs)
      (List.replicate m []) with hst
    have hv : (hatV E V).verdict lam (rq ++ blocks) (transcriptOf st) = verH rq blocks u Zs := by
      have h1 : hatQueryCoins V lam (rq ++ blocks) = rq := List.take_left' hrq
      have h2 : hatBlocks V lam (rq ++ blocks) = blocks := List.drop_left' hrq
      have hτl : (transcriptOf st).length = m := by
        unfold transcriptOf
        rw [h.1, h.2.1]
        simp
      have hsnd : (transcriptOf st).map Prod.snd = st.answers := by
        unfold transcriptOf
        rw [List.map_snd_zip]
        rw [h.1, h.2.1]
        simp
      have hpl : plainAnswers E V lam (rq ++ blocks) st.answers =
          dA F V P a Pc Cm Ca lam rq blocks u Zs m := by
        rw [plain_eq, h2, h.2.1]
        exact h.2.2
      show V.verdict lam (hatQueryCoins V lam (rq ++ blocks)) _ = _
      rw [h1, hsnd, hpl, hτl]
    rw [hv]
  have hP1' : (P lam).acceptProb V lam =
      avgCoins (V.coins lam) fun rq => avgCoins N fun _ =>
        avgCoins (tau P lam) fun u => avgCoins M fun _ =>
          if ver rq u = true then (1 : ℝ) else 0 := by
    rw [hP1]
    simp only [C541.avgCoins_const]
  rw [hP1', hP2]
  have hbound : ∀ rq : Bits,
      (avgCoins N fun blocks => avgCoins (tau P lam) fun u => avgCoins M fun Zs =>
        ∑ j ∈ Finset.range m,
          if Bad F V P a Pc Cm Ca lam rq blocks u Zs j then (1 : ℝ) else 0) ≤ m * μ lam := by
    intro rq
    rw [avgCoins_comm]
    refine le_trans (avgCoins_mono' _ (h := fun _ => (m : ℝ) * μ lam) fun u hu => ?_)
      (C541.avgCoins_const _ _).le
    simp only [avgCoins_sum]
    refine (Finset.sum_le_sum (g := fun _ => μ lam) fun j hj => ?_).trans (by simp)
    have hj' := Finset.mem_range.1 hj
    exact bad_prob (Cm := Cm) (Ca := Ca) G lam rq u hu j hj' _ (hworst lam j hj')
  refine avgCoins_abs_sub _ _ _ (fun _ => (m : ℝ) * μ lam) (fun rq _ => ?_) |>.trans
    (C541.avgCoins_const _ _).le
  refine le_trans ?_ (hbound rq)
  refine avgCoins_abs_sub _ _ _ _ fun blocks _ => ?_
  refine avgCoins_abs_sub _ _ _ _ fun u hu => ?_
  refine avgCoins_abs_sub _ _ _ _ fun Zs _ => ?_
  by_cases hg : ∀ j < m, ¬ Bad F V P a Pc Cm Ca lam rq blocks u Zs j
  · have hd := no_bad (Cm := Cm) (Ca := Ca) G hlen hev lam rq blocks u Zs hu hg
    have e : verH rq blocks u Zs = ver rq u := by
      unfold verH ver
      rw [← hm] at hd
      rw [hd]
      congr 1
      refine List.map_congr_left fun t ht => ?_
      have := List.mem_range.1 ht
      rw [take_pa _ _ _ _ _ (le_of_lt this)]
      rfl
    rw [e, sub_self, abs_zero]
    exact Finset.sum_nonneg fun _ _ => by split <;> norm_num
  · simp only [not_forall, not_not] at hg
    obtain ⟨j, hj, hbad⟩ := hg
    have h1 : (1 : ℝ) ≤ ∑ j ∈ Finset.range m,
        if Bad F V P a Pc Cm Ca lam rq blocks u Zs j then (1 : ℝ) else 0 := by
      refine le_trans (le_of_eq (if_pos hbad).symm) (Finset.single_le_sum
        (f := fun j => if Bad F V P a Pc Cm Ca lam rq blocks u Zs j then (1 : ℝ) else 0)
        (fun _ _ => by split <;> norm_num) (Finset.mem_range.2 hj))
    refine le_trans ?_ h1
    split_ifs <;> norm_num

end TightPQRepetition.Main.Dev.L35
end

section
set_option autoImplicit false

/-! Lemma 3.5. Parts (1) and (3) are proved here; the single-copy completeness with quantum FHE is
the imported statement `QFHESim.single_copy_completeness`; the k-fold claims follow from the
single-copy ones (`power_same`). -/



namespace TightPQRepetition.Main

/-- Lemma 3.5 (printed p. 11, PDF p. 13). -/
theorem chk_lemma_3_5 (V : Verifier) (hV : V.IsEfficient) :
    (∀ E : EncScheme, E.IsEfficient → ∀ Ahat : ℕ → Strategy, IsQPT Ahat →
      ∃ A : ℕ → Strategy, IsQPT A ∧ SameUpToNegl Ahat (hatV E V) A V) ∧
    (∀ Q : QFHE, Q.IsValid → ∀ P : ℕ → Strategy, IsQPT P →
      ∀ a : ℕ → ℕ → ℕ, (∀ lam, (P lam).HasAnswerLen (a lam)) →
      ∃ Phat : ℕ → Strategy, IsQPT Phat ∧ SameUpToNegl P V Phat (hatV Q.toEncScheme V) ∧
        ∀ k t : ℕ → ℕ, PolyBound k → PolyBound t → (∀ lam, t lam ≤ k lam) →
          SameUpToNegl (fun lam => (P lam).power (k lam)) (V.parallel k t)
            (fun lam => (Phat lam).power (k lam)) ((hatV Q.toEncScheme V).parallel k t)) ∧
    (∀ F : ClassicalFHE, F.IsValid → ∀ P : ℕ → Strategy, IsQPT P → (∀ lam, (P lam).IsClassical) →
      ∀ a : ℕ → ℕ → ℕ, (∀ lam, (P lam).HasAnswerLen (a lam)) →
      ∃ Phat : ℕ → Strategy, IsQPT Phat ∧ (∀ lam, (Phat lam).IsClassical) ∧
        SameUpToNegl P V Phat (hatV F.toEncScheme V) ∧
        ∀ k t : ℕ → ℕ, PolyBound k → PolyBound t → (∀ lam, t lam ≤ k lam) →
          SameUpToNegl (fun lam => (P lam).power (k lam)) (V.parallel k t)
            (fun lam => (Phat lam).power (k lam)) ((hatV F.toEncScheme V).parallel k t)) := by
  refine ⟨fun E hE Ahat hA => Dev.L35.part1 E V hE hV Ahat hA, fun Q hQ P hP a ha => ?_,
    fun F hF P hP hc a ha => ?_⟩
  · obtain ⟨Phat, h1, h2⟩ := QFHESim.single_copy_completeness V hV Q hQ P hP a ha
    exact ⟨Phat, h1, h2, fun k t hk _ _ =>
      Dev.L35.power_same P Phat V _ hP.1 h1.1 h2 k t hk⟩
  · obtain ⟨Phat, h1, h2, h3⟩ := Dev.L35.part3 V hV F hF P hP hc a ha
    exact ⟨Phat, h1, h2, h3, fun k t hk _ _ =>
      Dev.L35.power_same P Phat V _ hP.1 h1.1 h3 k t hk⟩

end TightPQRepetition.Main
end

theorem solution : type_of% @TightPQRepetition.Main.chk_lemma_3_5 := @TightPQRepetition.Main.chk_lemma_3_5
