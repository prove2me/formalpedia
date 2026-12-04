-- Prove2me | solution 1 for TightPQRepetition.Main.Theorem51.algorithm1_prover
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T17:06:51.582978+00:00
-- url     : https://prove2.me/submissions/12905a2a-2110-4c10-9e86-fbaf3dc4026e

import Mathlib
import Definitions.hex_c8.hex_9f.Def_TightPQRepetition_Main_Reduction
import Definitions.hex_98.hex_5e.Def_TightPQRepetition_Main_Complexity
import Definitions.hex_60.hex_a1.Def_TightPQRepetition_Main_Quantum
import Definitions.hex_dd.hex_87.Def_TightPQRepetition_Main_Preprocess
import Definitions.hex_68.hex_26.Def_TightPQRepetition_Main_Oracle
import Definitions.hex_69.hex_5c.Def_TightPQRepetition_PreImpl
import Definitions.hex_98.hex_5e.Def_TightPQRepetition_Main_Encryption
import Definitions.hex_2a.hex_b9.Def_TightPQRepetition_Main_Jordan
section
set_option autoImplicit false

namespace TightPQRepetition.Main.Dev.L56
open QAlgorithms Matrix TightPQRepetition.Main.RedCtx
open scoped ComplexConjugate Classical ComplexOrder

/-! ### Unitarity and projectors (adapted from the accepted solution of Lemma 5.7) -/

variable (x : RedCtx)

theorem fullQuery_congr (rv : x.RVer) (e : Bits) (ℓ : ℕ) (w w' : x.Wq)
    (h : ∀ a < ℓ, x.zAt w a = x.zAt w' a) : x.fullQuery rv e ℓ w = x.fullQuery rv e ℓ w' := by
  unfold fullQuery internalMsg
  congr 2
  apply List.ofFn_inj.2
  funext i
  congr 1
  apply List.map_congr_left
  intro a ha
  rw [h a (List.mem_range.1 ha)]

section rot
variable {S : Type} [Fintype S] [DecidableEq S]

/-- Reading a block matrix `ancilla × ancilla` of operators on `S` as a matrix on `S × ancilla`. -/
def flatten (M : Matrix (Fin 2) (Fin 2) (Matrix S S ℂ)) : Matrix (S × Fin 2) (S × Fin 2) ℂ :=
  Matrix.of fun p q => M p.2 q.2 p.1 q.1

theorem flatten_mul (M N : Matrix (Fin 2) (Fin 2) (Matrix S S ℂ)) :
    flatten (M * N) = flatten M * flatten N := by
  ext ⟨a, i⟩ ⟨b, j⟩
  simp only [flatten, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.sum_apply]
  rw [Finset.sum_comm]

theorem flatten_one : flatten (1 : Matrix (Fin 2) (Fin 2) (Matrix S S ℂ)) = 1 := by
  ext ⟨a, i⟩ ⟨b, j⟩
  by_cases hij : i = j
  · subst hij; by_cases hab : a = b
    · subst hab; simp [flatten]
    · simp [flatten, hab]
  · simp [flatten, hij, Matrix.one_apply]

end rot

theorem pack_length (l : List Bits) : (pack l).length = (l.map fun b => 2 * b.length + 1).sum := by
  induction l with
  | nil => simp [pack]
  | cons a l ih =>
    have : pack (a :: l) = packOne a ++ pack l := by simp [pack]
    rw [this, List.length_append, ih]
    simp [packOne, List.length_flatMap]
    ring

theorem zeros_length (n : ℕ) : (zeros n).length = n := by simp [zeros]

theorem msgAt_length (hE : x.E.IsEfficient) (hV : x.V.IsEfficient) (rnd : Fin x.m) (head prev : Bits)
    (hh : head.length = x.V.qLen x.lam rnd) (hp : (rnd : ℕ) = 0 ∨ prev.length = x.E.skLen x.lam)
    (r : x.Rr) (ℓ : Fin x.m) : (x.msgAt rnd head prev r ℓ).length = x.eLen ℓ := by
  have hgen := hE.2.2.2.2.1
  have henc := hE.2.2.2.2.2.1
  have hq : x.eLen ℓ = (pack [zeros (x.E.pkLen x.lam), zeros (x.E.ctLen x.lam (x.V.qLen x.lam ℓ)),
      zeros (if (ℓ : ℕ) = 0 then 0 else x.E.ctLen x.lam (x.E.skLen x.lam))]).length := rfl
  have hvq := hV.2.2.2.1
  have hpl : (if ℓ = rnd then head else zeros (x.V.qLen x.lam ℓ)).length = x.V.qLen x.lam ℓ := by
    split_ifs with h
    · subst h; exact hh
    · exact zeros_length _
  have hsk : (ℓ : ℕ) ≠ 0 → (if ℓ = rnd then prev else
      if h : (ℓ : ℕ) - 1 < x.m then x.skOf (toBits (r ⟨(ℓ : ℕ) - 1, h⟩)) else []).length
        = x.E.skLen x.lam := by
    intro h0
    split_ifs with h h'
    · subst h
      rcases hp with hp | hp
      · exact absurd hp h0
      · exact hp
    · exact (hgen _ _).2
    · exfalso; exact h' (by have := ℓ.2; omega)
  rw [hq]
  unfold msgAt hatMessage
  rw [pack_length, pack_length]
  by_cases h0 : (ℓ : ℕ) = 0
  · rw [h0] at hpl
    simp [h0, zeros_length, hgen, henc, hpl]
  · have := hsk h0
    simp only [h0, if_false, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    simp [zeros_length, hgen, henc, hpl, this]

theorem epsQ_pos (hl : 1 ≤ x.lam) : 0 < x.epsQ ∧ x.epsQ < 1 := by
  unfold epsQ
  exact ⟨by positivity, pow_lt_one₀ (by norm_num) (by norm_num) (by omega)⟩

theorem delta_pos (c : ℝ) (h : x.Standing c) (hl : 1 ≤ x.lam) : 0 < x.delta ∧ x.delta < 1 := by
  have hk : (1 : ℝ) ≤ x.k := by exact_mod_cast h.one_le.trans h.le_k
  have hm : (1 : ℝ) ≤ x.m := by exact_mod_cast h.rounds
  have hν := h.nu_pos
  have hνk := h.nu_le
  have hmu : 0 < x.mu := by unfold mu; positivity
  have hN : 1 ≤ x.N := by
    unfold N
    apply Nat.one_le_iff_ne_zero.2
    intro h0
    have := Nat.ceil_eq_zero.1 h0
    have h1 : (0 : ℝ) < 20 * (x.k : ℝ) * x.lam / x.ν := by
      have : (1 : ℝ) ≤ x.lam := by exact_mod_cast hl
      positivity
    linarith
  have hN' : (1 : ℝ) ≤ x.N := by exact_mod_cast hN
  have hmu1 : x.mu ≤ 1 / 10 := by
    unfold mu
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_pos (by linarith : (0:ℝ) < x.k) (by linarith : (0:ℝ) < x.m)]
  constructor
  · unfold delta; positivity
  · unfold delta
    rw [div_lt_one (by positivity)]
    nlinarith


/-! ### Rank-one states -/

section rk
variable {ι : Type} [Fintype ι] [DecidableEq ι]

end rk

/-! ### The tail of the hybrids is a quantum instrument -/

variable (x : RedCtx)

/-! ### The rotation error -/

section abstract
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

open scoped InnerProductSpace

end abstract

/-! ### One attempt -/


/-! ### Averages and negligible functions -/

/-! ### All attempts -/

end TightPQRepetition.Main.Dev.L56

namespace TightPQRepetition.Main
open QAlgorithms

end TightPQRepetition.Main
end

section
set_option autoImplicit false

/-! The quantum part of Lemma 5.4: the two hybrids are close if every single attempt is. -/

namespace TightPQRepetition.Main.Dev.L54

open QAlgorithms Matrix TightPQRepetition.Main TightPQRepetition.Main.Dev.L56
open scoped ComplexConjugate Classical ComplexOrder

/-! ### Linear positive maps contract the trace norm -/

/-! ### One attempt -/

variable (x : RedCtx)

variable {x}

/-! ### All attempts -/

end TightPQRepetition.Main.Dev.L54
end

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

theorem Net.any {α : Type} (l : List α) (f : α → (ℕ → Bool) → Bool) (s : ℕ)
    (h : ∀ a ∈ l, Net (fun x => [f a x]) s) :
    Net (fun x => [l.any (fun a => f a x)]) (l.length * (s + 3) + 1) := by
  induction l with
  | nil => simpa using Net.const false
  | cons a l ih =>
    have := Net.or (h a (by simp)) (ih fun b hb => h b (by simp [hb]))
    refine (this.congr fun x => by simp).mono ?_
    simp only [List.length_cons, Nat.add_mul]; omega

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

/-- The permutation matrix of a map. -/
def permMat {ι : Type*} [DecidableEq ι] (f : ι → ι) : Matrix ι ι ℂ :=
  Matrix.of fun y z => if y = f z then 1 else 0

lemma permMat_unitary {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ι)
    (hf : Function.Involutive f) : permMat f ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext y z
  simp only [Matrix.mul_apply, Matrix.star_apply, permMat, Matrix.of_apply]
  rw [Finset.sum_eq_single (f y)]
  · by_cases h : y = z
    · subst h; simp
    · rw [if_pos rfl, if_neg (fun e => h (hf.injective e)), Matrix.one_apply_ne h]
      simp
  · intro b _ hb
    rw [if_neg hb]; simp
  · simp

lemma permMat_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ι)
    (hf : Function.Involutive f) (v : ι → ℂ) (y : ι) : (permMat f *ᵥ v) y = v (f y) := by
  simp only [Matrix.mulVec, dotProduct, permMat, Matrix.of_apply]
  rw [Finset.sum_eq_single (f y)]
  · rw [if_pos (hf y).symm, one_mul]
  · intro b _ hb
    rw [if_neg, zero_mul]
    intro h
    exact hb (by rw [h, hf])
  · simp

lemma embed_perm {k n : ℕ} (f : Qubits k → Qubits k) (hf : Function.Involutive f)
    (w : Fin k ↪ Fin n) (v : Qubits n → ℂ) (y : Qubits n) :
    (embedOp (permMat f) w *ᵥ v) y = v (Function.extend w (f (y ∘ w)) y) := by
  rw [embedOp_mulVec, Finset.sum_eq_single (f (y ∘ w))]
  · simp only [permMat, Matrix.of_apply]
    rw [if_pos (hf (y ∘ w)).symm, one_mul]
  · intro b _ hb
    simp only [permMat, Matrix.of_apply]
    rw [if_neg, zero_mul]
    intro h
    exact hb (by rw [h, hf])
  · simp

lemma embed_diag {k n : ℕ} (d : Qubits k → ℂ) (w : Fin k ↪ Fin n) (v : Qubits n → ℂ)
    (y : Qubits n) : (embedOp (Matrix.diagonal d) w *ᵥ v) y = d (y ∘ w) * v y := by
  rw [embedOp_mulVec, Finset.sum_eq_single (y ∘ w)]
  · rw [Matrix.diagonal_apply_eq]
    congr 2
    funext a
    by_cases ha : a ∈ Set.range w
    · obtain ⟨b, rfl⟩ := ha
      exact w.injective.extend_apply _ _ _
    · exact Function.extend_apply' _ _ _ ha
  · intro b _ hb
    rw [Matrix.diagonal_apply_ne _ (Ne.symm hb), zero_mul]
  · simp

/-! ## Wires -/

def wire1 {n : ℕ} (t : Fin n) : Fin 1 ↪ Fin n :=
  ⟨fun _ => t, fun a b _ => Subsingleton.elim a b⟩

def wire2 {n : ℕ} (c t : Fin n) (h : c ≠ t) : Fin 2 ↪ Fin n :=
  ⟨![c, t], by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [eq_comm]⟩

lemma extend_wire1 {n : ℕ} (t : Fin n) (u : Qubits 1) (y : Qubits n) :
    Function.extend (wire1 t) u y = Function.update y t (u 0) := by
  funext a
  by_cases ha : a = t
  · subst ha
    rw [Function.update_self]
    exact (wire1 a).injective.extend_apply u y 0
  · rw [Function.update_of_ne ha]
    exact Function.extend_apply' _ _ _ (fun ⟨_, h⟩ => ha h.symm)

lemma extend_wire2 {n : ℕ} (c t : Fin n) (h : c ≠ t) (u : Qubits 2) (y : Qubits n) :
    Function.extend (wire2 c t h) u y = Function.update (Function.update y c (u 0)) t (u 1) := by
  funext a
  by_cases ht : a = t
  · subst ht
    rw [Function.update_self]
    exact (wire2 c a h).injective.extend_apply u y 1
  · rw [Function.update_of_ne ht]
    by_cases hc : a = c
    · subst hc
      rw [Function.update_self]
      exact (wire2 a t h).injective.extend_apply u y 0
    · rw [Function.update_of_ne hc]
      refine Function.extend_apply' _ _ _ (fun ⟨i, hi⟩ => ?_)
      fin_cases i
      · exact hc hi.symm
      · exact ht hi.symm

/-! ## Gates -/

@[simp] lemma wire1_apply {n : ℕ} (t : Fin n) (i : Fin 1) : wire1 t i = t := rfl

@[simp] lemma wire2_zero {n : ℕ} (c t : Fin n) (h : c ≠ t) : wire2 c t h 0 = c := rfl

@[simp] lemma wire2_one {n : ℕ} (c t : Fin n) (h : c ≠ t) : wire2 c t h 1 = t := rfl

def notBits (y : Qubits 1) : Qubits 1 := fun i => !y i

def cxBits (y : Qubits 2) : Qubits 2 := ![y 0, xor (y 1) (y 0)]

lemma notBits_inv : Function.Involutive notBits := fun y => by
  funext i; simp [notBits]

lemma cxBits_inv : Function.Involutive cxBits := fun y => by
  funext i
  fin_cases i <;> simp [cxBits]

def xG : Gate := ⟨1, permMat notBits⟩

def cxG : Gate := ⟨2, permMat cxBits⟩

noncomputable def hG : Gate := Gate.ofMatrix1 QAlgorithms.hadamard

def csDiag (s : ℂ) (y : Qubits 2) : ℂ := if y 0 && y 1 then s else 1

def csG (s : ℂ) : Gate := ⟨2, Matrix.diagonal (csDiag s)⟩

lemma xG_mem : xG ∈ smallGates := ⟨by show 1 ≤ 2; omega, permMat_unitary _ notBits_inv⟩

lemma cxG_mem : cxG ∈ smallGates := ⟨le_rfl, permMat_unitary _ cxBits_inv⟩

lemma csG_mem (s : ℂ) (hs : star s * s = 1) : csG s ∈ smallGates := by
  refine ⟨le_rfl, ?_⟩
  show Matrix.diagonal (csDiag s) ∈ Matrix.unitaryGroup (Qubits 2) ℂ
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext y
  simp only [Pi.star_apply, csDiag]
  split_ifs
  · exact hs
  · simp

lemma hG_mem : hG ∈ smallGates := by
  refine ⟨by show 1 ≤ 2; omega, ?_⟩
  show QAlgorithms.hadamard.submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0) ∈
    Matrix.unitaryGroup (Qubits 1) ℂ
  have hh : star QAlgorithms.hadamard = QAlgorithms.hadamard := by
    ext a b
    cases a <;> cases b <;> simp [QAlgorithms.hadamard, Complex.conj_ofReal]
  have e : (fun b : Qubits 1 => b 0) = (Equiv.funUnique (Fin 1) Bool) := rfl
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, e,
    Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, ← Matrix.star_eq_conjTranspose, hh,
    hadamard_mul_self, Matrix.submatrix_one_equiv]

def xApp {n : ℕ} (t : Fin n) : GateApp smallGates n := ⟨xG, xG_mem, wire1 t⟩

def cxApp {n : ℕ} (c t : Fin n) (h : c ≠ t) : GateApp smallGates n := ⟨cxG, cxG_mem, wire2 c t h⟩

noncomputable def hApp {n : ℕ} (t : Fin n) : GateApp smallGates n := ⟨hG, hG_mem, wire1 t⟩

def csApp {n : ℕ} (s : ℂ) (hs : star s * s = 1) (c t : Fin n) (h : c ≠ t) :
    GateApp smallGates n := ⟨csG s, csG_mem s hs, wire2 c t h⟩

/-! ## Circuit actions -/

/-- The circuit `c` acts on state vectors by `v ↦ v ∘ f`. -/
def Acts {n : ℕ} (c : QCircuit n) (f : Qubits n → Qubits n) : Prop :=
  ∀ v : Qubits n → ℂ, c.unitary *ᵥ v = fun y => v (f y)

/-- The circuit `c` maps the basis state `y` to the basis state `y'`. -/
def Maps {n : ℕ} (c : QCircuit n) (y y' : Qubits n) : Prop :=
  c.unitary *ᵥ Pi.single y 1 = Pi.single y' 1

lemma unitary_append {n : ℕ} (c d : QCircuit n) :
    Circuit.unitary (c ++ d) = Circuit.unitary d * Circuit.unitary c := by
  simp [Circuit.unitary]

lemma unitary_cons {n : ℕ} (g : GateApp smallGates n) (c : QCircuit n) :
    Circuit.unitary (g :: c) = Circuit.unitary c * embedOp g.gate.mat g.wires := by
  simp [Circuit.unitary]

lemma unitary_nil {n : ℕ} : Circuit.unitary ([] : QCircuit n) = 1 := rfl

lemma Maps.nil {n : ℕ} (y : Qubits n) : Maps ([] : QCircuit n) y y := by
  unfold Maps
  rw [unitary_nil, Matrix.one_mulVec]

lemma Maps.append {n : ℕ} {c d : QCircuit n} {y y' y'' : Qubits n} (h : Maps c y y')
    (k : Maps d y' y'') : Maps (c ++ d) y y'' := by
  unfold Maps at *
  rw [unitary_append, ← Matrix.mulVec_mulVec, h, k]

lemma Acts.maps {n : ℕ} {c : QCircuit n} {f : Qubits n → Qubits n} (h : Acts c f)
    (hf : Function.Involutive f) (y : Qubits n) : Maps c y (f y) := by
  unfold Maps
  rw [h]
  funext z
  simp only [Pi.single_apply]
  by_cases e : f z = y
  · rw [if_pos e, if_pos (by rw [← e, hf])]
  · rw [if_neg e, if_neg]
    rintro rfl
    exact e (hf y)

/-- `c` xors the value `h y` into the wire `t`. -/
def XorsInto {n : ℕ} (c : QCircuit n) (t : Fin n) (h : Qubits n → Bool) : Prop :=
  Acts c (fun y => Function.update y t (xor (y t) (h y)))

/-- `h` does not read the wire `t`. -/
def Ignores {n : ℕ} (h : Qubits n → Bool) (t : Fin n) : Prop :=
  ∀ y b, h (Function.update y t b) = h y

lemma XorsInto.maps {n : ℕ} {c : QCircuit n} {t : Fin n} {h : Qubits n → Bool}
    (hc : XorsInto c t h) (hi : Ignores h t) (y : Qubits n) :
    Maps c y (Function.update y t (xor (y t) (h y))) := by
  refine Acts.maps hc (fun z => ?_) y
  simp [hi z]

lemma XorsInto.nil {n : ℕ} (t : Fin n) : XorsInto ([] : QCircuit n) t (fun _ => false) := by
  intro v
  simp [unitary_nil]

lemma XorsInto.append {n : ℕ} {c d : QCircuit n} {t : Fin n} {h k : Qubits n → Bool}
    (hc : XorsInto c t h) (hd : XorsInto d t k) (hi : Ignores h t) :
    XorsInto (c ++ d) t (fun y => xor (h y) (k y)) := by
  intro v
  rw [unitary_append, ← Matrix.mulVec_mulVec, hc, hd]
  funext y
  simp only [Function.update_self, hi y, Function.update_idem]
  congr 2
  cases y t <;> cases h y <;> cases k y <;> rfl

lemma xApp_xors {n : ℕ} (t : Fin n) : XorsInto [xApp t] t (fun _ => true) := by
  intro v
  funext y
  rw [unitary_cons, unitary_nil, one_mul]
  show (embedOp (permMat notBits) (wire1 t) *ᵥ v) y = _
  rw [embed_perm _ notBits_inv, extend_wire1]
  simp [notBits]

lemma cxApp_xors {n : ℕ} (c t : Fin n) (h : c ≠ t) :
    XorsInto [cxApp c t h] t (fun y => y c) := by
  intro v
  funext y
  rw [unitary_cons, unitary_nil, one_mul]
  show (embedOp (permMat cxBits) (wire2 c t h) *ᵥ v) y = _
  rw [embed_perm _ cxBits_inv, extend_wire2]
  have e0 : cxBits (y ∘ wire2 c t h) 0 = y c := by simp [cxBits]
  have e1 : cxBits (y ∘ wire2 c t h) 1 = xor (y t) (y c) := by simp [cxBits]
  rw [e0, e1, Function.update_eq_self]

lemma csApp_mulVec {n : ℕ} (s : ℂ) (hs : star s * s = 1) (c t : Fin n) (h : c ≠ t)
    (v : Qubits n → ℂ) (y : Qubits n) :
    (embedOp (csApp s hs c t h).gate.mat (csApp s hs c t h).wires *ᵥ v) y =
      (if y c && y t then s else 1) * v y := by
  show (embedOp (Matrix.diagonal (csDiag s)) (wire2 c t h) *ᵥ v) y = _
  rw [embed_diag]
  simp [csDiag]

lemma hApp_mulVec {n : ℕ} (t : Fin n) (v : Qubits n → ℂ) (y : Qubits n) :
    (embedOp (hApp t).gate.mat (hApp t).wires *ᵥ v) y =
      ∑ b : Bool, QAlgorithms.hadamard (y t) b * v (Function.update y t b) := by
  show (embedOp hG.mat (wire1 t) *ᵥ v) y = _
  refine (embedOp_mulVec (k := 1) _ _ _ _).trans ?_
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _ _ (fun u => ?_)
  rw [extend_wire1]
  rfl

lemma cx_mulVec {n : ℕ} (c t : Fin n) (h : c ≠ t) (v : Qubits n → ℂ) (y : Qubits n) :
    (embedOp (cxApp c t h).gate.mat (cxApp c t h).wires *ᵥ v) y =
      v (Function.update y t (xor (y t) (y c))) := by
  have := congrFun (cxApp_xors c t h v) y
  rwa [unitary_cons, unitary_nil, one_mul] at this

lemma I_unit : star Complex.I * Complex.I = 1 := by simp

lemma negI_unit : star (-Complex.I) * (-Complex.I) = 1 := by simp

/-- Toffoli from Hadamards, controlled phases and CNOTs. -/
noncomputable def toffoli {n : ℕ} (a b t : Fin n) (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) :
    QCircuit n :=
  [hApp t, csApp Complex.I I_unit b t hbt, cxApp a b hab,
    csApp (-Complex.I) negI_unit b t hbt, cxApp a b hab, csApp Complex.I I_unit a t hat, hApp t]

lemma toffoli_xors {n : ℕ} (a b t : Fin n) (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) :
    XorsInto (toffoli a b t hab hat hbt) t (fun y => y a && y b) := by
  intro v
  simp only [toffoli, unitary_cons, unitary_nil, one_mul, ← Matrix.mulVec_mulVec]
  generalize hw : embedOp (hApp t).gate.mat (hApp t).wires *ᵥ v = w
  -- the middle part is the diagonal CCZ
  have mid : ∀ w : Qubits n → ℂ,
      embedOp (csApp Complex.I I_unit a t hat).gate.mat (csApp Complex.I I_unit a t hat).wires *ᵥ
        (embedOp (cxApp a b hab).gate.mat (cxApp a b hab).wires *ᵥ
          (embedOp (csApp (-Complex.I) negI_unit b t hbt).gate.mat
              (csApp (-Complex.I) negI_unit b t hbt).wires *ᵥ
            (embedOp (cxApp a b hab).gate.mat (cxApp a b hab).wires *ᵥ
              (embedOp (csApp Complex.I I_unit b t hbt).gate.mat
                (csApp Complex.I I_unit b t hbt).wires *ᵥ w)))) =
      fun y => (if y a && y b && y t then -1 else 1) * w y := by
    intro w
    funext y
    rw [csApp_mulVec, cx_mulVec, csApp_mulVec, cx_mulVec, csApp_mulVec]
    have hba : b ≠ a := hab.symm
    have htb : t ≠ b := hbt.symm
    have e : Function.update (Function.update y b (xor (y b) (y a))) b
        (xor ((Function.update y b (xor (y b) (y a))) b)
          ((Function.update y b (xor (y b) (y a))) a)) = y := by
      rw [Function.update_self, Function.update_of_ne hab, Function.update_idem]
      have : xor (xor (y b) (y a)) (y a) = y b := by cases y a <;> cases y b <;> rfl
      rw [this, Function.update_eq_self]
    rw [e, Function.update_self, Function.update_of_ne htb, ← mul_assoc, ← mul_assoc]
    congr 1
    cases y a <;> cases y b <;> cases y t <;> simp
  rw [mid w]
  funext y
  rw [hApp_mulVec]
  subst hw
  simp only [hApp_mulVec, Function.update_self, Function.update_idem,
    Function.update_of_ne hat, Function.update_of_ne hbt]
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 2⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have key : ∀ (p q r : Bool) (f : Bool → ℂ),
      ∑ c : Bool, QAlgorithms.hadamard r c * ((if p && q && c then (-1 : ℂ) else 1) *
        ∑ d : Bool, QAlgorithms.hadamard c d * f d) = f (xor r (p && q)) := by
    intro p q r f
    have h3 : ∀ z : ℂ, ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * z) = 2⁻¹ * z :=
      fun z => by rw [← mul_assoc, h2]
    cases p <;> cases q <;> cases r <;>
      simp [Fintype.sum_bool, QAlgorithms.hadamard, mul_add, mul_left_comm, h3, h2] <;> ring
  exact key (y a) (y b) (y t) (fun d => v (Function.update y t d))

/-! ## Netlist simulation -/

/-- The value of an optional source wire. -/
def srcVal {n : ℕ} (s : Option (Fin n)) (y : Qubits n) : Bool :=
  match s with
  | none => false
  | some a => y a

lemma srcVal_ignores {n : ℕ} (s : Option (Fin n)) (t : Fin n) (hs : s ≠ some t) :
    Ignores (srcVal s) t := by
  intro y b
  cases s with
  | none => rfl
  | some a =>
    have : a ≠ t := fun e => hs (by rw [e])
    simp [srcVal, Function.update_of_ne this]

lemma exists_copy {n : ℕ} (s : Option (Fin n)) (t : Fin n) (hs : s ≠ some t) :
    ∃ c : QCircuit n, c.length ≤ 1 ∧ XorsInto c t (srcVal s) := by
  cases s with
  | none => exact ⟨[], by simp, XorsInto.nil t⟩
  | some a =>
    have : a ≠ t := fun e => hs (by rw [e])
    exact ⟨[cxApp a t this], by simp, cxApp_xors a t this⟩

lemma exists_and {n : ℕ} (s s' : Option (Fin n)) (t : Fin n) (hs : s ≠ some t)
    (hs' : s' ≠ some t) :
    ∃ c : QCircuit n, c.length ≤ 7 ∧ XorsInto c t (fun y => srcVal s y && srcVal s' y) := by
  cases s with
  | none => exact ⟨[], by simp, by simpa [srcVal] using XorsInto.nil t⟩
  | some a =>
    cases s' with
    | none => exact ⟨[], by simp, by simpa [srcVal] using XorsInto.nil t⟩
    | some b =>
      have ha : a ≠ t := fun e => hs (by rw [e])
      have hb : b ≠ t := fun e => hs' (by rw [e])
      by_cases hab : a = b
      · subst hab
        exact ⟨[cxApp a t ha], by simp, by simpa [srcVal] using cxApp_xors a t ha⟩
      · exact ⟨toffoli a b t hab ha hb, by simp [toffoli], toffoli_xors a b t hab ha hb⟩

/-- One gate of a netlist, written into the wire `t`. `ref u` is the wire holding the value of the
earlier gate `u`, and `iw` the input wires. -/
lemma exists_gate {n nx : ℕ} (iw : Fin nx → Fin n) (ref : ℕ → Option (Fin n)) (t : Fin n)
    (hi : ∀ i, iw i ≠ t) (hr : ∀ u, ref u ≠ some t) (g : MIPRE.SAT.Gate) :
    ∃ (c : QCircuit n) (h : Qubits n → Bool), c.length ≤ 9 ∧ XorsInto c t h ∧ Ignores h t ∧
      ∀ (y : Qubits n) (x : ℕ → Bool) (vs : List Bool),
        (∀ i, x i = if hh : i < nx then y (iw ⟨i, hh⟩) else false) →
        (∀ u, vs.getD u false = srcVal (ref u) y) → h y = g.eval x vs := by
  cases g with
  | input i =>
    have hs : (if hh : i < nx then some (iw ⟨i, hh⟩) else none) ≠ some t := by
      split_ifs
      · simpa using hi _
      · simp
    obtain ⟨c, hc, hx⟩ := exists_copy _ t hs
    refine ⟨c, _, by omega, hx, srcVal_ignores _ t hs, fun y x vs hxx _ => ?_⟩
    simp only [MIPRE.SAT.Gate.eval, hxx]
    split_ifs <;> rfl
  | const b =>
    cases b
    · exact ⟨[], fun _ => false, by simp, XorsInto.nil t, fun _ _ => rfl, fun _ _ _ _ _ => rfl⟩
    · exact ⟨[xApp t], fun _ => true, by simp, xApp_xors t, fun _ _ => rfl, fun _ _ _ _ _ => rfl⟩
  | and u v =>
    obtain ⟨c, hc, hx⟩ := exists_and _ _ t (hr u) (hr v)
    refine ⟨c, _, by omega, hx, fun y b => ?_, fun y x vs _ hv => ?_⟩
    · simp only [srcVal_ignores _ t (hr u) y b, srcVal_ignores _ t (hr v) y b]
    · simp only [MIPRE.SAT.Gate.eval, hv]
  | or u v =>
    obtain ⟨c, hc, hx⟩ := exists_and _ _ t (hr u) (hr v)
    obtain ⟨c1, hc1, hx1⟩ := exists_copy _ t (hr u)
    obtain ⟨c2, hc2, hx2⟩ := exists_copy _ t (hr v)
    have i1 := srcVal_ignores _ t (hr u)
    have i2 := srcVal_ignores _ t (hr v)
    have ia : Ignores (fun y => srcVal (ref u) y && srcVal (ref v) y) t := fun y b => by
      simp only [i1 y b, i2 y b]
    have iac : Ignores (fun y => xor (srcVal (ref u) y && srcVal (ref v) y) (srcVal (ref u) y)) t :=
      fun y b => by simp only [i1 y b, i2 y b]
    refine ⟨(c ++ c1) ++ c2, _, by simp only [List.length_append]; omega,
      (hx.append hx1 ia).append hx2 iac, fun y b => by simp only [i1 y b, i2 y b],
      fun y x vs _ hv => ?_⟩
    simp only [MIPRE.SAT.Gate.eval, hv]
    cases srcVal (ref u) y <;> cases srcVal (ref v) y <;> rfl
  | not u =>
    obtain ⟨c1, hc1, hx1⟩ := exists_copy _ t (hr u)
    have i1 := srcVal_ignores _ t (hr u)
    refine ⟨[xApp t] ++ c1, _, by simp only [List.length_append, List.length_singleton]; omega,
      (xApp_xors t).append hx1 (fun _ _ => rfl), fun y b => by simp only [i1 y b],
      fun y x vs _ hv => ?_⟩
    simp only [MIPRE.SAT.Gate.eval, hv]
    cases srcVal (ref u) y <;> rfl

/-- The input assignment read off the input wires. -/
def inpOf {n nx : ℕ} (iw : Fin nx → Fin n) (y : Qubits n) : ℕ → Bool :=
  fun i => if h : i < nx then y (iw ⟨i, h⟩) else false

/-- **Reversible netlist simulation.** A gate list is simulated by a circuit over `smallGates` of
size `≤ 9 · length`, writing the value of gate `k` into the fresh ancilla `aw k`. -/
theorem exists_sim {n nx : ℕ} (iw : Fin nx → Fin n) (gs : List MIPRE.SAT.Gate)
    (aw : Fin gs.length → Fin n) (haw : Function.Injective aw) (hd : ∀ i k, iw i ≠ aw k) :
    ∃ c : QCircuit n, c.length ≤ 9 * gs.length ∧
      ∀ y : Qubits n, (∀ k, y (aw k) = false) →
        ∃ y' : Qubits n, Maps c y y' ∧ (∀ a, (∀ k, aw k ≠ a) → y' a = y a) ∧
          ∀ k : Fin gs.length, y' (aw k) = (vals (inpOf iw y) gs).getD k false := by
  have main : ∀ m, m ≤ gs.length → ∃ c : QCircuit n, c.length ≤ 9 * m ∧
      ∀ y : Qubits n, (∀ k, y (aw k) = false) →
        ∃ y' : Qubits n, Maps c y y' ∧
          (∀ a, (∀ k : Fin gs.length, k.val < m → aw k ≠ a) → y' a = y a) ∧
          ∀ k : Fin gs.length, k.val < m →
            y' (aw k) = (vals (inpOf iw y) (gs.take m)).getD k false := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨[], by simp, fun y _ => ⟨y, Maps.nil y, fun _ _ => rfl, fun k hk => by omega⟩⟩
    | succ m ih =>
      intro hm
      have hml : m < gs.length := hm
      obtain ⟨c, hc, hcm⟩ := ih (by omega)
      let t := aw ⟨m, hml⟩
      let ref : ℕ → Option (Fin n) := fun u =>
        if h : u < m then some (aw ⟨u, by omega⟩) else none
      have hr : ∀ u, ref u ≠ some t := by
        intro u
        simp only [ref]
        split_ifs with h
        · intro e
          have := haw (Option.some.inj e)
          simp only [Fin.mk.injEq] at this
          omega
        · simp
      obtain ⟨d, h, hd9, hx, hig, hev⟩ := exists_gate iw ref t (fun i => hd i _) hr gs[m]
      refine ⟨c ++ d, by simp only [List.length_append]; omega, fun y hy => ?_⟩
      obtain ⟨y1, h1, h2, h3⟩ := hcm y hy
      refine ⟨_, h1.append (hx.maps hig y1), ?_, ?_⟩
      · intro a ha
        have hat : a ≠ t := fun e => ha ⟨m, hml⟩ (by simp) e.symm
        rw [Function.update_of_ne hat]
        exact h2 a (fun k hk => ha k (by omega))
      · have hlen : (vals (inpOf iw y) (gs.take m)).length = m := by
          rw [length_vals, List.length_take]; omega
        have htk : vals (inpOf iw y) (gs.take (m + 1)) =
            vals (inpOf iw y) (gs.take m) ++
              [gs[m].eval (inpOf iw y) (vals (inpOf iw y) (gs.take m))] := by
          rw [List.take_succ_eq_append_getElem hml, vals_snoc]
        have hy1t : y1 t = false := by
          rw [h2 t (fun k hk e => by
            have := haw e
            rw [this] at hk
            simp at hk)]
          exact hy _
        have hval : h y1 = gs[m].eval (inpOf iw y) (vals (inpOf iw y) (gs.take m)) := by
          refine hev y1 _ _ (fun i => ?_) (fun u => ?_)
          · simp only [inpOf]
            split_ifs with hi
            · exact (h2 _ (fun k _ => (hd _ k).symm)).symm
            · rfl
          · simp only [ref]
            split_ifs with hu
            · exact (h3 ⟨u, by omega⟩ hu).symm
            · rw [List.getD_eq_default _ _ (by omega)]; rfl
        intro k hk
        rw [htk]
        by_cases hkm : k.val < m
        · have hkt : aw k ≠ t := fun e => by
            have := haw e
            rw [this] at hkm
            simp at hkm
          rw [Function.update_of_ne hkt, h3 k hkm, List.getD_append _ _ _ _ (by omega)]
        · have hke : k = ⟨m, hml⟩ := Fin.ext (by simp only; omega)
          subst hke
          rw [List.getD_append_right _ _ _ _ (by simp only [hlen]; exact le_rfl)]
          simp only [hlen, Nat.sub_self, List.getD_cons_zero]
          rw [show aw ⟨m, hml⟩ = t from rfl, Function.update_self, hy1t, hval]
          simp
  obtain ⟨c, hc, h⟩ := main gs.length le_rfl
  refine ⟨c, hc, fun y hy => ?_⟩
  obtain ⟨y', h1, h2, h3⟩ := h y hy
  refine ⟨y', h1, fun a ha => h2 a (fun k _ => ha k), fun k => ?_⟩
  rw [h3 k k.2, List.take_length]

/-! ## Copying classical values into wires -/

lemma flipMask_iff {n : ℕ} (w : List (Fin n)) (x : Bits) (a : Fin n) :
    flipMask w x a = true ↔ ∃ i : ℕ, w[i]? = some a ∧ x[i]? = some true := by
  unfold flipMask
  rw [List.any_eq_true]
  constructor
  · rintro ⟨⟨p, b⟩, hp, h⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hp
    exact ⟨i, (List.getElem?_zip_eq_some.1 hi)⟩
  · rintro ⟨i, h1, h2⟩
    refine ⟨(a, true), List.mem_iff_getElem?.2 ⟨i, ?_⟩, by simp⟩
    exact List.getElem?_zip_eq_some.2 ⟨h1, h2⟩

lemma flipMask_notMem {n : ℕ} (w : List (Fin n)) (x : Bits) (a : Fin n) (h : a ∉ w) :
    flipMask w x a = false := by
  rw [Bool.eq_false_iff, Ne, flipMask_iff]
  rintro ⟨i, h1, _⟩
  exact h (List.mem_of_getElem? h1)

lemma flipMask_cons {n : ℕ} (t : Fin n) (w : List (Fin n)) (v : Bool) (x : Bits) (a : Fin n) :
    flipMask (t :: w) (v :: x) a = (decide (t = a) && v || flipMask w x a) := by
  simp [flipMask]

/-- XOR the values of the sources `s` (a constant or a wire) into the distinct wires `w`. -/
theorem exists_xorLoad {n : ℕ} (w : List (Fin n)) (s : List (Bool ⊕ Fin n)) (hw : w.Nodup)
    (hs : ∀ a, Sum.inr a ∈ s → a ∉ w) :
    ∃ c : QCircuit n, c.length ≤ w.length ∧
      ∀ y : Qubits n,
        Maps c y (fun a => xor (y a) (flipMask w (s.map (Sum.elim id y)) a)) := by
  induction w generalizing s with
  | nil =>
    refine ⟨[], by simp, fun y => ?_⟩
    have : (fun a => xor (y a) (flipMask [] (s.map (Sum.elim id y)) a)) = y := by
      funext a; simp [flipMask]
    rw [this]; exact Maps.nil y
  | cons t w ih =>
    cases s with
    | nil =>
      refine ⟨[], by simp, fun y => ?_⟩
      have : (fun a => xor (y a) (flipMask (t :: w) (([] : List (Bool ⊕ Fin n)).map
          (Sum.elim id y)) a)) = y := by
        funext a; simp [flipMask]
      rw [this]; exact Maps.nil y
    | cons v s =>
      have ht : t ∉ w := (List.nodup_cons.1 hw).1
      obtain ⟨c, hc, hcm⟩ := ih s (List.nodup_cons.1 hw).2
        (fun a ha h => hs a (List.mem_cons_of_mem _ ha) (List.mem_cons_of_mem _ h))
      have gate : ∃ (d : QCircuit n) (h : Qubits n → Bool), d.length ≤ 1 ∧ XorsInto d t h ∧
          Ignores h t ∧ ∀ y, h y = Sum.elim id y v := by
        cases v with
        | inl b =>
          cases b
          · exact ⟨[], fun _ => false, by simp, XorsInto.nil t, fun _ _ => rfl, fun _ => rfl⟩
          · exact ⟨[xApp t], fun _ => true, by simp, xApp_xors t, fun _ _ => rfl, fun _ => rfl⟩
        | inr a =>
          have hat : a ≠ t := fun e => hs a (by simp) (by simp [e])
          exact ⟨[cxApp a t hat], fun y => y a, by simp, cxApp_xors a t hat,
            fun y b => by simp [Function.update_of_ne hat], fun _ => rfl⟩
      obtain ⟨d, h, hd, hx, hig, hv⟩ := gate
      refine ⟨d ++ c, by simp only [List.length_append, List.length_cons]; omega, fun y => ?_⟩
      have h1 := hx.maps hig y
      set y1 := Function.update y t (xor (y t) (h y)) with hy1
      have hsrc : s.map (Sum.elim id y1) = s.map (Sum.elim id y) := by
        refine List.map_congr_left fun q hq => ?_
        cases q with
        | inl b => rfl
        | inr a =>
          have : a ≠ t := fun e => hs a (List.mem_cons_of_mem _ hq) (by simp [e])
          simp [hy1, Function.update_of_ne this]
      have h2 := hcm y1
      rw [hsrc] at h2
      have e : (fun a => xor (y a) (flipMask (t :: w) ((v :: s).map (Sum.elim id y)) a)) =
          (fun a => xor (y1 a) (flipMask w (s.map (Sum.elim id y)) a)) := by
        funext a
        rw [List.map_cons, flipMask_cons, ← hv y]
        by_cases hat : a = t
        · subst hat
          rw [flipMask_notMem w _ a ht]
          simp [hy1]
        · simp [hy1, Function.update_of_ne hat, Ne.symm hat]
      rw [e]
      exact h1.append h2

/-! ## Running a circuit on a sub-register -/

/-- The vector on the big register that is `φ` on the wires `e` and the basis state `base`
elsewhere. -/
def lift {k n : ℕ} (e : Fin k ↪ Fin n) (base : Qubits n) (φ : Qubits k → ℂ) : Qubits n → ℂ :=
  fun y => if ∀ a, a ∉ Set.range e → y a = base a then φ (y ∘ e) else 0

lemma embed_lift {k m n : ℕ} (M : Matrix (Qubits m) (Qubits m) ℂ) (w : Fin m ↪ Fin k)
    (e : Fin k ↪ Fin n) (base : Qubits n) (φ : Qubits k → ℂ) :
    embedOp M (w.trans e) *ᵥ lift e base φ = lift e base (embedOp M w *ᵥ φ) := by
  funext y
  rw [embedOp_mulVec]
  have key : ∀ u : Qubits m,
      lift e base φ (Function.extend (w.trans e) u y) =
        if ∀ a, a ∉ Set.range e → y a = base a then φ (Function.extend w u (y ∘ e)) else 0 := by
    intro u
    have off : ∀ a, a ∉ Set.range e → Function.extend (w.trans e) u y a = y a := by
      intro a ha
      refine Function.extend_apply' _ _ _ (fun ⟨i, hi⟩ => ha ⟨w i, hi⟩)
    have on : Function.extend (w.trans e) u y ∘ e = Function.extend w u (y ∘ e) := by
      funext b
      by_cases hb : b ∈ Set.range w
      · obtain ⟨i, rfl⟩ := hb
        rw [w.injective.extend_apply]
        exact (w.trans e).injective.extend_apply u y i
      · rw [Function.extend_apply' _ _ _ hb]
        exact Function.extend_apply' _ _ _ (fun ⟨i, hi⟩ => hb ⟨i, e.injective hi⟩)
    unfold lift
    rw [on]
    refine if_congr ?_ rfl rfl
    constructor
    · intro h a ha; rw [← off a ha]; exact h a ha
    · intro h a ha; rw [off a ha]; exact h a ha
  simp only [key]
  unfold lift
  split_ifs
  · rw [embedOp_mulVec]; rfl
  · simp

/-- A gate placed on the wires `e` of a bigger register. -/
def shiftGate {k n : ℕ} (e : Fin k ↪ Fin n) (g : GateApp smallGates k) : GateApp smallGates n :=
  ⟨g.gate, g.mem, g.wires.trans e⟩

lemma shift_lift {k n : ℕ} (c : QCircuit k) (e : Fin k ↪ Fin n) (base : Qubits n)
    (φ : Qubits k → ℂ) :
    Circuit.unitary (c.map (shiftGate e)) *ᵥ lift e base φ = lift e base (c.unitary *ᵥ φ) := by
  induction c generalizing φ with
  | nil => simp [unitary_nil]
  | cons g c ih =>
    rw [List.map_cons, unitary_cons, unitary_cons, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have : embedOp (shiftGate e g).gate.mat (shiftGate e g).wires *ᵥ lift e base φ =
        lift e base (embedOp g.gate.mat g.wires *ᵥ φ) := embed_lift _ _ _ _ _
    rw [this, ih]

/-! ## Precomposition of a distinguisher -/

lemma loadX_mulVec {n : ℕ} (w : List (Fin n)) (x : Bits) (v : Qubits n → ℂ) (y : Qubits n) :
    (loadX w x *ᵥ v) y = v (fun a => xor (y a) (flipMask w x a)) := by
  have hf : Function.Involutive (fun z : Qubits n => fun a => xor (z a) (flipMask w x a)) := by
    intro z; funext a; simp
  exact permMat_mulVec _ hf v y

/-! ## Wirings: strings whose bits are constants or bits of a netlist output -/

/-- The first `n` input bits. -/
theorem net_inputs (n : ℕ) : Net (fun x => List.ofFn (fun i : Fin n => x i)) n :=
  (Net.ofFn (fun (i : Fin n) x => x i) 1 (fun i => Net.input i)).mono (by omega)

end TightPQRepetition.Main.Dev.Rev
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

end TightPQRepetition.Main.Dev.Prob
end

section
set_option autoImplicit false

/-! Circuit tools: inverses, supports, and XOR-ing a netlist into target wires with clean
ancillas. -/

namespace TightPQRepetition.Main.Dev.L54

open QAlgorithms Matrix TightPQRepetition.Main TightPQRepetition.Main.Dev.Circ
  TightPQRepetition.Main.Dev.Rev TightPQRepetition.Main.Dev.Prob

variable {n : ℕ}

/-! ### Inverses -/

def ginv (g : GateApp smallGates n) : GateApp smallGates n :=
  ⟨⟨g.gate.arity, star g.gate.mat⟩, ⟨g.mem.1, Unitary.star_mem g.mem.2⟩, g.wires⟩

def cinv (c : QCircuit n) : QCircuit n := (c.map ginv).reverse

lemma unitary_cinv (c : QCircuit n) : Circuit.unitary (cinv c) = star (Circuit.unitary c) := by
  induction c with
  | nil => simp [cinv, unitary_nil]
  | cons g c ih =>
    have : cinv (g :: c) = cinv c ++ [ginv g] := by simp [cinv]
    rw [this, unitary_append, unitary_cons, unitary_cons, unitary_nil, one_mul, ih, star_mul]
    congr 1
    exact (embedOp_star _ _).symm

lemma length_cinv (c : QCircuit n) : (cinv c).length = c.length := by simp [cinv]

lemma unitary_star_mul (c : QCircuit n) :
    star (Circuit.unitary c) * Circuit.unitary c = 1 :=
  Matrix.mem_unitaryGroup_iff'.1 (circuit_unitary c)

lemma Maps.inv {c : QCircuit n} {y y' : Qubits n} (h : Maps c y y') : Maps (cinv c) y' y := by
  unfold Maps at *
  rw [unitary_cinv, ← h, Matrix.mulVec_mulVec, unitary_star_mul, Matrix.one_mulVec]

/-! ### Supports -/

/-- Every gate of `c` acts on wires satisfying `P` only. -/
def On (P : Fin n → Prop) (c : QCircuit n) : Prop := ∀ g ∈ c, ∀ a, P (g.wires a)

lemma On.shift {P : Fin n → Prop} {k : ℕ} (e : Fin k ↪ Fin n) (c : QCircuit k)
    (h : ∀ a, P (e a)) : On P (c.map (shiftGate e)) := by
  intro g hg a
  obtain ⟨g', _, rfl⟩ := List.mem_map.1 hg
  exact h _

lemma maps_shift {k : ℕ} (e : Fin k ↪ Fin n) {c : QCircuit k} {z z' : Qubits k} (h : Maps c z z')
    {y y' : Qubits n} (h1 : y ∘ e = z) (h2 : y' ∘ e = z')
    (h3 : ∀ a, a ∉ Set.range e → y' a = y a) : Maps (c.map (shiftGate e)) y y' := by
  have key : ∀ (u : Qubits k) (v : Qubits n), v ∘ e = u → (∀ a, a ∉ Set.range e → v a = y a) →
      lift e y (Pi.single u 1) = Pi.single v 1 := by
    intro u v hu hv
    funext w
    unfold lift
    by_cases hw : w = v
    · subst hw
      rw [if_pos hv, hu, Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hw]
      split_ifs with h4
      · rw [Pi.single_eq_of_ne]
        intro e1
        apply hw
        funext a
        by_cases ha : a ∈ Set.range e
        · obtain ⟨b, rfl⟩ := ha
          exact (congrFun e1 b).trans (congrFun hu b).symm
        · rw [h4 a ha, hv a ha]
      · rfl
  unfold Maps at *
  rw [← key z y h1 (fun _ _ => rfl), shift_lift, h, key z' y' h2 h3]

/-! ### XOR-ing the values of a netlist into target wires -/

lemma flipMask_ofFn {k m : ℕ} (e : Fin m → Fin k) (he : Function.Injective e) (v : Fin m → Bool)
    (a : Fin m) : flipMask (List.ofFn e) (List.ofFn v) (e a) = v a := by
  rw [Bool.eq_iff_iff, flipMask_iff]
  constructor
  · rintro ⟨i, h1, h2⟩
    rw [List.getElem?_ofFn] at h1 h2
    split_ifs at h1 h2 with hi
    have : (⟨i, hi⟩ : Fin m) = a := he (Option.some.inj h1)
    rw [this] at h2
    exact Option.some.inj h2
  · intro h
    exact ⟨a.val, by simp, by simp [h]⟩

/-- On a register of `nx` source, `nt` target and `g` ancilla wires: XOR the values of the netlist
into the targets and return the ancillas to zero. -/
lemma gadget_small (G : (ℕ → Bool) → List Bool) (t : ℕ) (hG : Net G t) (nx nt : ℕ) :
    ∃ g : ℕ, g ≤ t ∧ ∃ c : QCircuit (nx + g + nt), c.length ≤ 18 * t + nt ∧
      ∀ y : Qubits (nx + g + nt), (∀ k : Fin g, y (Fin.castAdd nt (Fin.natAdd nx k)) = false) →
        Maps c y (Function.extend (Fin.natAdd (nx + g))
          (fun j => xor (y (Fin.natAdd (nx + g) j))
            ((G (inpOf (fun i => Fin.castAdd nt (Fin.castAdd g i)) y)).getD j.val false)) y) := by
  classical
  obtain ⟨gs, ps, hlen, hps, hFx⟩ := hG
  refine ⟨gs.length, hlen, ?_⟩
  set g := gs.length with hg
  let iw : Fin nx → Fin (nx + g) := Fin.castAdd g
  let aw : Fin gs.length → Fin (nx + g) := Fin.natAdd nx
  have haw : Function.Injective aw := Fin.natAdd_injective _ _
  have hd : ∀ i k, iw i ≠ aw k := fun i k h => by
    have := congrArg Fin.val h
    simp only [iw, aw, Fin.val_castAdd, Fin.val_natAdd] at this
    have := i.2
    omega
  obtain ⟨s, hs, hsim⟩ := exists_sim iw gs aw haw hd
  let e1 : Fin (nx + g) ↪ Fin (nx + g + nt) := Fin.castAddEmb nt
  let tg : Fin nt → Fin (nx + g + nt) := Fin.natAdd (nx + g)
  let w : List (Fin (nx + g + nt)) := List.ofFn tg
  let src : ℕ → Bool ⊕ Fin (nx + g + nt) := fun p =>
    if h : p < gs.length then Sum.inr (e1 (aw ⟨p, h⟩)) else Sum.inl false
  let srcs : List (Bool ⊕ Fin (nx + g + nt)) :=
    List.ofFn fun j : Fin nt => if h : j.val < ps.length then src ps[j.val] else Sum.inl false
  have htg : Function.Injective tg := Fin.natAdd_injective _ _
  have he1_tg : ∀ (a : Fin (nx + g)) (j : Fin nt), e1 a ≠ tg j := fun a j h => by
    have := congrArg Fin.val h
    change a.val = nx + g + j.val at this
    have := a.2
    omega
  have hw : w.Nodup := List.nodup_ofFn.2 htg
  have hsrc : ∀ a, Sum.inr a ∈ srcs → a ∉ w := by
    intro a ha haw'
    obtain ⟨j, hj⟩ := List.mem_ofFn.1 ha
    obtain ⟨j', hj'⟩ := List.mem_ofFn.1 haw'
    split_ifs at hj with h
    simp only [src] at hj
    split_ifs at hj with h'
    exact he1_tg _ j' ((Sum.inr.inj hj).trans hj'.symm)
  obtain ⟨l, hl, hload⟩ := exists_xorLoad w srcs hw hsrc
  refine ⟨s.map (shiftGate e1) ++ l ++ cinv (s.map (shiftGate e1)), ?_, fun y hy => ?_⟩
  · have : l.length ≤ nt := by simpa [w] using hl
    simp only [List.length_append, length_cinv, List.length_map]
    omega
  have hz : ∀ k, (y ∘ e1) (aw k) = false := fun k => hy k
  obtain ⟨z1, m1, k1, v1⟩ := hsim (y ∘ e1) hz
  have inp_eq : inpOf iw (y ∘ e1) = inpOf (fun i => Fin.castAdd nt (Fin.castAdd g i)) y := rfl
  set O := G (inpOf (fun i => Fin.castAdd nt (Fin.castAdd g i)) y) with hO
  set y' := Function.extend tg (fun j => xor (y (tg j)) (O.getD j.val false)) y with hy'
  have y'_off : ∀ a : Fin (nx + g), y' (e1 a) = y (e1 a) := fun a => by
    rw [hy', Function.extend_apply' _ _ _ (fun ⟨j, hj⟩ => he1_tg a j hj.symm)]
  have y'_tg : ∀ j, y' (tg j) = xor (y (tg j)) (O.getD j.val false) := fun j => by
    rw [hy', htg.extend_apply]
  have notin : ∀ a, a ∉ Set.range e1 → ∃ j, a = tg j := by
    intro a ha
    induction a using Fin.addCases with
    | left a => exact absurd ⟨a, rfl⟩ ha
    | right j => exact ⟨j, rfl⟩
  -- compute
  set y1 := Function.extend e1 z1 y with hy1
  have y1_e : ∀ a, y1 (e1 a) = z1 a := fun a => by rw [hy1, e1.injective.extend_apply]
  have y1_tg : ∀ j, y1 (tg j) = y (tg j) := fun j => by
    rw [hy1, Function.extend_apply' _ _ _ (fun ⟨a, ha⟩ => he1_tg a j ha)]
  have M1 : Maps (s.map (shiftGate e1)) y y1 :=
    maps_shift e1 m1 rfl (funext y1_e) (fun a ha => Function.extend_apply' _ _ _ ha)
  -- load
  set y2 := Function.extend e1 z1 y' with hy2
  have y2_e : ∀ a, y2 (e1 a) = z1 a := fun a => by rw [hy2, e1.injective.extend_apply]
  have y2_tg : ∀ j, y2 (tg j) = y' (tg j) := fun j => by
    rw [hy2, Function.extend_apply' _ _ _ (fun ⟨a, ha⟩ => he1_tg a j ha)]
  have M2 : Maps l y1 y2 := by
    have hval : srcs.map (Sum.elim id y1) = List.ofFn fun j : Fin nt => O.getD j.val false := by
      simp only [srcs, List.map_ofFn]
      refine congrArg List.ofFn (funext fun j => ?_)
      have hOx : O = ps.map fun p =>
          (vals (inpOf (fun i => Fin.castAdd nt (Fin.castAdd g i)) y) gs).getD p false := hFx _
      simp only [Function.comp]
      split_ifs with h
      · have hp : ps[j.val] < gs.length := hps _ (List.getElem_mem h)
        simp only [src, dif_pos hp, Sum.elim_inr]
        rw [y1_e, v1 ⟨_, hp⟩, inp_eq, hOx, List.getD_eq_getElem (ps.map _) _ (by simpa using h),
          List.getElem_map]
      · simp only [Sum.elim_inl, id]
        rw [hOx, List.getD_eq_default _ _ (by simpa using h)]
    have := hload y1
    rw [hval] at this
    have e : (fun a => xor (y1 a) (flipMask w (List.ofFn fun j : Fin nt => O.getD j.val false) a))
        = y2 := by
      funext a
      by_cases ha : a ∈ Set.range e1
      · obtain ⟨b, rfl⟩ := ha
        have : flipMask w (List.ofFn fun j : Fin nt => O.getD j.val false) (e1 b) = false := by
          refine flipMask_notMem _ _ _ (fun h => ?_)
          obtain ⟨j, hj⟩ := List.mem_ofFn.1 h
          exact he1_tg b j hj.symm
        rw [this, Bool.xor_false, y1_e, y2_e]
      · obtain ⟨j, rfl⟩ := notin a ha
        rw [flipMask_ofFn tg htg, y1_tg, y2_tg, y'_tg]
    rwa [e] at this
  -- uncompute
  have M3 : Maps (cinv (s.map (shiftGate e1))) y2 y' := by
    apply Maps.inv
    have e : y' ∘ e1 = y ∘ e1 := funext y'_off
    exact maps_shift e1 m1 e (funext y2_e) (fun a ha => Function.extend_apply' _ _ _ ha)
  exact (M1.append M2).append M3

/-- **The XOR gadget.** Sources `src`, targets `tgt` and ancillas `scr` are disjoint wires of a
big register. -/
lemma gadget (G : (ℕ → Bool) → List Bool) (t : ℕ) (hG : Net G t) {nx nt S : ℕ} (ht : t ≤ S)
    (src : Fin nx ↪ Fin n) (tgt : Fin nt ↪ Fin n) (scr : Fin S ↪ Fin n)
    (h1 : ∀ i j, src i ≠ tgt j) (h2 : ∀ i k, src i ≠ scr k) (h3 : ∀ j k, tgt j ≠ scr k) :
    ∃ c : QCircuit n, c.length ≤ 18 * t + nt ∧
      On (fun a => a ∈ Set.range src ∨ a ∈ Set.range tgt ∨ a ∈ Set.range scr) c ∧
      ∀ y : Qubits n, (∀ k, y (scr k) = false) →
        Maps c y (Function.extend tgt
          (fun j => xor (y (tgt j)) ((G (inpOf src y)).getD j.val false)) y) := by
  classical
  obtain ⟨g, hg, c, hc, hm⟩ := gadget_small G t hG nx nt
  let f : Fin (nx + g + nt) → Fin n :=
    Fin.append (Fin.append src (fun k : Fin g => scr (Fin.castLE (hg.trans ht) k))) tgt
  have f1 : ∀ i, f (Fin.castAdd nt (Fin.castAdd g i)) = src i := fun i => by
    simp only [f, Fin.append_left]
  have f2 : ∀ k, f (Fin.castAdd nt (Fin.natAdd nx k)) = scr (Fin.castLE (hg.trans ht) k) :=
    fun k => by simp only [f, Fin.append_left, Fin.append_right]
  have f3 : ∀ j, f (Fin.natAdd (nx + g) j) = tgt j := fun j => by
    simp only [f, Fin.append_right]
  have hf : Function.Injective f := by
    have inj1 : Function.Injective
        (Fin.append src (fun k : Fin g => scr (Fin.castLE (hg.trans ht) k))) :=
      Fin.append_injective_iff.2 ⟨src.injective,
        fun a b h => Fin.castLE_injective _ (scr.injective h), fun i k => h2 i _⟩
    refine Fin.append_injective_iff.2 ⟨inj1, tgt.injective, fun a j => ?_⟩
    induction a using Fin.addCases with
    | left i => rw [Fin.append_left]; exact h1 i j
    | right k => rw [Fin.append_right]; exact (h3 j _).symm
  let e : Fin (nx + g + nt) ↪ Fin n := ⟨f, hf⟩
  have range : ∀ a, e a ∈ Set.range src ∨ e a ∈ Set.range tgt ∨ e a ∈ Set.range scr := by
    intro a
    change f a ∈ Set.range src ∨ f a ∈ Set.range tgt ∨ f a ∈ Set.range scr
    induction a using Fin.addCases with
    | left a =>
      induction a using Fin.addCases with
      | left i => exact Or.inl ⟨i, (f1 i).symm⟩
      | right k => exact Or.inr (Or.inr ⟨_, (f2 k).symm⟩)
    | right j => exact Or.inr (Or.inl ⟨j, (f3 j).symm⟩)
  refine ⟨c.map (shiftGate e), by simpa using hc, On.shift e c range, fun y hy => ?_⟩
  set y' := Function.extend tgt
    (fun j => xor (y (tgt j)) ((G (inpOf src y)).getD j.val false)) y with hy'
  have z0 : ∀ k : Fin g, (y ∘ e) (Fin.castAdd nt (Fin.natAdd nx k)) = false := fun k => by
    show y (f _) = false
    rw [f2]; exact hy _
  have inp_eq : inpOf (fun i => Fin.castAdd nt (Fin.castAdd g i)) (y ∘ e) = inpOf src y := by
    funext i
    unfold inpOf
    split_ifs with h
    · show y (f _) = _
      rw [f1]
    · rfl
  have y'_tg : ∀ j, y' (tgt j) = xor (y (tgt j)) ((G (inpOf src y)).getD j.val false) :=
    fun j => by rw [hy', tgt.injective.extend_apply]
  have y'_off : ∀ a, (∀ j, tgt j ≠ a) → y' a = y a := fun a ha => by
    rw [hy', Function.extend_apply' _ _ _ (fun ⟨j, hj⟩ => ha j hj)]
  refine maps_shift e (hm (y ∘ e) z0) rfl ?_ ?_
  · funext a
    rw [inp_eq]
    show y' (f a) = _
    induction a using Fin.addCases with
    | left a =>
      have hne : ∀ j : Fin nt, Fin.natAdd (nx + g) j ≠ Fin.castAdd nt a := fun j h => by
        have := congrArg Fin.val h
        simp only [Fin.val_natAdd, Fin.val_castAdd] at this
        have := a.2
        omega
      rw [Function.extend_apply' _ _ _ (fun ⟨j, hj⟩ => hne j hj)]
      refine y'_off _ (fun j h => ?_)
      have := hf (show f (Fin.natAdd (nx + g) j) = f (Fin.castAdd nt a) by rw [f3]; exact h)
      exact hne j this
    | right j =>
      rw [(Fin.natAdd_injective _ _).extend_apply, f3, y'_tg]
      show xor (y (tgt j)) _ = xor (y (f _)) _
      rw [f3]
  · intro a ha
    exact y'_off a (fun j h => ha ⟨Fin.natAdd (nx + g) j, (f3 j).trans h⟩)

end TightPQRepetition.Main.Dev.L54
end

section
set_option autoImplicit false

/-! Linear-algebra part of Lemma 4.3: the sample register, the returned state, the reflection
oracle and the trace-distance bound. -/

namespace TightPQRepetition.Main.Dev.L43

open QAlgorithms Matrix TightPQRepetition.Main TightPQRepetition.Main.Dev.Rev
open scoped ComplexConjugate ComplexOrder

/-! ## Sums over registers -/

@[simp] lemma sliceO_assemble {c L i : ℕ} (o : Qubits 1) (r : Qubits c) (e : Qubits L)
    (x : Qubits i) : sliceO (assemble o r e x) = o := by
  funext a; simp [sliceO, assemble]

@[simp] lemma sliceR_assemble {c L i : ℕ} (o : Qubits 1) (r : Qubits c) (e : Qubits L)
    (x : Qubits i) : sliceR (assemble o r e x) = r := by
  funext a; simp only [sliceR, assemble, Fin.append_left, Fin.append_right]

@[simp] lemma sliceE_assemble {c L i : ℕ} (o : Qubits 1) (r : Qubits c) (e : Qubits L)
    (x : Qubits i) : sliceE (assemble o r e x) = e := by
  funext a; simp only [sliceE, assemble, Fin.append_left, Fin.append_right]

@[simp] lemma sliceI_assemble {c L i : ℕ} (o : Qubits 1) (r : Qubits c) (e : Qubits L)
    (x : Qubits i) : sliceI (assemble o r e x) = x := by
  funext a; simp only [sliceI, assemble, Fin.append_right]

/-! ## The sample state -/

/-! ## The returned state -/

/-! ## The reflection oracle -/

/-- The wires `ORE`. -/
def ore {c L : ℕ} (o : Qubits 1) (r : Qubits c) (e : Qubits L) : Qubits (1 + c + L) :=
  Fin.append (Fin.append o r) e

@[simp] lemma oreFlag_ore {c L : ℕ} (o : Qubits 1) (r : Qubits c) (e : Qubits L) :
    oreFlag (ore o r e) = o 0 := by
  simp only [oreFlag, ore, Fin.append_left]

@[simp] lemma oreCoins_ore {c L : ℕ} (o : Qubits 1) (r : Qubits c) (e : Qubits L) :
    oreCoins (ore o r e) = r := by
  funext a; simp only [oreCoins, ore, Fin.append_left, Fin.append_right]

@[simp] lemma oreSample_ore {c L : ℕ} (o : Qubits 1) (r : Qubits c) (e : Qubits L) :
    oreSample (ore o r e) = e := by
  funext a; simp only [oreSample, ore, Fin.append_right]

/-! ## The trace distance bound -/

end TightPQRepetition.Main.Dev.L43
end

section
set_option autoImplicit false

/-! Circuit part of Lemma 4.3: register splitting, gadgets and the layout of the two distinguishers. -/

namespace TightPQRepetition.Main.Dev.L43

open QAlgorithms Matrix TightPQRepetition.Main TightPQRepetition.Main.Dev.Rev
open TightPQRepetition.Main.Dev.Prob
open scoped ComplexConjugate ComplexOrder

/-! ## Splitting a big register into an old part and a new part -/

section Join
variable {n m N : ℕ} (h : n + m = N)

def join (z : Qubits n) (x : Qubits m) : Qubits N := fun a => Fin.append z x (Fin.cast h.symm a)

def el : Fin n ↪ Fin N :=
  ⟨fun a => Fin.cast h (Fin.castAdd m a), fun a b e => by
    have := congrArg Fin.val e
    simp at this
    exact Fin.ext this⟩

def er : Fin m ↪ Fin N :=
  ⟨fun a => Fin.cast h (Fin.natAdd n a), fun a b e => by
    have := congrArg Fin.val e
    simp at this
    exact Fin.ext this⟩

@[simp] lemma join_el (z : Qubits n) (x : Qubits m) (a : Fin n) : join h z x (el h a) = z a := by
  subst h; exact Fin.append_left z x a

@[simp] lemma join_er (z : Qubits n) (x : Qubits m) (k : Fin m) : join h z x (er h k) = x k := by
  subst h; exact Fin.append_right z x k

end Join

/-! ## Oracle circuits -/

section Lift
variable {r : ℕ} {a : Fin r → ℕ} {n m N : ℕ} (h : n + m = N)

end Lift

/-! ## Reversible gadgets -/

section Gadgets
variable {N : ℕ}

/-! ### Gates that stay off the coin wires -/

end Gadgets

/-! ## The layout of the new circuits -/

section Layout
variable (c L i : ℕ)

lemma hsize : OREIWires c L i + (i + 6) = OREIWires c L (i + (i + 6)) := Nat.add_assoc _ _ _

abbrev Big := OREIWires c L (i + (i + 6))

def oA : Fin (OREIWires c L i) := Fin.castAdd i (Fin.castAdd L (Fin.castAdd c 0))
def iA (j : Fin i) : Fin (OREIWires c L i) := Fin.natAdd (1 + c + L) j

def wO : Fin (Big c L i) := el (hsize c L i) (oA c L i)
def wI (j : Fin i) : Fin (Big c L i) := el (hsize c L i) (iA c L i j)

def kB : Fin (i + 6) := ⟨0, by omega⟩
def kO : Fin (i + 6) := ⟨1, by omega⟩
def kI (j : Fin i) : Fin (i + 6) := ⟨2 + j.val, by omega⟩
def kB' : Fin (i + 6) := ⟨2 + i, by omega⟩
def kK : Fin (i + 6) := ⟨3 + i, by omega⟩
def kT : Fin (i + 6) := ⟨4 + i, by omega⟩
def kW : Fin (i + 6) := ⟨5 + i, by omega⟩

abbrev X (k : Fin (i + 6)) : Fin (Big c L i) := er (hsize c L i) k

@[simp] lemma oA_val : (oA c L i).val = 0 := rfl
@[simp] lemma iA_val (j : Fin i) : (iA c L i j).val = 1 + c + L + j.val := rfl
@[simp] lemma wO_val : (wO c L i).val = 0 := rfl
@[simp] lemma wI_val (j : Fin i) : (wI c L i j).val = 1 + c + L + j.val := rfl
@[simp] lemma X_val (k : Fin (i + 6)) : (X c L i k).val = 1 + c + L + i + k.val := rfl

/-! ### The circuits -/

/-! ### The auxiliary register -/

def xP (x : Qubits (i + 6)) : Qubits 1 × Qubits i := (fun _ => x (kO i), fun j => x (kI i j))

def xmk (b : Bool) (p : Qubits 1 × Qubits i) (b' k t w : Bool) : Qubits (i + 6) := fun a =>
  if a.val = 0 then b else if a.val = 1 then p.1 0
  else if h : a.val < 2 + i then
    if h2 : 2 ≤ a.val then p.2 ⟨a.val - 2, by omega⟩ else false
  else if a.val = 2 + i then b' else if a.val = 3 + i then k
  else if a.val = 4 + i then t else w

@[simp] lemma xmk_B (b p b' k t w) : xmk i b p b' k t w (kB i) = b := by simp [xmk, kB]
@[simp] lemma xmk_O (b p b' k t w) : xmk i b p b' k t w (kO i) = p.1 0 := by simp [xmk, kO]
@[simp] lemma xmk_I (b p b' k t w) (j : Fin i) : xmk i b p b' k t w (kI i j) = p.2 j := by
  have h1 : ¬ (2 + j.val = 1) := by omega
  simp [xmk, kI, h1]
@[simp] lemma xmk_B' (b p b' k t w) : xmk i b p b' k t w (kB' i) = b' := by
  have h1 : ¬ (2 + i = 1) := by omega
  simp [xmk, kB', h1]
@[simp] lemma xmk_K (b p b' k t w) : xmk i b p b' k t w (kK i) = k := by
  have h1 : ¬ (3 + i = 1) := by omega
  have h2 : ¬ (3 + i < 2 + i) := by omega
  have h3 : ¬ (3 + i = 2 + i) := by omega
  simp [xmk, kK, h1, h2, h3]
@[simp] lemma xmk_T (b p b' k t w) : xmk i b p b' k t w (kT i) = t := by
  have h1 : ¬ (4 + i = 1) := by omega
  have h2 : ¬ (4 + i < 2 + i) := by omega
  have h3 : ¬ (4 + i = 2 + i) := by omega
  have h4 : ¬ (4 + i = 3 + i) := by omega
  simp [xmk, kT, h1, h2, h3, h4]
@[simp] lemma xmk_W (b p b' k t w) : xmk i b p b' k t w (kW i) = w := by
  have h1 : ¬ (5 + i = 1) := by omega
  have h2 : ¬ (5 + i < 2 + i) := by omega
  have h3 : ¬ (5 + i = 2 + i) := by omega
  have h4 : ¬ (5 + i = 3 + i) := by omega
  have h5 : ¬ (5 + i = 4 + i) := by omega
  simp [xmk, kW, h1, h2, h3, h4, h5]

@[simp] lemma xP_xmk (b p b' k t w) : xP i (xmk i b p b' k t w) = p := by
  refine Prod.ext ?_ ?_
  · funext a; rw [Subsingleton.elim a 0]; simp [xP]
  · funext j; simp [xP]

/-! ### The swap of the two copies -/

end Layout

end TightPQRepetition.Main.Dev.L43
end

section
set_option autoImplicit false

/-! The oracle circuit of one attempt of Algorithm 1 and its action. -/

namespace TightPQRepetition.Main.Dev.L54

open QAlgorithms Matrix TightPQRepetition.Main TightPQRepetition.Main.Dev.Circ
  TightPQRepetition.Main.Dev.Rev TightPQRepetition.Main.Dev.Prob
  TightPQRepetition.Main.Dev.L56
open scoped ComplexConjugate Classical ComplexOrder

/-! ### Concatenation of fixed-length registers -/

section Cat

variable {m : ℕ} (nl : Fin m → ℕ)

end Cat

/-! ### The registers -/

variable (x : RedCtx) (S : ℕ)

abbrev ii : ℕ := x.B.n + 1 + S

def mkI (w : x.Wq) (a : Bool) : Qubits (ii x S) :=
  Fin.append (Fin.append w (fun _ : Fin 1 => a)) (fun _ : Fin S => false)

def iW (a : Fin x.B.n) : Fin (ii x S) := Fin.castAdd S (Fin.castAdd 1 a)
def iA : Fin (ii x S) := Fin.castAdd S (Fin.natAdd x.B.n (0 : Fin 1))
def iS (k : Fin S) : Fin (ii x S) := Fin.natAdd (x.B.n + 1) k

@[simp] lemma mkI_W (w : x.Wq) (a : Bool) (b : Fin x.B.n) : mkI x S w a (iW x S b) = w b := by
  simp only [mkI, iW, Fin.append_left]
@[simp] lemma mkI_A (w : x.Wq) (a : Bool) : mkI x S w a (iA x S) = a := by
  simp only [mkI, iA, Fin.append_left, Fin.append_right]
@[simp] lemma mkI_S (w : x.Wq) (a : Bool) (k : Fin S) : mkI x S w a (iS x S k) = false := by
  simp only [mkI, iS, Fin.append_right]

/-! ### Realizing operators by circuits -/

/-! The three kinds of action. -/

/-! ### The prover's unitaries -/

variable (rv : x.RVer)

/-- Netlists for the joint queries and the acceptance test, and the facts about `B` used. -/
structure Nets where
  tq : ℕ
  Gq : Fin x.m → (ℕ → Bool) → List Bool
  netq : ∀ l, Net (Gq l) tq
  valq : ∀ (l : Fin x.m) (e : Qubits (x.eLen l)) (w : x.Wq),
    Gq l (inp (toBits e ++ toBits w)) =
      List.ofFn fun p : Fin (x.B.stepAt l).inW.length => (x.fullQuery rv (toBits e) l w).getD p false
  bq : ∀ l : Fin x.m, tq + x.eLen l + x.B.n ≤ S
  ta : ℕ
  Ga : (ℕ → Bool) → List Bool
  neta : Net Ga ta
  vala : ∀ w : x.Wq, Ga (inp (toBits w)) = [decide ((x.otherAccepts rv w : ℤ) = (x.t' : ℤ) - 1)]
  ba : ta ≤ S

variable (N : Nets x S rv) {c0 : ℝ} (hS : x.Standing c0)

/-! The query written by a round does not depend on the wires it is written into. -/

include hS in
lemma flip_query (l : Fin x.m) (e : Bits) (w w' : x.Wq)
    (h : ∀ a, a ∉ (x.B.stepAt l).inW → w' a = w a) :
    x.fullQuery rv e l w' = x.fullQuery rv e l w := by
  obtain ⟨_, _, _, _, hd⟩ := hS.normal
  refine fullQuery_congr x rv e l w' w fun a ha => ?_
  unfold RedCtx.zAt
  refine List.map_congr_left fun b hb => h b ?_
  have ha' : a < x.m := lt_trans ha l.2
  exact (hd l a l.2 ha' (ne_of_gt ha) b hb).2.1

lemma stepAt_mem (l : Fin x.m) (hS : x.Standing c0) : x.B.stepAt l ∈ x.B.steps := by
  have hl : l.val < x.B.steps.length := by rw [hS.normal.2.1]; exact l.2
  unfold Strategy.stepAt
  rw [List.getD_eq_getElem _ _ hl]
  exact List.getElem_mem hl

/-! ### The acceptance test -/

def test (w : x.Wq) : Bool := decide ((x.otherAccepts rv w : ℤ) = (x.t' : ℤ) - 1)

lemma flat_cNot (P : Matrix x.Sp x.Sp ℂ) (g : x.Tp → ℂ) (s : x.Sp) (o : Fin 2) :
    ∑ t', flatten (cNot P) (s, o) t' * g t'
      = (∑ s', (1 - P) s s' * g (s', o)) + ∑ s', P s s' * g (s', o.rev) := by
  have : ∀ s' o', flatten (cNot P) (s, o) (s', o')
      = if o' = o then (1 - P) s s' else P s s' := by
    intro s' o'
    fin_cases o <;> fin_cases o' <;> rfl
  rw [Fintype.sum_prod_type]
  simp only [this]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s' _ => ?_
  rw [Fin.sum_univ_two]
  fin_cases o
  · rfl
  · exact add_comm _ _

/-! ### The oracle and the gates on `O` -/

/-! ### The rotation circuit -/

end TightPQRepetition.Main.Dev.L54
end

section
set_option autoImplicit false

/-! Algorithm 1, logical layer: the success of the hybrid `H₀` written with pure states. -/

namespace TightPQRepetition.Main.Dev.T51Q

open QAlgorithms Matrix TightPQRepetition.Main
open scoped ComplexConjugate Classical

variable (x : RedCtx)

/-- The squared norm of a vector. -/
noncomputable def nsq {α : Type} [Fintype α] (ψ : α → ℂ) : ℝ := ∑ t, ‖ψ t‖ ^ 2

/-- `|ψ⟩⟨ψ|`. -/
def outer {α : Type} (ψ : α → ℂ) : Matrix α α ℂ := Matrix.of fun a b => ψ a * conj (ψ b)

lemma weight_outer {α : Type} [Fintype α] (ψ : α → ℂ) : RedCtx.weight (outer ψ) = nsq ψ := by
  unfold RedCtx.weight nsq Matrix.trace
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [Matrix.diag_apply, outer, Matrix.of_apply]
  rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

lemma conjOp_outer {α : Type} [Fintype α] (A : Matrix α α ℂ) (ψ : α → ℂ) :
    RedCtx.conjOp A (outer ψ) = outer (A *ᵥ ψ) := by
  ext i j
  unfold RedCtx.conjOp outer
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply, Matrix.mulVec,
    dotProduct]
  rw [map_sum, Finset.sum_mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [map_mul, RCLike.star_def]
  ring

/-- Success of a law under the payoff `V`. -/
noncomputable def succL (V : x.Out → ℝ) (p : x.Law) : ℝ := ∑ o, p (some o) * V o

lemma succL_add (V : x.Out → ℝ) (p q : x.Law) : succL x V (p + q) = succL x V p + succL x V q := by
  simp only [succL, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma succL_zero (V : x.Out → ℝ) : succL x V 0 = 0 := by simp [succL]

lemma succL_smul (V : x.Out → ℝ) (a : ℝ) (p : x.Law) : succL x V (a • p) = a * succL x V p := by
  simp only [succL, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

lemma succL_sum {ι : Type} (V : x.Out → ℝ) (s : Finset ι) (p : ι → x.Law) :
    succL x V (∑ i ∈ s, p i) = ∑ i ∈ s, succL x V (p i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [succL_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, succL_add, ih]

lemma succL_abort (V : x.Out → ℝ) (w : ℝ) : succL x V (x.abortLaw w) = 0 := by
  simp [succL, RedCtx.abortLaw]

lemma conjOp_add' {α : Type} [Fintype α] (A ρ σ : Matrix α α ℂ) :
    RedCtx.conjOp A (ρ + σ) = RedCtx.conjOp A ρ + RedCtx.conjOp A σ := by
  simp only [RedCtx.conjOp, Matrix.mul_add, Matrix.add_mul]

lemma weight_add' {α : Type} [Fintype α] (ρ σ : Matrix α α ℂ) :
    RedCtx.weight (ρ + σ) = RedCtx.weight ρ + RedCtx.weight σ := by
  simp [RedCtx.weight, Matrix.trace_add]

lemma discard_add (ρ σ : Matrix x.Tp x.Tp ℂ) :
    x.discardRE (ρ + σ) = x.discardRE ρ + x.discardRE σ := by
  ext a b
  simp only [RedCtx.discardRE, Matrix.of_apply, Matrix.add_apply, Finset.sum_add_distrib]

lemma append_add (ρ σ : Matrix x.WO x.WO ℂ) (φ : EuclideanSpace ℂ x.RE) :
    x.appendRE (ρ + σ) φ = x.appendRE ρ φ + x.appendRE σ φ := by
  ext a b
  simp only [RedCtx.appendRE, Matrix.of_apply, Matrix.add_apply, add_mul]

lemma tail_add (V : x.Out → ℝ) (rq : Qubits (x.V.coins x.lam)) (rv : x.RVer) (f : ℕ) :
    ∀ (rnd : Fin x.m) (acc : x.Partial) (ans : List Bits) (ρ σ : Matrix x.Tp x.Tp ℂ),
      succL x V (x.tail rq rv f rnd acc ans (ρ + σ))
        = succL x V (x.tail rq rv f rnd acc ans ρ) + succL x V (x.tail rq rv f rnd acc ans σ) := by
  induction f with
  | zero => intros; simp [RedCtx.tail, succL_zero]
  | succ f ih =>
    intro rnd acc ans ρ σ
    simp only [RedCtx.tail]
    simp only [succL_add, succL_abort, zero_add, succL_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => ?_
    split_ifs with h
    · simp only [succL_add, succL_abort, zero_add, conjOp_add', discard_add, append_add, ih]
    · simp only [conjOp_add', weight_add', Pi.single_add, succL_add]

lemma tail_zero_rho (V : x.Out → ℝ) (rq : Qubits (x.V.coins x.lam)) (rv : x.RVer) (f : ℕ)
    (rnd : Fin x.m) (acc : x.Partial) (ans : List Bits) :
    succL x V (x.tail rq rv f rnd acc ans 0) = 0 := by
  have := tail_add x V rq rv f rnd acc ans 0 0
  rw [add_zero] at this
  linarith

lemma tail_sum {ι : Type} (V : x.Out → ℝ) (rq : Qubits (x.V.coins x.lam)) (rv : x.RVer) (f : ℕ)
    (rnd : Fin x.m) (acc : x.Partial) (ans : List Bits) (s : Finset ι)
    (ρ : ι → Matrix x.Tp x.Tp ℂ) :
    succL x V (x.tail rq rv f rnd acc ans (∑ i ∈ s, ρ i))
      = ∑ i ∈ s, succL x V (x.tail rq rv f rnd acc ans (ρ i)) := by
  classical
  induction s using Finset.induction with
  | empty => simp [tail_zero_rho]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, tail_add, ih]

/-! ### The pure-state recursion -/

/-- The component of `χ` with discarded registers `y`, with `φ` appended. -/
noncomputable def appV (χ : x.Tp → ℂ) (y : x.RE) (φ : EuclideanSpace ℂ x.RE) : x.Tp → ℂ :=
  fun t => χ ((t.1.1, y), t.2) * φ t.1.2

lemma append_discard (χ : x.Tp → ℂ) (φ : EuclideanSpace ℂ x.RE) :
    x.appendRE (x.discardRE (outer χ)) φ = ∑ y : x.RE, outer (appV x χ y φ) := by
  ext a b
  rw [Matrix.sum_apply]
  simp only [RedCtx.appendRE, RedCtx.discardRE, outer, appV, Matrix.of_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [map_mul]
  ring

/-- Rotation, test of the dummy, discarding, appending the real state and rotating back. -/
noncomputable def preV (rv : x.RVer) (ℓ : Fin x.m) (q prev : Bits) (ψ : x.Tp → ℂ) (y : x.RE) :
    x.Tp → ℂ :=
  (x.rot (x.projRE (x.encState ℓ q prev)) (x.piAcc rv ℓ))ᴴ *ᵥ
    appV x (x.lift (x.projRE (x.encZero ℓ prev)) *ᵥ
      (x.rot (x.projRE (x.encZero ℓ prev)) (x.piAcc rv ℓ) *ᵥ ψ)) y (x.encState ℓ q prev)

/-- Acceptance test, prover's unitary and measurement. -/
noncomputable def Kop (rv : x.RVer) (rnd : Fin x.m) (a : Qubits (x.rLen rnd))
    (b : Qubits (x.eLen rnd)) (c : Qubits (x.B.outLen rnd)) (ψ : x.Tp → ℂ) : x.Tp → ℂ :=
  x.lift (x.measOp rnd a b c) *ᵥ (x.lift (x.uVer rv rnd) *ᵥ (x.lift (x.piAcc rv rnd) *ᵥ ψ))

/-- The answer sent to the external verifier. -/
def ansOf (lam : ℕ) (a c : Bits) : Bits := x.E.dec lam (x.skOf a) (coordMsg 0 c)

noncomputable def Gs (V : x.Rr → x.Zs → ℝ) (rq : Qubits (x.V.coins x.lam)) (rv : x.RVer) :
    ℕ → (rnd : Fin x.m) → x.Rr → x.Zs → List Bits → (x.Tp → ℂ) → ℝ
  | 0, _, _, _, _, _ => 0
  | f + 1, rnd, A, C, ans, ψ =>
    ∑ a : Qubits (x.rLen rnd), ∑ b : Qubits (x.eLen rnd), ∑ c : Qubits (x.B.outLen rnd),
      if h : (rnd : ℕ) + 1 < x.m then
        ∑ y : x.RE, Gs V rq rv f ⟨(rnd : ℕ) + 1, h⟩ (Function.update A rnd a)
          (Function.update C rnd c) (ans ++ [ansOf x x.lam (toBits a) (toBits c)])
          (preV x rv ⟨(rnd : ℕ) + 1, h⟩
            (x.V.query x.lam (toBits rq) ((rnd : ℕ) + 1)
              (ans ++ [ansOf x x.lam (toBits a) (toBits c)]))
            (x.skOf (toBits a)) (Kop x rv rnd a b c ψ) y)
      else V (Function.update A rnd a) (Function.update C rnd c) * nsq (Kop x rv rnd a b c ψ)

lemma tail_eq_Gs (V : x.Out → ℝ) (V' : x.Rr → x.Zs → ℝ) (rq : Qubits (x.V.coins x.lam))
    (rv : x.RVer) (hV : ∀ (A : x.Rr) (E : x.Ee) (C : x.Zs), V (rq, rv, A, E, C) = V' A C) (f : ℕ) :
    ∀ (rnd : Fin x.m) (acc : x.Partial) (ans : List Bits) (ψ : x.Tp → ℂ),
      succL x V (x.tail rq rv f rnd acc ans (outer ψ))
        = Gs x V' rq rv f rnd acc.1 acc.2.2 ans ψ := by
  induction f with
  | zero => intros; simp [RedCtx.tail, succL_zero, Gs]
  | succ f ih =>
    intro rnd acc ans ψ
    simp only [RedCtx.tail, Gs]
    simp only [succL_add, succL_abort, zero_add, succL_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => ?_
    split_ifs with h
    · simp only [succL_add, succL_abort, zero_add, conjOp_outer, append_discard]
      rw [show ∀ (M : Matrix x.Tp x.Tp ℂ) (g : x.RE → x.Tp → ℂ),
          RedCtx.conjOp M (∑ y, outer (g y)) = ∑ y, outer (M *ᵥ g y) from fun M g => by
        simp only [← conjOp_outer, RedCtx.conjOp, Matrix.mul_sum, Matrix.sum_mul]]
      rw [tail_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      exact ih _ _ _ _
    · simp only [conjOp_outer, weight_outer]
      unfold succL
      rw [Finset.sum_eq_single (rq, rv, Function.update acc.1 rnd a, Function.update acc.2.1 rnd b,
        Function.update acc.2.2 rnd c)]
      · rw [Pi.single_eq_same, hV, mul_comm]
        rfl
      · intro o _ ho
        rw [Pi.single_eq_of_ne (fun e => ho (Option.some.inj e)), zero_mul]
      · simp

/-! ### The first round -/

/-- `|ψ⟩|Enc(0)₁⟩|0⟩_O`. -/
noncomputable def psi0 (r0 : Fin x.m) : x.Tp → ℂ :=
  fun t => if t.2 = 0 then x.B.init t.1.1 * x.encZero r0 [] t.1.2 else 0

lemma append_fresh (r0 : Fin x.m) :
    x.appendRE x.freshCopy (x.encZero r0 []) = outer (psi0 x r0) := by
  ext a b
  simp only [RedCtx.appendRE, RedCtx.freshCopy, outer, psi0, Matrix.of_apply]
  by_cases ha : a.2 = 0 <;> by_cases hb : b.2 = 0 <;> simp [ha, hb]
  ring

/-- The weight of a failed attempt. -/
noncomputable def wFail (r0 : Fin x.m) (rv : x.RVer) : ℝ :=
  nsq (x.lift (1 - x.piAcc rv r0) *ᵥ psi0 x r0)

/-- The success of one attempt. -/
noncomputable def wSucc (V' : x.Rr → x.Zs → ℝ) (r0 : Fin x.m) (rq : Qubits (x.V.coins x.lam))
    (rv : x.RVer) : ℝ :=
  ∑ y : x.RE, Gs x V' rq rv x.m r0 (fun _ _ => false) (fun _ _ => false) []
    (preV x rv r0 (x.V.query x.lam (toBits rq) r0 []) []
      (x.lift (x.piAcc rv r0) *ᵥ psi0 x r0) y)

lemma lift_one_sub (A : Matrix x.Sp x.Sp ℂ) : x.lift (1 - A) = 1 - x.lift A := by
  ext p q
  simp only [RedCtx.lift, Matrix.of_apply, Matrix.sub_apply, Matrix.one_apply, Prod.ext_iff]
  by_cases h1 : p.1 = q.1 <;> by_cases h2 : p.2 = q.2 <;> simp [h1, h2]

/-- The average over `r_Ver`. -/
noncomputable def avgR (g : x.RVer → ℝ) : ℝ := ((Fintype.card x.RVer : ℝ))⁻¹ * ∑ rv, g rv

lemma attempts_succL (V : x.Out → ℝ) (V' : x.Rr → x.Zs → ℝ) (r0 : Fin x.m)
    (rq : Qubits (x.V.coins x.lam))
    (hV : ∀ (rv : x.RVer) (A : x.Rr) (E : x.Ee) (C : x.Zs), V (rq, rv, A, E, C) = V' A C) (s : ℕ) :
    succL x V (x.attempts .h0 r0 rq s)
      = ∑ i ∈ Finset.range s, avgR x (wFail x r0) ^ i * avgR x (wSucc x V' r0 rq) := by
  induction s with
  | zero => simp [RedCtx.attempts, succL_abort]
  | succ s ih =>
    have h1 : succL x V (x.attempts .h0 r0 rq (s + 1))
        = avgR x (fun rv => wFail x r0 rv * succL x V (x.attempts .h0 r0 rq s)
            + wSucc x V' r0 rq rv) := by
      simp only [RedCtx.attempts, RedCtx.avgVer]
      rw [succL_smul, succL_sum]
      unfold avgR
      congr 1
      refine Finset.sum_congr rfl fun rv _ => ?_
      rw [succL_add, succL_smul]
      congr 1
      · congr 1
        simp only [if_true, append_fresh, conjOp_outer, weight_outer]
        unfold wFail
        rw [lift_one_sub]
      · unfold RedCtx.afterAccept
        simp only [if_true, append_fresh, conjOp_outer]
        rw [succL_add, succL_abort, zero_add, append_discard]
        rw [show ∀ (M : Matrix x.Tp x.Tp ℂ) (g : x.RE → x.Tp → ℂ),
            RedCtx.conjOp M (∑ y, outer (g y)) = ∑ y, outer (M *ᵥ g y) from fun M g => by
          simp only [← conjOp_outer, RedCtx.conjOp, Matrix.mul_sum, Matrix.sum_mul]]
        rw [tail_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [tail_eq_Gs x V V' rq rv (hV rv)]
        rfl
    rw [h1, ih]
    unfold avgR
    rw [Finset.sum_range_succ']
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul, pow_zero, one_mul, pow_succ]
    ring

end TightPQRepetition.Main.Dev.T51Q
end

section
set_option autoImplicit false

/-! Algorithm 1, wire layer: the register of one attempt and the actions of its circuits. -/

namespace TightPQRepetition.Main.Dev.T51Q

open QAlgorithms Matrix TightPQRepetition.Main TightPQRepetition.Main.Dev.Circ
  TightPQRepetition.Main.Dev.Rev TightPQRepetition.Main.Dev.Prob
open TightPQRepetition.Main.Dev.L54 (cinv unitary_cinv length_cinv unitary_star_mul gadget)
open scoped ComplexConjugate Classical

variable (x : RedCtx) (S nrv : ℕ)

/-! ### The wires -/

abbrev RI := Σ l : Fin x.m, Fin (x.rLen l)
abbrev EI := Σ l : Fin x.m, Fin (x.eLen l)

/-- The logical wires `W`, `R`, `E`, `O`. -/
abbrev LI := Fin x.B.n ⊕ RI x ⊕ EI x ⊕ Unit

/-- Scratch, a temporary bank, coins, queries, keys, flags and two junk banks per round. -/
abbrev AI := Fin S ⊕ Fin x.B.n ⊕ Fin nrv ⊕ (Σ l : Fin x.m, Fin (x.V.qLen x.lam l)) ⊕
  (Fin x.m × Fin (x.E.skLen x.lam)) ⊕ (Fin x.m × Fin 3) ⊕ (Fin x.m × (RI x ⊕ EI x)) ⊕
  (Fin x.m × (RI x ⊕ EI x))

abbrev Idx := LI x ⊕ AI x S nrv

abbrev n1 := Fintype.card (Idx x S nrv)

noncomputable def iw : Idx x S nrv ≃ Fin (n1 x S nrv) := Fintype.equivFin _

variable {x S nrv}

noncomputable instance instFintypeAIfun : Fintype (AI x S nrv → Bool) := by
  classical
  exact Pi.instFintype

/-! the auxiliary wires -/

abbrev aS (k : Fin S) : AI x S nrv := .inl k
abbrev aT (k : Fin x.B.n) : AI x S nrv := .inr (.inl k)
abbrev aV (k : Fin nrv) : AI x S nrv := .inr (.inr (.inl k))
abbrev aQ (l : Fin x.m) (k : Fin (x.V.qLen x.lam l)) : AI x S nrv := .inr (.inr (.inr (.inl ⟨l, k⟩)))
abbrev aK (l : Fin x.m) (k : Fin (x.E.skLen x.lam)) : AI x S nrv :=
  .inr (.inr (.inr (.inr (.inl (l, k)))))
abbrev aF (l : Fin x.m) (k : Fin 3) : AI x S nrv :=
  .inr (.inr (.inr (.inr (.inr (.inl (l, k))))))
abbrev aJ (l : Fin x.m) (i : RI x ⊕ EI x) : AI x S nrv :=
  .inr (.inr (.inr (.inr (.inr (.inr (.inl (l, i)))))))
abbrev aH (l : Fin x.m) (i : RI x ⊕ EI x) : AI x S nrv :=
  .inr (.inr (.inr (.inr (.inr (.inr (.inr (l, i)))))))

abbrev lW (k : Fin x.B.n) : LI x := .inl k
abbrev lR (i : RI x) : LI x := .inr (.inl i)
abbrev lE (i : EI x) : LI x := .inr (.inr (.inl i))
abbrev lO : LI x := .inr (.inr (.inr ()))

/-- The bits of a logical basis state. -/
noncomputable def lbit (t : x.Tp) : LI x → Bool :=
  Sum.elim t.1.1 (Sum.elim (fun i => t.1.2.1 i.1 i.2)
    (Sum.elim (fun i => t.1.2.2 i.1 i.2) (fun _ => decide (t.2 = 1))))

def unlbit (f : LI x → Bool) : x.Tp :=
  ((fun k => f (lW k), (fun l k => f (lR ⟨l, k⟩), fun l k => f (lE ⟨l, k⟩))),
    if f lO then 1 else 0)

noncomputable def lEq (x : RedCtx) : x.Tp ≃ (LI x → Bool) where
  toFun := lbit
  invFun := unlbit
  left_inv t := by
    obtain ⟨⟨w, r, e⟩, o⟩ := t
    unfold unlbit lbit
    refine Prod.ext rfl ?_
    fin_cases o <;> simp
  right_inv f := by
    funext i
    rcases i with k | i | i | u
    · rfl
    · rfl
    · rfl
    · show decide ((if f lO then (1 : Fin 2) else 0) = 1) = f lO
      cases f lO <;> simp

/-- The computational basis of the register. -/
noncomputable def bas : x.Tp × (AI x S nrv → Bool) ≃ Qubits (n1 x S nrv) :=
  ((Equiv.prodCongr (lEq x) (Equiv.refl _)).trans (Equiv.sumArrowEquivProdArrow _ _ _).symm).trans
    (Equiv.arrowCongr (iw x S nrv) (Equiv.refl _))

lemma bas_apply (t : x.Tp) (a : AI x S nrv → Bool) (j : Fin (n1 x S nrv)) :
    bas (t, a) j = Sum.elim (lbit t) a ((iw x S nrv).symm j) := rfl

lemma bas_l (t : x.Tp) (a : AI x S nrv → Bool) (i : LI x) :
    bas (t, a) (iw x S nrv (.inl i)) = lbit t i := by
  rw [bas_apply, Equiv.symm_apply_apply]; rfl

lemma bas_a (t : x.Tp) (a : AI x S nrv → Bool) (i : AI x S nrv) :
    bas (t, a) (iw x S nrv (.inr i)) = a i := by
  rw [bas_apply, Equiv.symm_apply_apply]; rfl

/-- The vector with logical part `ψ` and auxiliary bits `a`. -/
noncomputable def V1 (a : AI x S nrv → Bool) (ψ : x.Tp → ℂ) : Qubits (n1 x S nrv) → ℂ :=
  fun y => if (bas.symm y).2 = a then ψ (bas.symm y).1 else 0

lemma V1_bas (a a' : AI x S nrv → Bool) (ψ : x.Tp → ℂ) (t : x.Tp) :
    V1 a ψ (bas (t, a')) = if a' = a then ψ t else 0 := by
  unfold V1
  rw [Equiv.symm_apply_apply]

lemma V1_ext (v w : Qubits (n1 x S nrv) → ℂ) (h : ∀ t a, v (bas (t, a)) = w (bas (t, a))) :
    v = w := by
  funext y
  obtain ⟨⟨t, a⟩, rfl⟩ := bas.surjective y
  exact h t a

lemma V1_sum (a : AI x S nrv → Bool) (ψ : x.Tp → ℂ) :
    V1 a ψ = ∑ t, ψ t • Pi.single (bas (t, a)) (1 : ℂ) := by
  refine V1_ext _ _ fun t' a' => ?_
  rw [V1_bas, Finset.sum_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single t']
    · rw [h, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
    · intro t _ ht
      rw [Pi.smul_apply, Pi.single_eq_of_ne, smul_zero]
      exact fun e => ht (congrArg Prod.fst (bas.injective e)).symm
    · simp
  · refine (Finset.sum_eq_zero fun t _ => ?_).symm
    rw [Pi.smul_apply, Pi.single_eq_of_ne, smul_zero]
    exact fun e => h (congrArg Prod.snd (bas.injective e))

lemma V1_dot (a : AI x S nrv → Bool) (f g : x.Tp → ℂ) :
    star (V1 a f) ⬝ᵥ V1 a g = star f ⬝ᵥ g := by
  unfold dotProduct
  rw [← Equiv.sum_comp (bas (x := x) (S := S) (nrv := nrv)), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_eq_single a]
  · simp only [Pi.star_apply, V1_bas, if_true]
  · intro a' _ h
    simp [Pi.star_apply, V1_bas, h]
  · simp

/-- Orthogonality of different auxiliary bits. -/
lemma nsq_fam {ι : Type*} [Fintype ι] (α : ι → AI x S nrv → Bool) (hα : Function.Injective α)
    (χ : ι → x.Tp → ℂ) : nsq (∑ i, V1 (α i) (χ i)) = ∑ i, nsq (χ i) := by
  unfold nsq
  rw [← Equiv.sum_comp (bas (x := x) (S := S) (nrv := nrv)), Fintype.sum_prod_type, Finset.sum_comm]
  rw [Finset.sum_comm (s := (Finset.univ : Finset ι))]
  have key : ∀ (a : AI x S nrv → Bool) (t : x.Tp),
      ‖(∑ i, V1 (α i) (χ i)) (bas (t, a))‖ ^ 2 = ∑ i, if a = α i then ‖χ i t‖ ^ 2 else 0 := by
    intro a t
    rw [Finset.sum_apply]
    simp only [V1_bas]
    by_cases h : ∃ i, a = α i
    · obtain ⟨i, rfl⟩ := h
      rw [Finset.sum_eq_single i, Finset.sum_eq_single i, if_pos rfl, if_pos rfl]
      · intro j _ hj
        rw [if_neg (fun e => hj (hα e).symm)]
      · simp
      · intro j _ hj
        rw [if_neg (fun e => hj (hα e).symm)]
      · simp
    · push Not at h
      rw [Finset.sum_eq_zero (fun i _ => if_neg (h i)),
        Finset.sum_eq_zero (fun i _ => if_neg (h i))]
      simp
  simp only [key]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp

/-! ### Realizing operators -/

/-- The circuit `c` acts on the logical part as `M`, with auxiliary bits `a`. -/
def Rz (a : AI x S nrv → Bool) (c : QCircuit (n1 x S nrv)) (M : Matrix x.Tp x.Tp ℂ) : Prop :=
  ∀ ψ, Circuit.unitary c *ᵥ V1 a ψ = V1 a (M *ᵥ ψ)

lemma Rz.append {a : AI x S nrv → Bool} {c d : QCircuit (n1 x S nrv)} {M N : Matrix x.Tp x.Tp ℂ}
    (h : Rz a c M) (k : Rz a d N) : Rz a (c ++ d) (N * M) := fun ψ => by
  rw [unitary_append, ← Matrix.mulVec_mulVec, h, k, Matrix.mulVec_mulVec]

lemma Rz.nil (a : AI x S nrv → Bool) : Rz a [] (1 : Matrix x.Tp x.Tp ℂ) := fun ψ => by
  rw [unitary_nil, Matrix.one_mulVec, Matrix.one_mulVec]

lemma Rz.isometry {a : AI x S nrv → Bool} {c : QCircuit (n1 x S nrv)} {M : Matrix x.Tp x.Tp ℂ}
    (h : Rz a c M) : Mᴴ * M = 1 := by
  have key : ∀ f g : x.Tp → ℂ, star (M *ᵥ f) ⬝ᵥ (M *ᵥ g) = star f ⬝ᵥ g := by
    intro f g
    rw [← V1_dot a, ← h f, ← h g, ← V1_dot a f g, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec, ← Matrix.star_eq_conjTranspose, unitary_star_mul, Matrix.one_mulVec]
  ext i j
  have := key (Pi.single i 1) (Pi.single j 1)
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec] at this
  have e : star (Pi.single i (1 : ℂ) : x.Tp → ℂ) = Pi.single i 1 := by
    rw [← Pi.single_star, star_one]
  rw [e, single_one_dotProduct, single_one_dotProduct, Matrix.mulVec_single_one] at this
  rw [Matrix.col_apply] at this
  rw [this, Matrix.one_apply, Pi.single_apply]

lemma Rz.inv {a : AI x S nrv → Bool} {c : QCircuit (n1 x S nrv)} {M : Matrix x.Tp x.Tp ℂ}
    (h : Rz a c M) : Rz a (cinv c) Mᴴ := fun ψ => by
  have h1 := h (Mᴴ *ᵥ ψ)
  rw [Matrix.mulVec_mulVec, mul_eq_one_comm.1 h.isometry, Matrix.one_mulVec] at h1
  rw [unitary_cinv, ← h1, Matrix.mulVec_mulVec, unitary_star_mul, Matrix.one_mulVec]

/-! ### Permutation circuits -/

def Clean (a : AI x S nrv → Bool) : Prop := (∀ k, a (aS k) = false) ∧ ∀ k, a (aT k) = false

def ScrClean (a : AI x S nrv → Bool) : Prop := ∀ k, a (aS k) = false

lemma map_V1 (c : QCircuit (n1 x S nrv)) (a : AI x S nrv → Bool) (ψ : x.Tp → ℂ)
    (σ : x.Tp → x.Tp × (AI x S nrv → Bool))
    (h : ∀ t, Maps c (bas (t, a)) (bas (σ t))) :
    Circuit.unitary c *ᵥ V1 a ψ = ∑ t, ψ t • Pi.single (bas (σ t)) (1 : ℂ) := by
  rw [V1_sum, Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Matrix.mulVec_smul, h t]

/-- A permutation of the logical basis. -/
lemma perm_V1 (c : QCircuit (n1 x S nrv)) (a b : AI x S nrv → Bool) (ψ : x.Tp → ℂ)
    (π : x.Tp → x.Tp) (hπ : Function.Involutive π)
    (h : ∀ t, Maps c (bas (t, a)) (bas (π t, b))) :
    Circuit.unitary c *ᵥ V1 a ψ = V1 b (fun t => ψ (π t)) := by
  rw [map_V1 c a ψ _ h, V1_sum]
  refine Fintype.sum_equiv (Function.Involutive.toPerm π hπ) _ _ (fun t => ?_)
  simp only [Function.Involutive.coe_toPerm]
  rw [hπ t]

/-- XOR a list of wires with values. -/
noncomputable def xorAt {m : ℕ} (tg : Fin m → Idx x S nrv) (v : Fin m → Bool)
    (y : Idx x S nrv → Bool) : Idx x S nrv → Bool :=
  Function.extend tg (fun j => xor (y (tg j)) (v j)) y

lemma xorAt_tg {m : ℕ} {tg : Fin m → Idx x S nrv} (htg : Function.Injective tg)
    (v : Fin m → Bool) (y : Idx x S nrv → Bool) (j : Fin m) :
    xorAt tg v y (tg j) = xor (y (tg j)) (v j) := htg.extend_apply _ _ j

lemma xorAt_off {m : ℕ} (tg : Fin m → Idx x S nrv) (v : Fin m → Bool) (y : Idx x S nrv → Bool)
    (i : Idx x S nrv) (hi : ∀ j, tg j ≠ i) : xorAt tg v y i = y i :=
  Function.extend_apply' _ _ _ (fun ⟨j, hj⟩ => hi j hj)

/-- **The gadget.** XOR the netlist `G` of the wires `src` into the wires `tg`. -/
lemma xg {nin nout t : ℕ} (G : (ℕ → Bool) → List Bool) (hG : Net G t) (ht : t ≤ S)
    (src : Fin nin → Idx x S nrv) (hsrc : Function.Injective src)
    (tg : Fin nout → Idx x S nrv) (htg : Function.Injective tg)
    (h1 : ∀ i j, src i ≠ tg j) (h2 : ∀ i k, src i ≠ .inr (aS k))
    (h3 : ∀ j k, tg j ≠ .inr (aS k)) :
    ∃ c : QCircuit (n1 x S nrv), c.length ≤ 18 * t + nout ∧
      ∀ y : Idx x S nrv → Bool, (∀ k, y (.inr (aS k)) = false) →
        Maps c (y ∘ (iw x S nrv).symm)
          (xorAt tg (fun j => (G (inp (List.ofFn fun i => y (src i)))).getD j.val false) y
            ∘ (iw x S nrv).symm) := by
  set e := iw x S nrv with he
  have hsc : Function.Injective (fun k : Fin S => e (.inr (aS k))) := fun a b h =>
    Sum.inl.inj (Sum.inr.inj (e.injective h))
  obtain ⟨c, hc, _, hm⟩ := gadget (n := n1 x S nrv) G t hG (S := S) ht
    ⟨fun i => e (src i), e.injective.comp hsrc⟩ ⟨fun j => e (tg j), e.injective.comp htg⟩
    ⟨fun k => e (.inr (aS k)), hsc⟩
    (fun i j h => h1 i j (e.injective h)) (fun i k h => h2 i k (e.injective h))
    (fun j k h => h3 j k (e.injective h))
  refine ⟨c, hc, fun y hy => ?_⟩
  have := hm (y ∘ e.symm) (fun k => by
    show y (e.symm (e (.inr (aS k)))) = false
    rw [Equiv.symm_apply_apply]; exact hy k)
  have e1 : inpOf (⟨fun i => e (src i), e.injective.comp hsrc⟩ : Fin nin ↪ Fin (n1 x S nrv))
      (y ∘ e.symm) = inp (List.ofFn fun i => y (src i)) := by
    funext p
    unfold inpOf inp
    split_ifs with h
    · rw [List.getD_eq_getElem _ _ (by simpa using h), List.getElem_ofFn]
      show y (e.symm (e _)) = _
      rw [Equiv.symm_apply_apply]
    · rw [List.getD_eq_default _ _ (by simp; omega)]
  rw [e1] at this
  have e2 : Function.extend (⟨fun j => e (tg j), e.injective.comp htg⟩ :
        Fin nout ↪ Fin (n1 x S nrv))
      (fun j => xor ((y ∘ e.symm) ((⟨fun j => e (tg j), e.injective.comp htg⟩ :
          Fin nout ↪ Fin (n1 x S nrv)) j))
        ((G (inp (List.ofFn fun i => y (src i)))).getD j.val false)) (y ∘ e.symm)
      = xorAt tg (fun j => (G (inp (List.ofFn fun i => y (src i)))).getD j.val false) y
          ∘ e.symm := by
    funext z
    obtain ⟨i, rfl⟩ := e.surjective z
    simp only [Function.comp, Equiv.symm_apply_apply]
    by_cases h : ∃ j, tg j = i
    · obtain ⟨j, rfl⟩ := h
      rw [xorAt_tg htg]
      refine ((e.injective.comp htg).extend_apply _ _ j).trans ?_
      show xor (y (e.symm (e (tg j)))) _ = _
      rw [Equiv.symm_apply_apply]
    · push Not at h
      rw [xorAt_off _ _ _ _ h, Function.extend_apply']
      · show y (e.symm (e i)) = y i
        rw [Equiv.symm_apply_apply]
      · rintro ⟨j, hj⟩
        exact h j (e.injective hj)
  rwa [e2] at this

lemma bas_eq (t : x.Tp) (a : AI x S nrv → Bool) :
    bas (t, a) = Sum.elim (lbit t) a ∘ (iw x S nrv).symm := rfl

/-- The gadget read on `(logical, auxiliary)`. -/
lemma xg' {nin nout t : ℕ} (G : (ℕ → Bool) → List Bool) (hG : Net G t) (ht : t ≤ S)
    (src : Fin nin → Idx x S nrv) (hsrc : Function.Injective src)
    (tg : Fin nout → Idx x S nrv) (htg : Function.Injective tg)
    (h1 : ∀ i j, src i ≠ tg j) (h2 : ∀ i k, src i ≠ .inr (aS k))
    (h3 : ∀ j k, tg j ≠ .inr (aS k)) :
    ∃ c : QCircuit (n1 x S nrv), c.length ≤ 18 * t + nout ∧
      ∀ (s s' : x.Tp) (a a' : AI x S nrv → Bool), ScrClean a →
        Sum.elim (lbit s') a' = xorAt tg (fun j => (G (inp (List.ofFn fun i =>
          Sum.elim (lbit s) a (src i)))).getD j.val false) (Sum.elim (lbit s) a) →
        Maps c (bas (s, a)) (bas (s', a')) := by
  obtain ⟨c, hc, h⟩ := xg G hG ht src hsrc tg htg h1 h2 h3
  refine ⟨c, hc, fun s s' a a' ha e => ?_⟩
  rw [bas_eq, bas_eq, e]
  exact h _ ha

/-! ### Blocks of wires -/

lemma block_mulVec {k n : ℕ} (e : Fin k ↪ Fin n) (d : QCircuit k) (v : Qubits n → ℂ)
    (y : Qubits n) :
    (Circuit.unitary (d.map (shiftGate e)) *ᵥ v) y
      = (Circuit.unitary d *ᵥ fun u => v (Function.extend e u y)) (y ∘ e) := by
  induction d generalizing v y with
  | nil =>
    rw [List.map_nil, unitary_nil, unitary_nil, Matrix.one_mulVec, Matrix.one_mulVec]
    congr 1
    funext z
    by_cases h : z ∈ Set.range e
    · obtain ⟨i, rfl⟩ := h
      rw [e.injective.extend_apply]
      rfl
    · rw [Function.extend_apply' _ _ _ h]
  | cons g d ih =>
    rw [List.map_cons, unitary_cons, unitary_cons, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, ih]
    congr 2
    funext u
    show (embedOp g.gate.mat (g.wires.trans e) *ᵥ v) (Function.extend e u y)
      = (embedOp g.gate.mat g.wires *ᵥ fun u => v (Function.extend e u y)) u
    rw [embedOp_mulVec, embedOp_mulVec]
    have h1 : Function.extend e u y ∘ (g.wires.trans e) = u ∘ g.wires := by
      funext i
      exact e.injective.extend_apply u y (g.wires i)
    rw [h1]
    refine Finset.sum_congr rfl fun s _ => ?_
    congr 2
    funext z
    by_cases h : z ∈ Set.range (g.wires.trans e)
    · obtain ⟨i, rfl⟩ := h
      rw [(g.wires.trans e).injective.extend_apply]
      change s i = Function.extend e (Function.extend g.wires s u) y (e (g.wires i))
      rw [e.injective.extend_apply, g.wires.injective.extend_apply]
    · rw [Function.extend_apply' _ _ _ h]
      by_cases h' : z ∈ Set.range e
      · obtain ⟨i, rfl⟩ := h'
        rw [e.injective.extend_apply, e.injective.extend_apply, Function.extend_apply']
        rintro ⟨j, hj⟩
        exact h ⟨j, congrArg e hj⟩
      · rw [Function.extend_apply' _ _ _ h', Function.extend_apply' _ _ _ h']

/-- A circuit on a block of logical wires. -/
lemma blockL {k : ℕ} (e : Fin k ↪ Fin (n1 x S nrv)) (el : Fin k → LI x)
    (he : ∀ i, e i = iw x S nrv (.inl (el i))) (d : QCircuit k)
    (upd : x.Tp → Qubits k → x.Tp) (val : x.Tp → Qubits k)
    (h1 : ∀ t u, Function.extend e u (fun j => Sum.elim (lbit t) (fun _ => false)
      ((iw x S nrv).symm j)) = fun j => Sum.elim (lbit (upd t u)) (fun _ => false)
        ((iw x S nrv).symm j))
    (h2 : ∀ t i, val t i = lbit t (el i)) (a : AI x S nrv → Bool) (ψ : x.Tp → ℂ) :
    Circuit.unitary (d.map (shiftGate e)) *ᵥ V1 a ψ
      = V1 a (fun t => ∑ u, Circuit.unitary d (val t) u * ψ (upd t u)) := by
  have hl : ∀ t u, lbit (upd t u) = Function.extend el u (lbit t) := by
    intro t u
    funext i
    have := congrFun (h1 t u) (iw x S nrv (.inl i))
    simp only [Equiv.symm_apply_apply, Sum.elim_inl] at this
    rw [← this]
    have hel : Function.Injective el := fun p q h => e.injective (by rw [he, he, h])
    by_cases h : ∃ p, el p = i
    · obtain ⟨p, rfl⟩ := h
      rw [hel.extend_apply u (lbit t) p, ← he p]
      exact e.injective.extend_apply _ _ p
    · rw [Function.extend_apply' _ _ _ h, Function.extend_apply' (f := e)]
      · simp only [Equiv.symm_apply_apply, Sum.elim_inl]
      · rintro ⟨p, hp⟩
        rw [he] at hp
        exact h ⟨p, Sum.inl.inj ((iw x S nrv).injective hp)⟩
  have hbas : ∀ t (a' : AI x S nrv → Bool) u,
      Function.extend e u (bas (t, a')) = bas (upd t u, a') := by
    intro t a' u
    funext j
    obtain ⟨i, rfl⟩ := (iw x S nrv).surjective j
    by_cases h : ∃ p, e p = iw x S nrv i
    · obtain ⟨p, hp⟩ := h
      rw [← hp, e.injective.extend_apply]
      rw [he, bas_l, hl]
      have hel : Function.Injective el := fun p q h => e.injective (by rw [he, he, h])
      rw [hel.extend_apply]
    · rw [Function.extend_apply' _ _ _ h]
      rcases i with i | i
      · rw [bas_l, bas_l, hl, Function.extend_apply']
        rintro ⟨p, hp⟩
        exact h ⟨p, by rw [he, hp]⟩
      · rw [bas_a, bas_a]
  refine V1_ext _ _ fun t a' => ?_
  rw [block_mulVec, V1_bas]
  have h3 : bas (t, a') ∘ e = val t := by
    funext i
    show bas (t, a') (e i) = _
    rw [he, bas_l, h2]
  rw [h3]
  unfold Matrix.mulVec dotProduct
  simp only [hbas, V1_bas]
  split_ifs
  · rfl
  · simp

/-! ### Updating logical registers -/

def setW (t : x.Tp) (w : x.Wq) : x.Tp := ((w, t.1.2), t.2)

noncomputable def actW (U : Matrix x.Wq x.Wq ℂ) (ψ : x.Tp → ℂ) : x.Tp → ℂ :=
  fun t => ∑ w, U t.1.1 w * ψ (setW t w)

noncomputable def eW (x : RedCtx) (S nrv : ℕ) : Fin x.B.n ↪ Fin (n1 x S nrv) :=
  ⟨fun k => iw x S nrv (.inl (lW k)),
    fun _ _ h => Sum.inl.inj (Sum.inl.inj ((iw x S nrv).injective h))⟩

lemma eW_V1 (d : QCircuit x.B.n) (a : AI x S nrv → Bool) (ψ : x.Tp → ℂ) :
    Circuit.unitary (d.map (shiftGate (eW x S nrv))) *ᵥ V1 a ψ
      = V1 a (actW (Circuit.unitary d) ψ) := by
  refine blockL _ lW (fun _ => rfl) d (fun t w => setW t w) (fun t => t.1.1) (fun t u => ?_)
    (fun _ _ => rfl) a ψ
  funext j
  obtain ⟨i, rfl⟩ := (iw x S nrv).surjective j
  rw [Equiv.symm_apply_apply]
  by_cases h : ∃ k : Fin x.B.n, (Sum.inl (lW k) : Idx x S nrv) = i
  · obtain ⟨k, rfl⟩ := h
    exact (eW x S nrv).injective.extend_apply _ _ k
  · rw [Function.extend_apply']
    · rw [Equiv.symm_apply_apply]
      rcases i with (k | i) | i
      · exact absurd ⟨k, rfl⟩ h
      · rfl
      · rfl
    · rintro ⟨k, hk⟩
      exact h ⟨k, (iw x S nrv).injective hk⟩

/-! ### The gate on `O` -/

def oneM (g : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Qubits 1) (Qubits 1) ℂ :=
  g.submatrix (Equiv.funUnique (Fin 1) Bool |>.trans finTwoEquiv.symm)
    (Equiv.funUnique (Fin 1) Bool |>.trans finTwoEquiv.symm)

lemma oneM_unitary (g : Matrix (Fin 2) (Fin 2) ℂ) (hg : g ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    oneM g ∈ Matrix.unitaryGroup (Qubits 1) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hg ⊢
  unfold oneM
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    ← Matrix.star_eq_conjTranspose, hg, Matrix.submatrix_one_equiv]

noncomputable def eO (x : RedCtx) (S nrv : ℕ) : Fin 1 ↪ Fin (n1 x S nrv) :=
  wire1 (iw x S nrv (.inl lO))

noncomputable def oApp (g : Matrix (Fin 2) (Fin 2) ℂ) (hg : g ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    GateApp smallGates 1 :=
  ⟨⟨1, oneM g⟩, ⟨by show 1 ≤ 2; omega, oneM_unitary g hg⟩, Function.Embedding.refl _⟩

noncomputable def oGate (x : RedCtx) (S nrv : ℕ) (g : Matrix (Fin 2) (Fin 2) ℂ)
    (hg : g ∈ Matrix.unitaryGroup (Fin 2) ℂ) : QCircuit (n1 x S nrv) :=
  [oApp g hg].map (shiftGate (eO x S nrv))

/-- A single-qubit matrix on `O`, tensored with the identity. -/
def oMat (g : Matrix (Fin 2) (Fin 2) ℂ) : Matrix x.Tp x.Tp ℂ :=
  Matrix.of fun p q => if p.1 = q.1 then g p.2 q.2 else 0

lemma oMat_mulVec (g : Matrix (Fin 2) (Fin 2) ℂ) (ψ : x.Tp → ℂ) (t : x.Tp) :
    (oMat g *ᵥ ψ) t = ∑ o, g t.2 o * ψ (t.1, o) := by
  unfold Matrix.mulVec dotProduct oMat
  rw [Fintype.sum_prod_type, Finset.sum_eq_single t.1]
  · simp
  · intro s _ hs
    simp [Ne.symm hs]
  · simp

lemma embed_refl {k : ℕ} (M : Matrix (Qubits k) (Qubits k) ℂ) :
    embedOp M (Function.Embedding.refl (Fin k)) = M := by
  ext y z
  unfold embedOp
  rw [Matrix.of_apply, if_pos (fun a ha => absurd ⟨a, rfl⟩ ha)]
  rfl

lemma oGate_Rz (g : Matrix (Fin 2) (Fin 2) ℂ) (hg : g ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (a : AI x S nrv → Bool) : Rz a (oGate x S nrv g hg) (oMat g) := by
  intro ψ
  let E1 : Fin 2 ≃ Qubits 1 := finTwoEquiv.trans (Equiv.funUnique (Fin 1) Bool).symm
  have h := blockL (x := x) (S := S) (nrv := nrv) (eO x S nrv) (fun _ => lO) (fun _ => rfl)
    [oApp g hg] (fun t u => (t.1, E1.symm u)) (fun t => E1 t.2) (fun t u => ?_) (fun t i => ?_) a ψ
  · refine h.trans (congrArg (V1 a) (funext fun t => ?_))
    rw [oMat_mulVec]
    refine (Fintype.sum_equiv E1 _ _ fun o => ?_).symm
    rw [Equiv.symm_apply_apply]
    congr 1
    rw [unitary_cons, unitary_nil, one_mul]
    show _ = embedOp (oneM g) (Function.Embedding.refl _) (E1 t.2) (E1 o)
    rw [embed_refl]
    have e : ∀ b : Fin 2, (Equiv.funUnique (Fin 1) Bool |>.trans finTwoEquiv.symm) (E1 b) = b := by
      intro b
      fin_cases b <;> rfl
    unfold oneM
    rw [Matrix.submatrix_apply, e, e]
  · funext j
    obtain ⟨i, rfl⟩ := (iw x S nrv).surjective j
    rw [Equiv.symm_apply_apply]
    have hb : ∀ o : Fin 2, decide (o = 1) = E1 o 0 := by
      intro o; fin_cases o <;> rfl
    by_cases h : (Sum.inl lO : Idx x S nrv) = i
    · subst h
      have : (iw x S nrv (.inl lO)) = eO x S nrv 0 := rfl
      rw [this, (eO x S nrv).injective.extend_apply]
      show u 0 = decide (E1.symm u = 1)
      rw [hb, Equiv.apply_symm_apply]
    · rw [Function.extend_apply']
      · rw [Equiv.symm_apply_apply]
        rcases i with (k | k | k | k) | i
        · rfl
        · rfl
        · rfl
        · exact absurd rfl h
        · rfl
      · rintro ⟨p, hp⟩
        exact h ((iw x S nrv).injective hp)
  · rw [Subsingleton.elim i 0]
    show E1 t.2 0 = decide (t.2 = 1)
    obtain ⟨_, o⟩ := t
    fin_cases o <;> rfl

end TightPQRepetition.Main.Dev.T51Q
end

section
set_option autoImplicit false

/-! Algorithm 1: the circuits of the prover's unitaries, the tests and the state preparation. -/

namespace TightPQRepetition.Main.Dev.T51Q

open QAlgorithms Matrix TightPQRepetition.Main TightPQRepetition.Main.Dev.Circ
  TightPQRepetition.Main.Dev.Rev TightPQRepetition.Main.Dev.Prob
open TightPQRepetition.Main.Dev.L54 (cinv unitary_cinv length_cinv test flip_query stepAt_mem)
open scoped ComplexConjugate Classical

variable {x : RedCtx} {S nrv : ℕ}

/-- The source wires of the key `R_{l-1}` needed in round `l` (none in the first round). -/
def pl (x : RedCtx) (l : Fin x.m) : ℕ :=
  if (l : ℕ) = 0 then 0 else x.rLen (l.val - 1)

/-- The netlists of the classical functions of Algorithm 1. -/
structure Nets (x : RedCtx) (S nrv : ℕ) where
  t : ℕ
  ht : t ≤ S
  hn : x.B.n ≤ t
  hbank : Fintype.card (RI x ⊕ EI x) ≤ t
  hze : ∀ N : ℕ, N ≤ Fintype.card (RI x ⊕ EI x) → 4 * N + 3 ≤ S
  rvOf : (Fin nrv → Bool) → x.RVer
  Gq : Fin x.m → (ℕ → Bool) → List Bool
  netq : ∀ l, Net (Gq l) t
  valq : ∀ (l : Fin x.m) (e : Fin (x.eLen l) → Bool) (w : Fin x.B.n → Bool) (r : Fin nrv → Bool)
    (p : ℕ), p < (x.B.stepAt l).inW.length →
    (Gq l (inp (List.ofFn e ++ List.ofFn w ++ List.ofFn r))).getD p false
      = (x.fullQuery (rvOf r) (List.ofFn e) l w).getD p false
  Ga : (ℕ → Bool) → List Bool
  neta : Net Ga t
  vala : ∀ (w : x.Wq) (r : Fin nrv → Bool),
    (Ga (inp (List.ofFn w ++ List.ofFn r))).getD 0 false = test x (rvOf r) w
  Gm : Fin x.m → Fin x.m → Bool → (ℕ → Bool) → List Bool
  netm : ∀ rnd l d, Net (Gm rnd l d) t
  valm : ∀ (rnd l : Fin x.m) (d : Bool), rnd ≤ l → ∀ (pr : Fin (x.E.skLen x.lam) → Bool)
    (h : Fin (x.V.qLen x.lam rnd) → Bool) (Ra : Fin (x.rLen l) → Bool)
    (Rb : Fin (pl x l) → Bool) (j : Fin (x.eLen l)),
    (Gm rnd l d (inp (List.ofFn pr ++ List.ofFn h ++ List.ofFn Ra ++ List.ofFn Rb))).getD j false
      = (hatMessage x.E x.V x.lam l (List.ofFn Ra)
          (if l = rnd then (if d then zeros (x.V.qLen x.lam rnd) else List.ofFn h)
            else zeros (x.V.qLen x.lam l))
          (if l = rnd then List.ofFn pr else x.skOf (List.ofFn Rb))).getD j false

variable (N : Nets x S nrv)

/-- The coins `r_Ver` held in the register. -/
def rvA (a : AI x S nrv → Bool) : x.RVer := N.rvOf (fun k => a (aV k))

lemma scr_of {a : AI x S nrv → Bool} (h : Clean a) : ScrClean a := h.1

/-- A convenient form of the target of the gadget. -/
lemma eq_xorAt {m : ℕ} {tg : Fin m → Idx x S nrv} (htg : Function.Injective tg)
    (v : Fin m → Bool) (y y' : Idx x S nrv → Bool)
    (h1 : ∀ j, y' (tg j) = xor (y (tg j)) (v j))
    (h2 : ∀ i, (∀ j, tg j ≠ i) → y' i = y i) : y' = xorAt tg v y := by
  funext i
  by_cases h : ∃ j, tg j = i
  · obtain ⟨j, rfl⟩ := h
    rw [xorAt_tg htg, h1]
  · push Not at h
    rw [xorAt_off _ _ _ _ h, h2 i h]

/-- Updating auxiliary wires through an injective family. -/
noncomputable def setA {m : ℕ} (a : AI x S nrv → Bool) (f : Fin m → AI x S nrv)
    (v : Fin m → Bool) : AI x S nrv → Bool := Function.extend f v a

/-! ### The prover's unitaries -/

def flipW (rv : x.RVer) (l : Fin x.m) (t : x.Tp) : x.Tp :=
  setW t (fun k => xor (t.1.1 k)
    (flipMask (x.B.stepAt l).inW (x.fullQuery rv (toBits (t.1.2.2 l)) l t.1.1) k))

lemma flipMask_get {n : ℕ} (w : List (Fin n)) (hw : w.Nodup) (Q : Bits) (p : Fin w.length) :
    flipMask w Q (w.get p) = Q.getD p.val false := by
  rw [Bool.eq_iff_iff, flipMask_iff]
  constructor
  · rintro ⟨k, h1, h2⟩
    have hk : k < w.length := (List.getElem?_eq_some_iff.1 h1).1
    have : (⟨k, hk⟩ : Fin w.length) = p := hw.injective_get (by
      rw [List.getElem?_eq_getElem hk] at h1
      exact Option.some.inj h1)
    have hk' : k = p.val := congrArg Fin.val this
    rw [← hk', List.getD_eq_getElem?_getD, h2]
    rfl
  · intro h
    refine ⟨p.val, by simp, ?_⟩
    rw [List.getD_eq_getElem?_getD] at h
    cases hq : Q[p.val]? with
    | none => rw [hq] at h; exact absurd h (by simp)
    | some v => rw [hq] at h; rw [show v = true from h]

variable {c0 : ℝ} (hS : x.Standing c0)

include hS in
lemma query_flip (rv : x.RVer) (l : Fin x.m) (e : Bits) (w w' : x.Wq)
    (h : ∀ a, a ∉ (x.B.stepAt l).inW → w' a = w a) :
    x.fullQuery rv e l w' = x.fullQuery rv e l w :=
  flip_query x rv hS l e w w' h

include hS in
lemma flipW_inv (rv : x.RVer) (l : Fin x.m) : Function.Involutive (flipW rv l) := by
  rintro ⟨⟨w, re⟩, o⟩
  have h : x.fullQuery rv (toBits (re.2 l)) l
      (fun k => xor (w k) (flipMask (x.B.stepAt l).inW
        (x.fullQuery rv (toBits (re.2 l)) l w) k))
      = x.fullQuery rv (toBits (re.2 l)) l w := by
    refine query_flip hS rv l _ _ _ fun b hb => ?_
    rw [flipMask_notMem _ _ _ hb, Bool.xor_false]
  simp only [flipW, setW, h]
  refine Prod.ext (Prod.ext (funext fun k => ?_) rfl) rfl
  simp

include hS in
lemma uVer_circ (l : Fin x.m) : ∃ c : QCircuit (n1 x S nrv),
    c.length ≤ 3 * (19 * N.t) + (x.B.stepAt l).circ.length ∧
    ∀ a, Clean a → Rz a c (x.lift (x.uVer (rvA N a) l)) := by
  set st := x.B.stepAt l with hst
  have hnd : st.inW.Nodup := (hS.valid.2 st (stepAt_mem x l hS)).1
  have hlen : st.inW.length ≤ x.B.n := by simpa using hnd.length_le_card
  have hnS : x.B.n ≤ S := N.hn.trans N.ht
  -- sources of the query
  let sE : Fin (x.eLen l) → Idx x S nrv := fun k => .inl (lE ⟨l, k⟩)
  let sW : Fin x.B.n → Idx x S nrv := fun k => .inl (lW k)
  let sV : Fin nrv → Idx x S nrv := fun k => .inr (aV k)
  let src := Fin.append (Fin.append sE sW) sV
  have hsE : Function.Injective sE := fun a b h => by simpa [sE] using h
  have hsW : Function.Injective sW := fun a b h => by simpa [sW] using h
  have hsV : Function.Injective sV := fun a b h => by simpa [sV] using h
  have hsrc : Function.Injective src := by
    refine Fin.append_injective_iff.2 ⟨Fin.append_injective_iff.2 ⟨hsE, hsW, fun i j => by
      simp [sE, sW]⟩, hsV, fun i j => ?_⟩
    induction i using Fin.addCases with
    | left i => rw [Fin.append_left]; simp [sE, sV]
    | right i => rw [Fin.append_right]; simp [sW, sV]
  have src_cases : ∀ (P : Idx x S nrv → Prop), (∀ k, P (sE k)) → (∀ k, P (sW k)) →
      (∀ k, P (sV k)) → ∀ i, P (src i) := by
    intro P h1 h2 h3 i
    induction i using Fin.addCases with
    | left i =>
      induction i using Fin.addCases with
      | left i => simp only [src, Fin.append_left]; exact h1 i
      | right i => simp only [src, Fin.append_left, Fin.append_right]; exact h2 i
    | right i => simp only [src, Fin.append_right]; exact h3 i
  let tT : Fin st.inW.length → Idx x S nrv := fun p => .inr (aT (Fin.castLE hlen p))
  have htT : Function.Injective tT := fun a b h => by
    simpa [tT] using h
  let tW : Fin st.inW.length → Idx x S nrv := fun p => .inl (lW (st.inW.get p))
  have htW : Function.Injective tW := fun a b h => hnd.injective_get (by simpa [tW] using h)
  obtain ⟨c1, hc1, h1⟩ := xg' (x := x) (S := S) (nrv := nrv) (N.Gq l) (N.netq l) N.ht src hsrc
    tT htT (fun i j => src_cases (fun s => s ≠ tT j) (fun k => by simp [sE, tT])
      (fun k => by simp [sW, tT]) (fun k => by simp [sV, tT]) i)
    (fun i k => src_cases (fun s => s ≠ .inr (aS k)) (fun k' => by simp [sE])
      (fun k' => by simp [sW]) (fun k' => by simp [sV]) i)
    (fun j k => by simp [tT])
  obtain ⟨c2, hc2, h2⟩ := xg' (x := x) (S := S) (nrv := nrv)
    (fun z => List.ofFn fun i : Fin st.inW.length => z i) (net_inputs st.inW.length)
    (hlen.trans hnS) tT htT tW htW (fun i j => by simp [tT, tW])
    (fun i k => by simp [tT]) (fun j k => by simp [tW])
  refine ⟨c1 ++ c2 ++ c1 ++ st.circ.map (shiftGate (eW x S nrv)), ?_, fun a ha => ?_⟩
  · have := N.hn
    have e1 : st.circ.length = st.circ.length := rfl
    simp only [List.length_append, List.length_map]
    omega
  intro ψ
  set rv := rvA N a with hrv
  let Q : x.Tp → Bits := fun s => x.fullQuery rv (toBits (s.1.2.2 l)) l s.1.1
  let aq : x.Tp → AI x S nrv → Bool := fun s =>
    setA a (fun p : Fin st.inW.length => aT (Fin.castLE hlen p)) (fun p => (Q s).getD p.val false)
  have hinjT : Function.Injective (fun p : Fin st.inW.length =>
      (aT (Fin.castLE hlen p) : AI x S nrv)) := fun p q h => by simpa using h
  have aq_T : ∀ s p, aq s (aT (Fin.castLE hlen p)) = (Q s).getD p.val false := fun s p =>
    hinjT.extend_apply _ _ p
  have aq_off : ∀ s (i : AI x S nrv), (∀ p, aT (Fin.castLE hlen p) ≠ i) → aq s i = a i :=
    fun s i h => Function.extend_apply' _ _ _ (fun ⟨p, hp⟩ => h p hp)
  have aq_scr : ∀ s, ScrClean (aq s) := fun s k => by
    rw [aq_off s _ (fun p => by simp)]
    exact ha.1 k
  have aq_V : ∀ s k, aq s (aV k) = a (aV k) := fun s k => aq_off s _ (fun p => by simp)
  -- the value of the query netlist
  have valG : ∀ (s : x.Tp) (b : AI x S nrv → Bool), (∀ k, b (aV k) = a (aV k)) →
      ∀ p : Fin st.inW.length,
        (N.Gq l (inp (List.ofFn fun i => Sum.elim (lbit s) b (src i)))).getD p.val false
          = (Q s).getD p.val false := by
    intro s b hb p
    have e : (fun i => Sum.elim (lbit s) b (src i))
        = Fin.append (Fin.append (s.1.2.2 l) s.1.1) (fun k => a (aV k)) := by
      funext i
      induction i using Fin.addCases with
      | left i =>
        induction i using Fin.addCases with
        | left i => simp only [src, Fin.append_left]; rfl
        | right i => simp only [src, Fin.append_left, Fin.append_right]; rfl
      | right i => simp only [src, Fin.append_right]; exact hb i
    rw [e, List.ofFn_fin_append, List.ofFn_fin_append]
    exact N.valq l _ _ _ p.val p.2
  have step1 : ∀ s, Maps c1 (bas (s, a)) (bas (s, aq s)) := by
    intro s
    refine h1 s s a (aq s) (scr_of ha) (eq_xorAt htT _ _ _ (fun p => ?_) (fun i hi => ?_))
    · show aq s (aT (Fin.castLE hlen p)) = xor (a (aT (Fin.castLE hlen p))) _
      rw [aq_T, ha.2, Bool.false_xor, valG s a (fun _ => rfl) p]
    · rcases i with i | i
      · rfl
      · exact aq_off s i (fun p hp => hi p (congrArg Sum.inr hp))
  have step2 : ∀ s, Maps c2 (bas (s, aq s)) (bas (flipW rv l s, aq s)) := by
    intro s
    refine h2 s (flipW rv l s) (aq s) (aq s) (aq_scr s) (eq_xorAt htW _ _ _ (fun p => ?_)
      (fun i hi => ?_))
    · show lbit (flipW rv l s) (lW (st.inW.get p))
        = xor (lbit s (lW (st.inW.get p))) _
      have e : (List.ofFn fun i : Fin st.inW.length =>
          inp (List.ofFn fun i => Sum.elim (lbit s) (aq s) (tT i)) i).getD p.val false
          = (Q s).getD p.val false := by
        rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
        unfold inp
        rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
        exact aq_T s p
      rw [e, ← flipMask_get st.inW hnd (Q s) p]
      rfl
    · rcases i with ((k | i) | i)
      · have hk : k ∉ st.inW := by
          intro hk
          obtain ⟨p, hp⟩ := List.mem_iff_get.1 hk
          exact hi p (by simp only [tW, hp])
        show xor (s.1.1 k) (flipMask st.inW (Q s) k) = s.1.1 k
        rw [flipMask_notMem _ _ _ hk, Bool.xor_false]
      · rcases i with i | i | i <;> rfl
      · rfl
  have step3 : ∀ s, Maps c1 (bas (flipW rv l s, aq s)) (bas (flipW rv l s, a)) := by
    intro s
    have hQ : Q (flipW rv l s) = Q s := by
      change x.fullQuery rv (toBits (s.1.2.2 l)) l (flipW rv l s).1.1
        = x.fullQuery rv (toBits (s.1.2.2 l)) l s.1.1
      refine query_flip hS rv l _ _ _ fun b hb => ?_
      change xor (s.1.1 b) (flipMask st.inW (Q s) b) = s.1.1 b
      rw [flipMask_notMem _ _ _ hb, Bool.xor_false]
    refine h1 (flipW rv l s) (flipW rv l s) (aq s) a (aq_scr s) (eq_xorAt htT _ _ _
      (fun p => ?_) (fun i hi => ?_))
    · show a (aT (Fin.castLE hlen p)) = xor (aq s (aT (Fin.castLE hlen p))) _
      rw [valG (flipW rv l s) (aq s) (aq_V s) p, hQ, aq_T, ha.2, Bool.xor_self]
    · rcases i with i | i
      · rfl
      · exact (aq_off s i (fun p hp => hi p (congrArg Sum.inr hp))).symm
  have hperm : Circuit.unitary (c1 ++ c2 ++ c1) *ᵥ V1 a ψ = V1 a (fun s => ψ (flipW rv l s)) :=
    perm_V1 _ a a ψ _ (flipW_inv hS rv l) (fun s => ((step1 s).append (step2 s)).append (step3 s))
  rw [unitary_append, ← Matrix.mulVec_mulVec, hperm, eW_V1]
  congr 1
  funext s
  obtain ⟨⟨w, re⟩, o⟩ := s
  have hu : (x.lift (x.uVer rv l) *ᵥ ψ) ((w, re), o)
      = ∑ w', st.op (x.fullQuery rv (toBits (re.2 l)) l w') w w' * ψ ((w', re), o) := by
    unfold Matrix.mulVec dotProduct
    rw [Fintype.sum_prod_type]
    have e1 : ∀ s' : x.Sp, ∑ o', x.lift (x.uVer rv l) ((w, re), o) (s', o') * ψ (s', o')
        = x.uVer rv l (w, re) s' * ψ (s', o) := by
      intro s'
      rw [Finset.sum_eq_single o]
      · simp [RedCtx.lift]
      · intro o' _ ho
        simp [RedCtx.lift, Ne.symm ho]
      · simp
    simp only [e1]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun w' _ => ?_
    rw [Finset.sum_eq_single re]
    · simp only [RedCtx.uVer, Matrix.of_apply, if_true]
      rfl
    · intro y _ hy
      simp only [RedCtx.uVer, Matrix.of_apply, if_neg (Ne.symm hy), zero_mul]
    · simp
  rw [hu]
  have hop : ∀ (q : Bits) (w' : x.Wq), st.op q w w'
      = Circuit.unitary st.circ w (fun b => xor (w' b) (flipMask st.inW q b)) := by
    intro q w'
    unfold RoundStep.op
    rw [Matrix.mul_apply]
    rw [Finset.sum_eq_single (fun b => xor (w' b) (flipMask st.inW q b))]
    · simp [loadX]
    · intro y _ hy
      simp [loadX, hy]
    · simp
  simp only [hop]
  set v : x.Wq → x.Wq := fun w' => fun b => xor (w' b)
    (flipMask st.inW (x.fullQuery rv (toBits (re.2 l)) l w') b) with hv
  have inv : Function.Involutive v := by
    intro w'
    have := flipW_inv hS rv l ((w', re), o)
    exact congrArg (fun p : x.Tp => p.1.1) this
  have hf : ∀ w', flipW rv l ((w', re), o) = ((v w', re), o) := fun _ => rfl
  unfold actW setW
  simp only [hf]
  refine (Fintype.sum_equiv (Function.Involutive.toPerm _ inv) _ _ (fun w' => ?_)).symm
  simp only [Function.Involutive.coe_toPerm]
  change Circuit.unitary st.circ w (v w') * ψ ((w', re), o)
    = Circuit.unitary st.circ w (v w') * ψ ((v (v w'), re), o)
  rw [inv w']

include hS in
lemma uChain_circ (M : ℕ) (hM : ∀ l : Fin x.m, 3 * (19 * N.t) + (x.B.stepAt l).circ.length ≤ M)
    (r0 : ℕ) : ∃ c : QCircuit (n1 x S nrv), c.length ≤ x.m * M ∧
    ∀ a, Clean a → Rz a c (x.lift (x.uChain (rvA N a) r0)) := by
  have lmul : ∀ A B : Matrix x.Sp x.Sp ℂ, x.lift (A * B) = x.lift A * x.lift B := by
    intro A B
    ext p q
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    unfold RedCtx.lift
    simp only [Matrix.of_apply]
    split_ifs with h
    · rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_eq_single p.2]
      · simp [h]
      · intro o _ ho
        simp [Ne.symm ho]
      · simp
    · refine (Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun o _ => ?_).symm
      by_cases h1 : p.2 = o
      · have : ¬ o = q.2 := fun e => h (h1.trans e)
        simp [this]
      · simp [h1]
  have lone : x.lift (1 : Matrix x.Sp x.Sp ℂ) = 1 := by
    ext p q
    simp only [RedCtx.lift, Matrix.of_apply, Matrix.one_apply, Prod.ext_iff]
    by_cases h1 : p.1 = q.1 <;> by_cases h2 : p.2 = q.2 <;> simp [h1, h2]
  have key : ∀ L : List (Fin x.m), ∃ c : QCircuit (n1 x S nrv), c.length ≤ L.length * M ∧
      ∀ a, Clean a → Rz a c (x.lift ((L.map (x.uVer (rvA N a))).reverse.prod)) := by
    intro L
    induction L with
    | nil =>
      refine ⟨[], by simp, fun a _ => ?_⟩
      simp only [List.map_nil, List.reverse_nil, List.prod_nil, lone]
      exact Rz.nil a
    | cons l L ih =>
      obtain ⟨c, hc, h⟩ := ih
      obtain ⟨c', hc', h'⟩ := uVer_circ N hS l
      refine ⟨c' ++ c, ?_, fun a ha => ?_⟩
      · simp only [List.length_append, List.length_cons, Nat.add_mul, one_mul]
        have := hc'.trans (hM l)
        omega
      · have := (h' a ha).append (h a ha)
        rw [List.map_cons, List.reverse_cons, List.prod_append, List.prod_singleton, lmul]
        exact this
  obtain ⟨c, hc, h⟩ := key ((List.finRange x.m).filter fun l : Fin x.m => r0 ≤ (l : ℕ))
  refine ⟨c, hc.trans (Nat.mul_le_mul_right _ ?_), fun a ha => h a ha⟩
  exact (List.length_filter_le _ _).trans (by simp)

/-! ### Tests -/

/-- `c` XORs the predicate `τ` of the logical state into the flag wire `F`. -/
def FlagT (c : QCircuit (n1 x S nrv)) (F : AI x S nrv) (a : AI x S nrv → Bool)
    (τ : x.Sp → Bool) : Prop :=
  ∀ t : x.Tp, Maps c (bas (t, a)) (bas (t, Function.update a F (xor (a F) (τ t.1))))

def flipO (τ : x.Sp → Bool) (t : x.Tp) : x.Tp := (t.1, if τ t.1 then t.2.rev else t.2)

lemma flipO_inv (τ : x.Sp → Bool) : Function.Involutive (flipO τ) := by
  rintro ⟨s, o⟩
  simp only [flipO]
  split_ifs <;> simp

/-- `c` XORs `τ` into `O`. -/
def OT (c : QCircuit (n1 x S nrv)) (a : AI x S nrv → Bool) (τ : x.Sp → Bool) : Prop :=
  ∀ t : x.Tp, Maps c (bas (t, a)) (bas (flipO τ t, a))

/-- Either target wire. -/
lemma test_circ {nin t : ℕ} (G : (ℕ → Bool) → List Bool) (hG : Net G t) (ht : t ≤ S)
    (el : Fin nin → LI x) (nv : ℕ) (ev : Fin nv → Fin nrv) (hev : Function.Injective ev)
    (hel : Function.Injective el) (heO : ∀ i, el i ≠ lO) :
    (∀ (l : Fin x.m) (k : Fin 3), ∃ c : QCircuit (n1 x S nrv), c.length ≤ 18 * t + 1 ∧
      ∀ a, ScrClean a → ∀ τ : x.Sp → Bool, (∀ s : x.Tp,
        (G (inp (List.ofFn (Fin.append (fun i => lbit s (el i))
          (fun i => a (aV (ev i))))))).getD 0 false = τ s.1) → FlagT c (aF l k) a τ) ∧
    ∃ c : QCircuit (n1 x S nrv), c.length ≤ 18 * t + 1 ∧
      ∀ a, ScrClean a → ∀ τ : x.Sp → Bool, (∀ s : x.Tp,
        (G (inp (List.ofFn (Fin.append (fun i => lbit s (el i))
          (fun i => a (aV (ev i))))))).getD 0 false = τ s.1) → OT c a τ := by
  let src : Fin (nin + nv) → Idx x S nrv :=
    Fin.append (fun i => .inl (el i)) (fun i => .inr (aV (ev i)))
  have hsrc : Function.Injective src := by
    refine Fin.append_injective_iff.2 ⟨fun a b h => hel (Sum.inl.inj h), fun a b h => ?_,
      fun i j => by simp⟩
    exact hev (by simpa using h)
  have src_cases : ∀ (P : Idx x S nrv → Prop), (∀ k, P (.inl (el k))) →
      (∀ k, P (.inr (aV (ev k)))) → ∀ i, P (src i) := by
    intro P h1 h2 i
    induction i using Fin.addCases with
    | left i => simp only [src, Fin.append_left]; exact h1 i
    | right i => simp only [src, Fin.append_right]; exact h2 i
  have src_val : ∀ (s : x.Tp) (a : AI x S nrv → Bool),
      (fun i => Sum.elim (lbit s) a (src i))
        = Fin.append (fun i => lbit s (el i)) (fun i => a (aV (ev i))) := by
    intro s a
    funext i
    induction i using Fin.addCases with
    | left i => simp only [src, Fin.append_left]; rfl
    | right i => simp only [src, Fin.append_right]; rfl
  have one : Function.Injective (fun _ : Fin 1 => (0 : Fin 1)) := fun a b _ => Subsingleton.elim a b
  constructor
  · intro l k
    have htg : Function.Injective (fun _ : Fin 1 => (.inr (aF l k) : Idx x S nrv)) :=
      fun a b _ => Subsingleton.elim a b
    obtain ⟨c, hc, h⟩ := xg' (x := x) (S := S) (nrv := nrv) G hG ht src hsrc _ htg
      (fun i j => src_cases (fun s => s ≠ .inr (aF l k)) (fun k' => by simp)
        (fun k' => by simp) i)
      (fun i k' => src_cases (fun s => s ≠ .inr (aS k')) (fun k' => by simp)
        (fun k' => by simp) i)
      (fun j k' => by simp)
    refine ⟨c, hc, fun a ha τ hτ s => ?_⟩
    refine h s s a _ ha (eq_xorAt htg _ _ _ (fun j => ?_) (fun i hi => ?_))
    · show Function.update a (aF l k) (xor (a (aF l k)) (τ s.1)) (aF l k)
        = xor (a (aF l k)) _
      rw [Function.update_self, src_val]
      have : j.val = 0 := by omega
      rw [this]
      exact congrArg (xor _) (hτ s).symm
    · rcases i with i | i
      · rfl
      · refine Function.update_of_ne (fun e => hi 0 ?_) _ _
        rw [e]
  · have htg : Function.Injective (fun _ : Fin 1 => (.inl lO : Idx x S nrv)) :=
      fun a b _ => Subsingleton.elim a b
    obtain ⟨c, hc, h⟩ := xg' (x := x) (S := S) (nrv := nrv) G hG ht src hsrc _ htg
      (fun i j => src_cases (fun s => s ≠ .inl lO)
        (fun k' => fun e => heO k' (Sum.inl.inj e)) (fun k' => by simp) i)
      (fun i k' => src_cases (fun s => s ≠ .inr (aS k')) (fun k' => by simp)
        (fun k' => by simp) i)
      (fun j k' => by simp)
    refine ⟨c, hc, fun a ha τ hτ s => ?_⟩
    refine h s (flipO τ s) a a ha (eq_xorAt htg _ _ _ (fun j => ?_) (fun i hi => ?_))
    · show lbit (flipO τ s) lO = xor (lbit s lO) _
      rw [src_val]
      have : j.val = 0 := by omega
      rw [this, hτ s]
      show decide ((if τ s.1 then s.2.rev else s.2) = 1) = xor (decide (s.2 = 1)) (τ s.1)
      generalize s.2 = o
      cases τ s.1 <;> fin_cases o <;> decide
    · rcases i with ((k | i) | i)
      · rfl
      · rcases i with i | i | i
        · rfl
        · rfl
        · exact absurd rfl (hi 0)
      · rfl

/-! ### Projectors conjugated by a circuit -/

/-- `Mᴴ diag(τ) M`. -/
noncomputable def projOf (M : Matrix x.Sp x.Sp ℂ) (τ : x.Sp → Bool) : Matrix x.Sp x.Sp ℂ :=
  Mᴴ * Matrix.diagonal (fun s => if τ s then 1 else 0) * M

lemma lift_mulVec (M : Matrix x.Sp x.Sp ℂ) (ψ : x.Tp → ℂ) (t : x.Tp) :
    (x.lift M *ᵥ ψ) t = (M *ᵥ fun s => ψ (s, t.2)) t.1 := by
  unfold Matrix.mulVec dotProduct
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_eq_single t.2]
  · simp [RedCtx.lift]
  · intro o _ ho
    simp [RedCtx.lift, Ne.symm ho]
  · simp

lemma lift_conjT (M : Matrix x.Sp x.Sp ℂ) : (x.lift M)ᴴ = x.lift Mᴴ := by
  ext p q
  simp only [Matrix.conjTranspose_apply, RedCtx.lift, Matrix.of_apply]
  by_cases h : p.2 = q.2
  · simp [h]
  · simp [h, Ne.symm h]

lemma conj_split (M : Matrix x.Sp x.Sp ℂ) (hM : Mᴴ * M = 1) (τ : x.Sp → Bool)
    (g g' : x.Sp → ℂ) (s : x.Sp) :
    (Mᴴ *ᵥ fun s' => if τ s' then (M *ᵥ g') s' else (M *ᵥ g) s') s
      = (projOf M τ *ᵥ g') s + ((1 - projOf M τ) *ᵥ g) s := by
  set D : Matrix x.Sp x.Sp ℂ := Matrix.diagonal (fun s => if τ s then 1 else 0) with hD
  have h1 : (fun s' => if τ s' then (M *ᵥ g') s' else (M *ᵥ g) s')
      = D *ᵥ (M *ᵥ g') + (1 - D) *ᵥ (M *ᵥ g) := by
    funext s'
    have hp : ∀ v : x.Sp → ℂ, (D *ᵥ v) s' = if τ s' then v s' else 0 := by
      intro v
      rw [hD, Matrix.mulVec_diagonal]
      split_ifs <;> simp
    simp only [Pi.add_apply, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, hp]
    split_ifs <;> simp
  have h2 : (1 - projOf M τ) = Mᴴ * (1 - D) * M := by
    unfold projOf
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hM]
  rw [h1, h2, Matrix.mulVec_add, Pi.add_apply]
  unfold projOf
  simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rfl

/-- Recording the outcome of the projector into a fresh flag. -/
lemma rec_circ (c d : QCircuit (n1 x S nrv)) (M : Matrix x.Sp x.Sp ℂ) (τ : x.Sp → Bool)
    (a : AI x S nrv → Bool) (F : AI x S nrv) (hF : a F = false)
    (h0 : Rz a c (x.lift M)) (h1 : Rz (Function.update a F true) c (x.lift M))
    (hd : FlagT d F a τ) (ψ : x.Tp → ℂ) :
    Circuit.unitary (c ++ d ++ cinv c) *ᵥ V1 a ψ
      = V1 (Function.update a F true) (x.lift (projOf M τ) *ᵥ ψ)
        + V1 a (x.lift (1 - projOf M τ) *ᵥ ψ) := by
  have hM : Mᴴ * M = 1 := by
    have := h0.isometry
    rw [lift_conjT] at this
    ext s s'
    have e := congrFun (congrFun this (s, 0)) (s', 0)
    rw [Matrix.mul_apply, Fintype.sum_prod_type] at e
    rw [Matrix.mul_apply]
    have e1 : ∀ s'' : x.Sp, ∑ o, x.lift Mᴴ (s, 0) (s'', o) * x.lift M (s'', o) (s', 0)
        = Mᴴ s s'' * M s'' s' := by
      intro s''
      rw [Finset.sum_eq_single 0]
      · simp [RedCtx.lift]
      · intro o _ ho
        simp [RedCtx.lift, Ne.symm ho]
      · simp
    simp only [e1] at e
    rw [e]
    simp [Matrix.one_apply]
  set a1 := Function.update a F true with ha1
  set φ := x.lift M *ᵥ ψ with hφ
  have hd' : ∀ t : x.Tp, Maps d (bas (t, a)) (bas (t, if τ t.1 then a1 else a)) := by
    intro t
    have := hd t
    rw [hF, Bool.false_xor] at this
    cases h : τ t.1
    · rw [h] at this
      rw [if_neg Bool.false_ne_true]
      have e : Function.update a F false = a := by rw [← hF]; exact Function.update_eq_self _ _
      rwa [e] at this
    · rw [h] at this
      rwa [if_pos rfl]
  have mid : Circuit.unitary d *ᵥ V1 a φ
      = V1 a1 (fun t => if τ t.1 then φ t else 0) + V1 a (fun t => if τ t.1 then 0 else φ t) := by
    rw [map_V1 d a φ (fun t => (t, if τ t.1 then a1 else a)) hd', V1_sum, V1_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    cases h : τ t.1 <;> simp
  rw [unitary_append, unitary_append, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h0, mid,
    Matrix.mulVec_add, h1.inv, h0.inv, lift_conjT]
  congr 1
  · congr 1
    funext t
    rw [lift_mulVec, lift_mulVec]
    unfold projOf
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
    congr 2
    rw [← Matrix.mulVec_mulVec]
    funext s
    rw [Matrix.mulVec_diagonal]
    have e : φ (s, t.2) = (M *ᵥ fun s => ψ (s, t.2)) s := lift_mulVec M ψ (s, t.2)
    rw [e]
    split_ifs <;> simp
  · congr 1
    funext t
    rw [lift_mulVec, lift_mulVec]
    have h2 : (1 - projOf M τ) = Mᴴ * (1 - Matrix.diagonal (fun s => if τ s then 1 else 0)) * M := by
      unfold projOf
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hM]
    rw [h2, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
    congr 2
    rw [← Matrix.mulVec_mulVec]
    funext s
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Matrix.mulVec_diagonal]
    have e : φ (s, t.2) = (M *ᵥ fun s => ψ (s, t.2)) s := lift_mulVec M ψ (s, t.2)
    rw [e]
    split_ifs <;> simp

lemma flat_cNot (P : Matrix x.Sp x.Sp ℂ) (g : x.Tp → ℂ) (t : x.Tp) :
    (L56.flatten (cNot P) *ᵥ g) t
      = ((1 - P) *ᵥ fun s => g (s, t.2)) t.1 + (P *ᵥ fun s => g (s, t.2.rev)) t.1 :=
  L54.flat_cNot x P g t.1 t.2

/-- The controlled-NOT of the projector, on `O`. -/
lemma cnot_circ (c d : QCircuit (n1 x S nrv)) (M : Matrix x.Sp x.Sp ℂ) (τ : x.Sp → Bool)
    (a : AI x S nrv → Bool) (h0 : Rz a c (x.lift M)) (hd : OT d a τ) :
    Rz a (c ++ d ++ cinv c) (L56.flatten (cNot (projOf M τ))) := by
  have hM : Mᴴ * M = 1 := by
    have := h0.isometry
    rw [lift_conjT] at this
    ext s s'
    have e := congrFun (congrFun this (s, 0)) (s', 0)
    rw [Matrix.mul_apply, Fintype.sum_prod_type] at e
    rw [Matrix.mul_apply]
    have e1 : ∀ s'' : x.Sp, ∑ o, x.lift Mᴴ (s, 0) (s'', o) * x.lift M (s'', o) (s', 0)
        = Mᴴ s s'' * M s'' s' := by
      intro s''
      rw [Finset.sum_eq_single 0]
      · simp [RedCtx.lift]
      · intro o _ ho
        simp [RedCtx.lift, Ne.symm ho]
      · simp
    simp only [e1] at e
    rw [e]
    simp [Matrix.one_apply]
  intro ψ
  set φ := x.lift M *ᵥ ψ with hφ
  have mid : Circuit.unitary d *ᵥ V1 a φ = V1 a (fun t => φ (flipO τ t)) :=
    perm_V1 d a a φ _ (flipO_inv τ) hd
  rw [unitary_append, unitary_append, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h0, mid,
    h0.inv, lift_conjT]
  congr 1
  funext t
  rw [lift_mulVec, flat_cNot, add_comm,
    ← conj_split M hM τ (fun s => ψ (s, t.2)) (fun s => ψ (s, t.2.rev)) t.1]
  have e : (fun s => φ (flipO τ (s, t.2)))
      = (fun s' => if τ s' then (M *ᵥ fun s => ψ (s, t.2.rev)) s'
          else (M *ᵥ fun s => ψ (s, t.2)) s') := by
    funext s'
    unfold flipO
    cases h : τ s'
    · simp only [h, Bool.false_eq_true, if_false]
      exact lift_mulVec M ψ _
    · simp only [h, if_true]
      exact lift_mulVec M ψ _
  rw [e]

end TightPQRepetition.Main.Dev.T51Q
end

section
set_option autoImplicit false

/-! Algorithm 1: preparation of the encryption state, reflections about it, swaps and the rotation
circuits. -/

namespace TightPQRepetition.Main.Dev.T51Q

open QAlgorithms Matrix TightPQRepetition.Main TightPQRepetition.Main.Dev.Circ
  TightPQRepetition.Main.Dev.Rev TightPQRepetition.Main.Dev.Prob
open TightPQRepetition.Main.Dev.L54 (cinv unitary_cinv length_cinv)
open scoped ComplexConjugate Classical

variable {x : RedCtx} {S nrv : ℕ}

/-! ### Operators on `R E` -/

def wOf (M : Matrix x.RE x.RE ℂ) : Matrix x.Sp x.Sp ℂ :=
  Matrix.of fun s s' => if s.1 = s'.1 then M s.2 s'.2 else 0

lemma lift_wOf (M : Matrix x.RE x.RE ℂ) (ψ : x.Tp → ℂ) (t : x.Tp) :
    (x.lift (wOf M) *ᵥ ψ) t = (M *ᵥ fun re => ψ ((t.1.1, re), t.2)) t.1.2 := by
  rw [lift_mulVec]
  unfold Matrix.mulVec dotProduct wOf
  rw [Fintype.sum_prod_type, Finset.sum_eq_single t.1.1]
  · simp
  · intro w _ hw
    simp [Ne.symm hw]
  · simp

lemma lift_mul' (A B : Matrix x.Sp x.Sp ℂ) (ψ : x.Tp → ℂ) :
    x.lift B *ᵥ (x.lift A *ᵥ ψ) = x.lift (B * A) *ᵥ ψ := by
  funext t
  rw [lift_mulVec, lift_mulVec, ← Matrix.mulVec_mulVec]
  congr 2
  funext s
  exact lift_mulVec A ψ (s, t.2)

lemma wOf_mul (M N : Matrix x.RE x.RE ℂ) : wOf M * wOf N = wOf (M * N) := by
  ext ⟨w, re⟩ ⟨w', re'⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  unfold wOf
  simp only [Matrix.of_apply]
  rw [Finset.sum_eq_single w]
  · by_cases h : w = w'
    · simp [h, Matrix.mul_apply]
    · simp [h]
  · intro v _ hv
    simp [Ne.symm hv]
  · simp

lemma Rz_comp {a : AI x S nrv → Bool} {c d : QCircuit (n1 x S nrv)} {M N : Matrix x.RE x.RE ℂ}
    (h : Rz a c (x.lift (wOf M))) (k : Rz a d (x.lift (wOf N))) :
    Rz a (c ++ d) (x.lift (wOf (N * M))) := fun ψ => by
  have := h.append k ψ
  rw [this, ← Matrix.mulVec_mulVec, lift_mul', wOf_mul]

/-! ### Hadamard gates on `R` -/

def rbit (re : x.RE) (i : RI x) : Bool := re.1 i.1 i.2

def updR (re : x.RE) (i : RI x) (b : Bool) : x.RE :=
  (fun l k => if (⟨l, k⟩ : RI x) = i then b else re.1 l k, re.2)

noncomputable def hM (i : RI x) : Matrix x.RE x.RE ℂ :=
  Matrix.of fun re re' =>
    ∑ b : Bool, if re' = updR re i b then QAlgorithms.hadamard (rbit re i) b else 0

lemma hM_mulVec (i : RI x) (f : x.RE → ℂ) (re : x.RE) :
    (hM i *ᵥ f) re = ∑ b : Bool, QAlgorithms.hadamard (rbit re i) b * f (updR re i b) := by
  unfold Matrix.mulVec dotProduct hM
  simp only [Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

noncomputable def hCirc (x : RedCtx) (S nrv : ℕ) (i : RI x) : QCircuit (n1 x S nrv) :=
  [hApp (iw x S nrv (.inl (lR i)))]

lemma hCirc_Rz (i : RI x) (a : AI x S nrv → Bool) :
    Rz a (hCirc x S nrv i) (x.lift (wOf (hM i))) := by
  intro ψ
  refine V1_ext _ _ fun t a' => ?_
  rw [hCirc, unitary_cons, unitary_nil, one_mul, hApp_mulVec, V1_bas]
  have hb : bas (t, a') (iw x S nrv (.inl (lR i))) = rbit t.1.2 i := by
    rw [bas_l]; rfl
  have hu : ∀ b, Function.update (bas (t, a')) (iw x S nrv (.inl (lR i))) b
      = bas (((t.1.1, updR t.1.2 i b), t.2), a') := by
    intro b
    funext j
    obtain ⟨k, rfl⟩ := (iw x S nrv).surjective j
    by_cases h : k = .inl (lR i)
    · subst h
      rw [Function.update_self, bas_l]
      show b = if (⟨i.1, i.2⟩ : RI x) = i then b else _
      rw [if_pos rfl]
    · rw [Function.update_of_ne (fun e => h ((iw x S nrv).injective e))]
      rcases k with ((k | k | k | k) | k)
      · rw [bas_l, bas_l]; rfl
      · rw [bas_l, bas_l]
        show t.1.2.1 k.1 k.2 = if (⟨k.1, k.2⟩ : RI x) = i then b else t.1.2.1 k.1 k.2
        rw [if_neg]
        intro e
        apply h
        rw [← e]
      · rw [bas_l, bas_l]; rfl
      · rw [bas_l, bas_l]; rfl
      · rw [bas_a, bas_a]
  rw [hb]
  simp only [hu, V1_bas]
  split_ifs with h
  · rw [lift_wOf, hM_mulVec]
  · simp

/-- The point mass at `R = E = 0`. -/
def reZ (x : RedCtx) : x.RE := (fun _ _ => false, fun _ _ => false)

noncomputable def delta0 (x : RedCtx) : x.RE → ℂ := fun re => if re = reZ x then 1 else 0

noncomputable def hAmp (L : List (RI x)) : x.RE → ℂ := fun re =>
  if re.2 = (fun _ _ => false) ∧ ∀ i, i ∉ L → rbit re i = false then
    ((Real.sqrt 2 : ℂ)⁻¹) ^ L.length else 0

lemma delta0_eq : delta0 x = hAmp ([] : List (RI x)) := by
  funext re
  unfold delta0 hAmp
  have : re = reZ x ↔ (re.2 = (fun _ _ => false) ∧ ∀ i, i ∉ ([] : List (RI x)) → rbit re i = false) := by
    constructor
    · rintro rfl
      exact ⟨rfl, fun _ _ => rfl⟩
    · rintro ⟨h1, h2⟩
      exact Prod.ext (funext fun l => funext fun k => h2 ⟨l, k⟩ (by simp)) h1
  simp [this]

lemma hs_exists (a0 : Unit) (L : List (RI x)) (hL : L.Nodup) :
    ∃ (c : QCircuit (n1 x S nrv)) (M : Matrix x.RE x.RE ℂ), c.length ≤ L.length ∧
      (∀ a : AI x S nrv → Bool, Rz a c (x.lift (wOf M))) ∧ M *ᵥ delta0 x = hAmp L := by
  induction L using List.reverseRecOn with
  | nil =>
    refine ⟨[], 1, by simp, fun a => ?_, ?_⟩
    · have : x.lift (wOf (1 : Matrix x.RE x.RE ℂ)) = 1 := by
        ext p q
        simp only [RedCtx.lift, wOf, Matrix.of_apply, Matrix.one_apply, Prod.ext_iff]
        by_cases h1 : p.1.1 = q.1.1 <;> by_cases h2 : p.1.2.1 = q.1.2.1 <;>
          by_cases h3 : p.1.2.2 = q.1.2.2 <;> by_cases h4 : p.2 = q.2 <;> simp [h1, h2, h3, h4]
      rw [this]
      exact Rz.nil a
    · rw [Matrix.one_mulVec, delta0_eq]
  | append_singleton L i ih =>
    have hi : i ∉ L := by
      intro h
      exact (List.nodup_append.1 hL).2.2 i h i (by simp) rfl
    obtain ⟨c, M, hc, hz, hM'⟩ := ih (List.nodup_append.1 hL).1
    refine ⟨c ++ hCirc x S nrv i, hM i * M, by simpa [hCirc] using hc,
      fun a => Rz_comp (hz a) (hCirc_Rz i a), ?_⟩
    rw [← Matrix.mulVec_mulVec, hM']
    funext re
    rw [hM_mulVec, Fintype.sum_bool]
    have hup : ∀ b, hAmp L (updR re i b) = if b = false then
        (if re.2 = (fun _ _ => false) ∧ ∀ j, j ∉ L ++ [i] → rbit re j = false then
          ((Real.sqrt 2 : ℂ)⁻¹) ^ L.length else 0) else 0 := by
      intro b
      have hrb : ∀ j, rbit (updR re i b) j = if j = i then b else rbit re j := fun j => rfl
      unfold hAmp
      have : ((updR re i b).2 = (fun _ _ => false) ∧ ∀ j, j ∉ L → rbit (updR re i b) j = false) ↔
          (b = false ∧ (re.2 = (fun _ _ => false) ∧ ∀ j, j ∉ L ++ [i] → rbit re j = false)) := by
        constructor
        · rintro ⟨h1, h2⟩
          have hb : b = false := by
            have := h2 i hi
            rwa [hrb, if_pos rfl] at this
          refine ⟨hb, h1, fun j hj => ?_⟩
          rw [List.mem_append, List.mem_singleton, not_or] at hj
          have := h2 j hj.1
          rwa [hrb, if_neg hj.2] at this
        · rintro ⟨hb, h1, h2⟩
          refine ⟨h1, fun j hj => ?_⟩
          rw [hrb]
          split_ifs with e
          · exact hb
          · exact h2 j (by rw [List.mem_append, List.mem_singleton, not_or]; exact ⟨hj, e⟩)
      simp only [this]
      cases b <;> simp
    rw [hup, hup]
    simp only [Bool.true_eq_false, if_false, mul_zero, zero_add, if_true]
    unfold hAmp
    have hh : QAlgorithms.hadamard (rbit re i) false = (Real.sqrt 2 : ℂ)⁻¹ := by
      simp [QAlgorithms.hadamard]
    rw [hh, List.length_append, List.length_singleton, pow_succ']
    split_ifs <;> simp

/-! ### Writing the ciphertexts -/

/-- The plaintext written by the preparation circuit: zeros for the dummy. -/
def headA (a : AI x S nrv → Bool) (rnd : Fin x.m) (d : Bool) : Bits :=
  if d then zeros (x.V.qLen x.lam rnd) else List.ofFn fun k => a (aQ rnd k)

def prevA (a : AI x S nrv → Bool) (rnd : Fin x.m) : Bits := List.ofFn fun k => a (aK rnd k)

/-- The state prepared by the circuit. -/
noncomputable def phiA (a : AI x S nrv → Bool) (rnd : Fin x.m) (d : Bool) :
    EuclideanSpace ℂ x.RE := x.encState rnd (headA a rnd d) (prevA a rnd)

noncomputable def msgb (a : AI x S nrv → Bool) (rnd : Fin x.m) (d : Bool) (r : x.Rr)
    (l : Fin x.m) (j : Fin (x.eLen l)) : Bool :=
  (x.msgAt rnd (headA a rnd d) (prevA a rnd) r l).getD j false

noncomputable def xorE (a : AI x S nrv → Bool) (rnd : Fin x.m) (d : Bool) (L : List (Fin x.m))
    (re : x.RE) : x.RE :=
  (re.1, fun l k => if l ∈ L then xor (re.2 l k) (msgb a rnd d re.1 l k) else re.2 l k)

variable (N : Nets x S nrv)

lemma msg_circ (rnd l : Fin x.m) (d : Bool) (hl : rnd ≤ l) :
    ∃ c : QCircuit (n1 x S nrv), c.length ≤ 19 * N.t ∧
      ∀ a, Clean a → ∀ t : x.Tp,
        Maps c (bas (t, a)) (bas (((t.1.1, xorE a rnd d [l] t.1.2), t.2), a)) := by
  have heb : x.eLen l ≤ N.t := by
    refine le_trans ?_ N.hbank
    rw [Fintype.card_sum, Fintype.card_sigma, Fintype.card_sigma]
    refine le_add_left ?_
    have := Finset.single_le_sum (f := fun i : Fin x.m => Fintype.card (Fin (x.eLen i)))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
    simpa using this
  have hprev : (l : ℕ) - 1 < x.m := lt_of_le_of_lt (Nat.sub_le _ _) l.2
  have hpl : pl x l ≤ x.rLen (l.val - 1) := by unfold pl; split_ifs <;> omega
  let lp : Fin x.m := ⟨l.val - 1, hprev⟩
  let sK : Fin (x.E.skLen x.lam) → Idx x S nrv := fun k => .inr (aK rnd k)
  let sQ : Fin (x.V.qLen x.lam rnd) → Idx x S nrv := fun k => .inr (aQ rnd k)
  let sA : Fin (x.rLen l) → Idx x S nrv := fun k => .inl (lR ⟨l, k⟩)
  let sB : Fin (pl x l) → Idx x S nrv := fun k => .inl (lR ⟨lp, Fin.castLE hpl k⟩)
  let src := Fin.append (Fin.append (Fin.append sK sQ) sA) sB
  have hsK : Function.Injective sK := fun p q h => by simpa [sK] using h
  have hsQ : Function.Injective sQ := fun p q h => by simpa [sQ] using h
  have hsA : Function.Injective sA := fun p q h => by simpa [sA] using h
  have hsB : Function.Injective sB := fun p q h => by
    have h' : (⟨lp, Fin.castLE hpl p⟩ : RI x) = ⟨lp, Fin.castLE hpl q⟩ := by simpa [sB] using h
    exact Fin.castLE_injective _ (eq_of_heq (Sigma.mk.inj h').2)
  have h12 : Function.Injective (Fin.append sK sQ) :=
    Fin.append_injective_iff.2 ⟨hsK, hsQ, fun i j => by simp [sK, sQ]⟩
  have h123 : Function.Injective (Fin.append (Fin.append sK sQ) sA) := by
    refine Fin.append_injective_iff.2 ⟨h12, hsA, fun i j => ?_⟩
    induction i using Fin.addCases with
    | left i => rw [Fin.append_left]; simp [sK, sA]
    | right i => rw [Fin.append_right]; simp [sQ, sA]
  have hsrc : Function.Injective src := by
    refine Fin.append_injective_iff.2 ⟨h123, hsB, fun i j => ?_⟩
    have hj : (l : ℕ) ≠ 0 := by
      intro h
      have := j.2
      simp [pl, h] at this
    induction i using Fin.addCases with
    | left i =>
      induction i using Fin.addCases with
      | left i => simp only [Fin.append_left]; simp [sK, sB]
      | right i => simp only [Fin.append_left, Fin.append_right]; simp [sQ, sB]
    | right i =>
      simp only [Fin.append_right]
      intro h
      have h' : (⟨l, i⟩ : RI x) = ⟨lp, Fin.castLE hpl j⟩ := by simpa [sA, sB] using h
      have := congrArg Fin.val (Sigma.mk.inj h').1
      simp only [lp] at this
      omega
  have src_cases : ∀ (P : Idx x S nrv → Prop), (∀ k, P (sK k)) → (∀ k, P (sQ k)) →
      (∀ k, P (sA k)) → (∀ k, P (sB k)) → ∀ i, P (src i) := by
    intro P h1 h2 h3 h4 i
    induction i using Fin.addCases with
    | left i =>
      induction i using Fin.addCases with
      | left i =>
        induction i using Fin.addCases with
        | left i => simp only [src, Fin.append_left]; exact h1 i
        | right i => simp only [src, Fin.append_left, Fin.append_right]; exact h2 i
      | right i => simp only [src, Fin.append_left, Fin.append_right]; exact h3 i
    | right i => simp only [src, Fin.append_right]; exact h4 i
  let tg : Fin (x.eLen l) → Idx x S nrv := fun k => .inl (lE ⟨l, k⟩)
  have htg : Function.Injective tg := fun p q h => by simpa [tg] using h
  obtain ⟨c, hc, h⟩ := xg' (x := x) (S := S) (nrv := nrv) (N.Gm rnd l d) (N.netm rnd l d) N.ht
    src hsrc tg htg
    (fun i j => src_cases (fun s => s ≠ tg j) (fun k => by simp [sK, tg])
      (fun k => by simp [sQ, tg]) (fun k => by simp [sA, tg]) (fun k => by simp [sB, tg]) i)
    (fun i k => src_cases (fun s => s ≠ .inr (aS k)) (fun k' => by simp [sK])
      (fun k' => by simp [sQ]) (fun k' => by simp [sA]) (fun k' => by simp [sB]) i)
    (fun j k => by simp [tg])
  refine ⟨c, by omega, fun a ha t => ?_⟩
  refine h t _ a a (scr_of ha) (eq_xorAt htg _ _ _ (fun j => ?_) (fun i hi => ?_))
  · show (xorE a rnd d [l] t.1.2).2 l j = xor (t.1.2.2 l j) _
    unfold xorE
    simp only [List.mem_singleton, if_true]
    congr 1
    have e : (fun i => Sum.elim (lbit t) a (src i))
        = Fin.append (Fin.append (Fin.append (fun k => a (aK rnd k)) (fun k => a (aQ rnd k)))
            (t.1.2.1 l)) (fun k => t.1.2.1 lp (Fin.castLE hpl k)) := by
      funext i
      induction i using Fin.addCases with
      | left i =>
        induction i using Fin.addCases with
        | left i =>
          induction i using Fin.addCases with
          | left i => simp only [src, Fin.append_left]; rfl
          | right i => simp only [src, Fin.append_left, Fin.append_right]; rfl
        | right i => simp only [src, Fin.append_left, Fin.append_right]; rfl
      | right i => simp only [src, Fin.append_right]; rfl
    rw [e]
    simp only [List.ofFn_fin_append]
    rw [N.valm rnd l d hl]
    unfold msgb RedCtx.msgAt
    congr 2
    by_cases he : l = rnd
    · simp only [if_pos he]
      rfl
    · have hl0 : (l : ℕ) ≠ 0 := by
        intro h0
        exact he (le_antisymm (by
          show (l : ℕ) ≤ (rnd : ℕ)
          omega) hl)
      have hp : pl x l = x.rLen (l.val - 1) := by simp [pl, hl0]
      have e2 : (List.ofFn fun k => t.1.2.1 lp (Fin.castLE hpl k)) = toBits (t.1.2.1 lp) := by
        refine List.ext_getElem (by simp [toBits, hp]; rfl) fun n h1 h2 => ?_
        simp [toBits]
      simp only [if_neg he, dif_pos hprev]
      rw [e2]
  · rcases i with ((k | k | k | k) | k)
    · rfl
    · rfl
    · show (xorE a rnd d [l] t.1.2).2 k.1 k.2 = t.1.2.2 k.1 k.2
      obtain ⟨l', k'⟩ := k
      unfold xorE
      simp only [List.mem_singleton]
      split_ifs with e
      · subst e
        exact absurd rfl (hi k')
      · rfl
    · rfl
    · rfl

lemma msgs_circ (rnd : Fin x.m) (d : Bool) (L : List (Fin x.m)) (hL : L.Nodup)
    (hr : ∀ l ∈ L, rnd ≤ l) :
    ∃ c : QCircuit (n1 x S nrv), c.length ≤ L.length * (19 * N.t) ∧
      ∀ a, Clean a → ∃ M : Matrix x.RE x.RE ℂ, Rz a c (x.lift (wOf M)) ∧
        ∀ f : x.RE → ℂ, M *ᵥ f = fun re => f (xorE a rnd d L re) := by
  have one : x.lift (wOf (1 : Matrix x.RE x.RE ℂ)) = 1 := by
    ext p q
    simp only [RedCtx.lift, wOf, Matrix.of_apply, Matrix.one_apply, Prod.ext_iff]
    by_cases h1 : p.1.1 = q.1.1 <;> by_cases h2 : p.1.2.1 = q.1.2.1 <;>
      by_cases h3 : p.1.2.2 = q.1.2.2 <;> by_cases h4 : p.2 = q.2 <;> simp [h1, h2, h3, h4]
  induction L with
  | nil =>
    refine ⟨[], by simp, fun a _ => ⟨1, by rw [one]; exact Rz.nil a, fun f => ?_⟩⟩
    rw [Matrix.one_mulVec]
    funext re
    refine congrArg f ?_
    unfold xorE
    exact Prod.ext rfl (funext fun l' => funext fun k => by simp)
  | cons l L ih =>
    rw [List.nodup_cons] at hL
    obtain ⟨c, hc, h⟩ := ih hL.2 (fun l' hl' => hr l' (by simp [hl']))
    obtain ⟨c', hc', h'⟩ := msg_circ N rnd l d (hr l (by simp))
    refine ⟨c' ++ c, ?_, fun a ha => ?_⟩
    · simp only [List.length_append, List.length_cons, Nat.add_mul, one_mul]
      omega
    obtain ⟨M, hM1, hM2⟩ := h a ha
    set π : x.RE → x.RE := xorE a rnd d [l] with hπ
    have inv : Function.Involutive π := by
      rintro ⟨r, e⟩
      rw [hπ]
      unfold xorE
      refine Prod.ext rfl (funext fun l' => funext fun k => ?_)
      simp only
      split_ifs <;> simp
    set P : Matrix x.RE x.RE ℂ := Matrix.of fun re re' => if re' = π re then 1 else 0 with hP
    have hPf : ∀ f : x.RE → ℂ, P *ᵥ f = fun re => f (π re) := by
      intro f
      funext re
      unfold Matrix.mulVec dotProduct
      simp only [hP, Matrix.of_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, if_true]
    have hP1 : Rz a c' (x.lift (wOf P)) := by
      intro ψ
      have := perm_V1 (x := x) c' a a ψ (fun t => ((t.1.1, π t.1.2), t.2))
        (fun t => by
          obtain ⟨⟨w, re⟩, o⟩ := t
          simp only [inv re]) (h' a ha)
      rw [this]
      congr 1
      funext t
      rw [lift_wOf, hPf]
    refine ⟨M * P, Rz_comp hP1 hM1, fun f => ?_⟩
    rw [← Matrix.mulVec_mulVec, hM2, hPf]
    funext re
    show f (π (xorE a rnd d L re)) = f (xorE a rnd d (l :: L) re)
    refine congrArg f ?_
    rw [hπ]
    unfold xorE
    refine Prod.ext rfl (funext fun l' => funext fun k => ?_)
    simp only [List.mem_singleton, List.mem_cons]
    by_cases h1 : l' = l
    · subst h1
      simp [hL.1]
    · by_cases h2 : l' ∈ L <;> simp [h1, h2]

/-! ### Preparation of `|Enc⟩` -/

include N in
lemma prep_circ (hE : x.E.IsEfficient) (hV : x.V.IsEfficient) (rnd : Fin x.m) (d : Bool) :
    ∃ c : QCircuit (n1 x S nrv), c.length ≤ Fintype.card (RI x) + x.m * (19 * N.t) ∧
      ∀ a : AI x S nrv → Bool, Clean a → ∃ M : Matrix x.RE x.RE ℂ,
        (∀ a' : AI x S nrv → Bool, Clean a' → xorE a' rnd d = xorE a rnd d → Rz a' c (x.lift (wOf M))) ∧
        ∀ re, (M *ᵥ delta0 x) re = phiA a rnd d re := by
  let LR : List (RI x) := (Finset.univ.filter fun i : RI x => rnd ≤ i.1).toList
  let LE : List (Fin x.m) := (Finset.univ.filter fun l : Fin x.m => rnd ≤ l).toList
  obtain ⟨c1, M1, hc1, h1, hv1⟩ := hs_exists (x := x) (S := S) (nrv := nrv) () LR
    (Finset.nodup_toList _)
  obtain ⟨c2, hc2, h2⟩ := msgs_circ N rnd d LE (Finset.nodup_toList _)
    (fun l hl => by simpa [LE] using hl)
  have hLR : LR.length = ∑ l : Fin x.m, if rnd ≤ l then x.rLen l else 0 := by
    rw [Finset.length_toList]
    rw [Finset.card_filter, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only
    split_ifs <;> simp
  refine ⟨c1 ++ c2, ?_, fun a ha => ?_⟩
  · rw [List.length_append]
    have e1 : LR.length ≤ Fintype.card (RI x) := by
      rw [Finset.length_toList]; exact Finset.card_le_univ _
    have e2 : LE.length ≤ x.m := by
      rw [Finset.length_toList]
      exact (Finset.card_le_univ _).trans (by simp)
    have := Nat.mul_le_mul_right (19 * N.t) e2
    omega
  obtain ⟨M2, hM1, hM2⟩ := h2 a ha
  refine ⟨M2 * M1, fun a' ha' he => ?_, fun re => ?_⟩
  · obtain ⟨M2', hM1', hM2'⟩ := h2 a' ha'
    have e : M2' = M2 := by
      refine Matrix.mulVec_injective (funext fun f => ?_)
      rw [hM2', hM2, he]
    exact Rz_comp (h1 a') (e ▸ hM1')
  rw [← Matrix.mulVec_mulVec, hv1, hM2]
  show hAmp LR (xorE a rnd d LE re) = _
  unfold hAmp phiA RedCtx.encState
  have hhead : (headA a rnd d).length = x.V.qLen x.lam rnd := by
    unfold headA zeros
    split_ifs <;> simp
  have hmsg : ∀ l : Fin x.m, (x.msgAt rnd (headA a rnd d) (prevA a rnd) re.1 l).length
      = x.eLen l := fun l =>
    L56.msgAt_length x hE hV rnd _ _ hhead (Or.inr (by simp [prevA])) re.1 l
  have hmem : ∀ l, l ∈ LE ↔ rnd ≤ l := fun l => by simp [LE]
  have hmemR : ∀ i : RI x, i ∈ LR ↔ rnd ≤ i.1 := fun i => by simp [LR]
  have cond : ((xorE a rnd d LE re).2 = (fun _ _ => false) ∧
        ∀ i, i ∉ LR → rbit (xorE a rnd d LE re) i = false) ↔
      ((∀ l : Fin x.m, l < rnd → re.1 l = (fun _ => false) ∧ re.2 l = (fun _ => false)) ∧
        (∀ l : Fin x.m, rnd ≤ l → toBits (re.2 l)
          = x.msgAt rnd (headA a rnd d) (prevA a rnd) re.1 l)) := by
    have bits : ∀ l : Fin x.m, (toBits (re.2 l)
          = x.msgAt rnd (headA a rnd d) (prevA a rnd) re.1 l)
        ↔ ∀ k, xor (re.2 l k) (msgb a rnd d re.1 l k) = false := by
      intro l
      have hx : ∀ p q : Bool, xor p q = false ↔ p = q := by decide
      simp only [hx]
      constructor
      · intro h k
        unfold msgb
        rw [← h]
        simp [toBits]
      · intro h
        refine List.ext_getElem (by rw [hmsg]; simp [toBits]) fun k k1 k2 => ?_
        have hk : k < x.eLen l := by simpa [toBits] using k1
        have := h ⟨k, hk⟩
        unfold msgb at this
        rw [List.getD_eq_getElem _ _ k2] at this
        simpa [toBits] using this
    constructor
    · rintro ⟨hE0, hR0⟩
      have hE' : ∀ l k, (xorE a rnd d LE re).2 l k = false := fun l k =>
        congrFun (congrFun hE0 l) k
      refine ⟨fun l hl => ⟨funext fun k => ?_, funext fun k => ?_⟩, fun l hl => ?_⟩
      · exact hR0 ⟨l, k⟩ (fun h => not_le.2 hl ((hmemR _).1 h))
      · have := hE' l k
        unfold xorE at this
        simp only [hmem, if_neg (not_le.2 hl)] at this
        exact this
      · rw [bits]
        intro k
        have := hE' l k
        unfold xorE at this
        simp only [hmem, if_pos hl] at this
        exact this
    · rintro ⟨h0, h1⟩
      refine ⟨funext fun l => funext fun k => ?_, fun i hi => ?_⟩
      · unfold xorE
        simp only [hmem]
        split_ifs with h
        · exact (bits l).1 (h1 l h) k
        · exact congrFun (h0 l (not_le.1 h)).2 k
      · have : i.1 < rnd := not_le.1 (fun h => hi ((hmemR i).2 h))
        exact congrFun (h0 i.1 this).1 i.2
  simp only [cond, hLR, Complex.ofReal_inv, Complex.ofReal_pow, inv_pow]

end TightPQRepetition.Main.Dev.T51Q
end

section
set_option autoImplicit false

/-! Algorithm 1: swaps, the rotation circuits and the circuit of one round of one attempt. -/

namespace TightPQRepetition.Main.Dev.T51Q

open QAlgorithms Matrix TightPQRepetition.Main TightPQRepetition.Main.Dev.Circ
  TightPQRepetition.Main.Dev.Rev TightPQRepetition.Main.Dev.Prob
open TightPQRepetition.Main.Dev.L54 (cinv unitary_cinv length_cinv test)
open scoped ComplexConjugate Classical

variable {x : RedCtx} {S nrv : ℕ} (N : Nets x S nrv)

/-! ### Swapping logical wires with a fresh bank -/

noncomputable def swapped {P : Type} [Fintype P] (el : P → LI x) (y : P → Bool)
    (ψ : x.Tp → ℂ) : x.Tp → ℂ :=
  fun t => if (∀ p, lbit t (el p) = false) then ψ ((lEq x).symm (Function.extend el y (lbit t)))
    else 0

noncomputable def setP {P : Type} (a : AI x S nrv → Bool) (ea : P → AI x S nrv) (y : P → Bool) :
    AI x S nrv → Bool := Function.extend ea y a

lemma lbit_symm (f : LI x → Bool) : lbit ((lEq x).symm f) = f := (lEq x).apply_symm_apply f

include N in
lemma swap_circ {P : Type} [Fintype P] (hP : Fintype.card P ≤ Fintype.card (RI x ⊕ EI x))
    (el : P → LI x) (hel : Function.Injective el) (ea : P → AI x S nrv)
    (hea : Function.Injective ea) (hS : ∀ p k, ea p ≠ aS k) :
    ∃ c : QCircuit (n1 x S nrv), c.length ≤ 3 * (19 * N.t) ∧
      ∀ (a : AI x S nrv → Bool), ScrClean a → (∀ p, a (ea p) = false) → ∀ ψ,
        Circuit.unitary c *ᵥ V1 a ψ = ∑ y : P → Bool, V1 (setP a ea y) (swapped el y ψ) := by
  set M := Fintype.card P with hM
  set e : Fin M ≃ P := (Fintype.equivFin P).symm with he
  have hMt : M ≤ N.t := hP.trans N.hbank
  let sl : Fin M → Idx x S nrv := fun i => .inl (el (e i))
  let sa : Fin M → Idx x S nrv := fun i => .inr (ea (e i))
  have hsl : Function.Injective sl := fun p q h => e.injective (hel (by simpa [sl] using h))
  have hsa : Function.Injective sa := fun p q h => e.injective (hea (by simpa [sa] using h))
  have hid : Net (fun z => List.ofFn fun i : Fin M => z i) N.t := (net_inputs M).mono hMt
  have val : ∀ (v : Fin M → Bool) (j : Fin M),
      (List.ofFn fun i : Fin M => inp (List.ofFn v) i).getD j.val false = v j := by
    intro v j
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
    unfold inp
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  obtain ⟨c1, hc1, h1⟩ := xg' (x := x) (S := S) (nrv := nrv) _ hid N.ht sl hsl sa hsa
    (fun i j => by simp [sl, sa]) (fun i k => by simp [sl])
    (fun j k => by simpa [sa] using hS (e j) k)
  obtain ⟨c2, hc2, h2⟩ := xg' (x := x) (S := S) (nrv := nrv) _ hid N.ht sa hsa sl hsl
    (fun i j => by simp [sl, sa]) (fun i k => by simpa [sa] using hS (e i) k)
    (fun j k => by simp [sl])
  refine ⟨c1 ++ c2 ++ c1, by simp only [List.length_append]; omega, fun a ha hz ψ => ?_⟩
  -- the three maps
  let y : x.Tp → P → Bool := fun t p => lbit t (el p)
  let t' : x.Tp → x.Tp := fun t => (lEq x).symm (Function.extend el (fun _ => false) (lbit t))
  have lb' : ∀ t, lbit (t' t) = Function.extend el (fun _ => false) (lbit t) := fun t =>
    lbit_symm _
  have lb'1 : ∀ t p, lbit (t' t) (el p) = false := fun t p => by
    rw [lb', hel.extend_apply]
  have lb'2 : ∀ t i, (∀ p, el p ≠ i) → lbit (t' t) i = lbit t i := fun t i h => by
    rw [lb', Function.extend_apply' _ _ _ (fun ⟨p, hp⟩ => h p hp)]
  let a' : x.Tp → AI x S nrv → Bool := fun t => setP a ea (y t)
  have a'1 : ∀ t p, a' t (ea p) = lbit t (el p) := fun t p => hea.extend_apply _ _ p
  have a'2 : ∀ t i, (∀ p, ea p ≠ i) → a' t i = a i := fun t i h =>
    Function.extend_apply' _ _ _ (fun ⟨p, hp⟩ => h p hp)
  have scr' : ∀ t, ScrClean (a' t) := fun t k => by
    rw [a'2 t _ (fun p => hS p k)]
    exact ha k
  have m1 : ∀ t, Maps c1 (bas (t, a)) (bas (t, a' t)) := by
    intro t
    refine h1 t t a (a' t) ha (eq_xorAt hsa _ _ _ (fun j => ?_) (fun i hi => ?_))
    · rw [val]
      show a' t (ea (e j)) = xor (a (ea (e j))) (lbit t (el (e j)))
      rw [a'1, hz, Bool.false_xor]
    · rcases i with i | i
      · rfl
      · refine a'2 t i (fun p hp => hi (e.symm p) ?_)
        simp only [sa, Equiv.apply_symm_apply, hp]
  have m2 : ∀ t, Maps c2 (bas (t, a' t)) (bas (t' t, a' t)) := by
    intro t
    refine h2 t (t' t) (a' t) (a' t) (scr' t) (eq_xorAt hsl _ _ _ (fun j => ?_) (fun i hi => ?_))
    · rw [val]
      show lbit (t' t) (el (e j)) = xor (lbit t (el (e j))) (a' t (ea (e j)))
      rw [lb'1, a'1, Bool.xor_self]
    · rcases i with i | i
      · refine lb'2 t i (fun p hp => hi (e.symm p) ?_)
        simp only [sl, Equiv.apply_symm_apply, hp]
      · rfl
  have m3 : ∀ t, Maps c1 (bas (t' t, a' t)) (bas (t' t, a' t)) := by
    intro t
    refine h1 (t' t) (t' t) (a' t) (a' t) (scr' t) (eq_xorAt hsa _ _ _ (fun j => ?_)
      (fun i _ => ?_))
    · rw [val]
      show a' t (ea (e j)) = xor (a' t (ea (e j))) (lbit (t' t) (el (e j)))
      rw [lb'1, Bool.xor_false]
    · rfl
  rw [map_V1 (c1 ++ c2 ++ c1) a ψ (fun t => (t' t, a' t))
    (fun t => ((m1 t).append (m2 t)).append (m3 t))]
  simp only [V1_sum]
  have rhs : ∀ w : P → Bool, ∑ s : x.Tp, swapped el w ψ s • Pi.single (bas (s, setP a ea w)) (1 : ℂ)
      = ∑ s : x.Tp, if (∀ p, lbit s (el p) = false) then
          ψ ((lEq x).symm (Function.extend el w (lbit s)))
            • Pi.single (bas (s, setP a ea w)) (1 : ℂ) else 0 := by
    intro w
    refine Finset.sum_congr rfl fun s _ => ?_
    unfold swapped
    split_ifs <;> simp
  simp only [rhs]
  rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
  refine Finset.sum_bij (fun t _ => (y t, t' t)) (fun t _ => ?_) (fun t _ s _ h => ?_)
    (fun p hp => ?_) (fun t _ => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact lb'1 t
  · simp only [Prod.mk.injEq] at h
    apply (lEq x).injective
    funext i
    show lbit t i = lbit s i
    by_cases hi : ∃ p, el p = i
    · obtain ⟨p, rfl⟩ := hi
      exact congrFun h.1 p
    · push Not at hi
      rw [← lb'2 t i hi, ← lb'2 s i hi, h.2]
  · obtain ⟨w, s⟩ := p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    refine ⟨(lEq x).symm (Function.extend el w (lbit s)), Finset.mem_univ _, ?_⟩
    refine Prod.ext (funext fun p => ?_) ((lEq x).injective (funext fun i => ?_))
    · show lbit ((lEq x).symm (Function.extend el w (lbit s))) (el p) = w p
      rw [lbit_symm, hel.extend_apply]
    · show lbit (t' ((lEq x).symm (Function.extend el w (lbit s)))) i = lbit s i
      by_cases hi : ∃ p, el p = i
      · obtain ⟨p, rfl⟩ := hi
        rw [lb'1, hp]
      · push Not at hi
        rw [lb'2 _ i hi, lbit_symm, Function.extend_apply' _ _ _ (fun ⟨p, hp⟩ => hi p hp)]
  · have e1 : (lEq x).symm (Function.extend el (y t) (lbit (t' t))) = t := by
      apply (lEq x).injective
      rw [Equiv.apply_symm_apply]
      funext i
      show _ = lbit t i
      by_cases hi : ∃ p, el p = i
      · obtain ⟨p, rfl⟩ := hi
        rw [hel.extend_apply]
      · push Not at hi
        rw [Function.extend_apply' _ _ _ (fun ⟨p, hp⟩ => hi p hp), lb'2 t i hi]
    exact congrArg (fun s => ψ s • (Pi.single (bas (t' t, a' t)) (1 : ℂ) :
      Qubits (n1 x S nrv) → ℂ)) e1.symm

/-! The two swaps used. -/

def elRE : RI x ⊕ EI x → LI x := Sum.elim lR lE

lemma elRE_inj : Function.Injective (elRE (x := x)) := by
  rintro (a | a) (b | b) h <;> simp_all [elRE]

def reB (x : RedCtx) : x.RE ≃ (RI x ⊕ EI x → Bool) :=
  (Equiv.prodCongr (Equiv.piCurry fun (_ : Fin x.m) (_ : Fin (x.rLen _)) => Bool).symm
    (Equiv.piCurry fun (_ : Fin x.m) (_ : Fin (x.eLen _)) => Bool).symm).trans
      (Equiv.sumArrowEquivProdArrow _ _ _).symm

/-- Discarding `R E` into the bank `y`. -/
noncomputable def sw1 (y : x.RE) (ψ : x.Tp → ℂ) : x.Tp → ℂ :=
  fun t => if t.1.2 = reZ x then ψ ((t.1.1, y), t.2) else 0

lemma swapped_RE (y : x.RE) (ψ : x.Tp → ℂ) : swapped elRE (reB x y) ψ = sw1 y ψ := by
  funext t
  unfold swapped sw1
  have c : (∀ p, lbit t (elRE p) = false) ↔ t.1.2 = reZ x := by
    constructor
    · intro h
      refine Prod.ext (funext fun l => funext fun k => ?_) (funext fun l => funext fun k => ?_)
      · exact h (.inl ⟨l, k⟩)
      · exact h (.inr ⟨l, k⟩)
    · rintro h (⟨l, k⟩ | ⟨l, k⟩)
      · show t.1.2.1 l k = false
        rw [h]; rfl
      · show t.1.2.2 l k = false
        rw [h]; rfl
  simp only [c]
  split_ifs with h
  swap
  · rfl
  congr 1
  apply (lEq x).injective
  rw [Equiv.apply_symm_apply]
  funext i
  show _ = lbit ((t.1.1, y), t.2) i
  by_cases hi : ∃ p, elRE p = i
  · obtain ⟨p, rfl⟩ := hi
    rw [elRE_inj.extend_apply]
    rcases p with ⟨l, k⟩ | ⟨l, k⟩ <;> rfl
  · rw [Function.extend_apply' _ _ _ hi]
    rcases i with k | i | i | u
    · rfl
    · exact absurd ⟨.inl i, rfl⟩ hi
    · exact absurd ⟨.inr i, rfl⟩ hi
    · rfl

/-- The positions of `R_l E_l`. -/
abbrev PL (x : RedCtx) (l : Fin x.m) := Fin (x.rLen l) ⊕ Fin (x.eLen l)

def incP (l : Fin x.m) : PL x l → RI x ⊕ EI x :=
  Sum.map (fun k => ⟨l, k⟩) (fun k => ⟨l, k⟩)

lemma incP_inj (l : Fin x.m) : Function.Injective (incP (x := x) l) := by
  refine Function.Injective.sumMap (fun a b h => ?_) (fun a b h => ?_)
  · exact eq_of_heq (Sigma.mk.inj h).2
  · exact eq_of_heq (Sigma.mk.inj h).2

lemma card_PL (l : Fin x.m) : Fintype.card (PL x l) ≤ Fintype.card (RI x ⊕ EI x) :=
  Fintype.card_le_of_injective _ (incP_inj l)

def abB (l : Fin x.m) : (Qubits (x.rLen l) × Qubits (x.eLen l)) ≃ (PL x l → Bool) :=
  (Equiv.sumArrowEquivProdArrow _ _ _).symm

/-- Moving `R_l E_l` to the bank: the registers are measured there. -/
noncomputable def sw2 (l : Fin x.m) (a : Qubits (x.rLen l)) (b : Qubits (x.eLen l))
    (ψ : x.Tp → ℂ) : x.Tp → ℂ :=
  fun t => if t.1.2.1 l = (fun _ => false) ∧ t.1.2.2 l = (fun _ => false) then
    ψ ((t.1.1, (Function.update t.1.2.1 l a, Function.update t.1.2.2 l b)), t.2) else 0

lemma swapped_l (l : Fin x.m) (a : Qubits (x.rLen l)) (b : Qubits (x.eLen l)) (ψ : x.Tp → ℂ) :
    swapped (elRE ∘ incP l) (abB l (a, b)) ψ = sw2 l a b ψ := by
  funext t
  unfold swapped sw2
  have c : (∀ p, lbit t ((elRE ∘ incP l) p) = false)
      ↔ t.1.2.1 l = (fun _ => false) ∧ t.1.2.2 l = (fun _ => false) := by
    constructor
    · intro h
      exact ⟨funext fun k => h (.inl k), funext fun k => h (.inr k)⟩
    · rintro h (k | k)
      · exact congrFun h.1 k
      · exact congrFun h.2 k
  simp only [c]
  split_ifs with h
  swap
  · rfl
  congr 1
  apply (lEq x).injective
  rw [Equiv.apply_symm_apply]
  funext i
  show _ = lbit ((t.1.1, (Function.update t.1.2.1 l a, Function.update t.1.2.2 l b)), t.2) i
  have inj : Function.Injective (elRE (x := x) ∘ incP l) := elRE_inj.comp (incP_inj l)
  by_cases hi : ∃ p, (elRE ∘ incP l) p = i
  · obtain ⟨p, rfl⟩ := hi
    rw [inj.extend_apply]
    rcases p with k | k
    · show a k = Function.update t.1.2.1 l a l k
      rw [Function.update_self]
    · show b k = Function.update t.1.2.2 l b l k
      rw [Function.update_self]
  · rw [Function.extend_apply' _ _ _ hi]
    rcases i with k | ⟨l', k⟩ | ⟨l', k⟩ | u
    · rfl
    · have hl : l' ≠ l := by
        intro e
        subst e
        exact hi ⟨.inl k, rfl⟩
      show t.1.2.1 l' k = Function.update t.1.2.1 l a l' k
      rw [Function.update_of_ne hl]
    · have hl : l' ≠ l := by
        intro e
        subst e
        exact hi ⟨.inr k, rfl⟩
      show t.1.2.2 l' k = Function.update t.1.2.2 l b l' k
      rw [Function.update_of_ne hl]
    · rfl

/-! ### The zero test -/

include N in
lemma zero_circ :
    (∀ (l : Fin x.m) (k : Fin 3), ∃ c : QCircuit (n1 x S nrv),
      c.length ≤ 18 * (4 * Fintype.card (RI x ⊕ EI x) + 3) + 1 ∧
      ∀ a, ScrClean a → FlagT c (aF l k) a (fun s => decide (s.2 = reZ x))) ∧
    ∃ c : QCircuit (n1 x S nrv), c.length ≤ 18 * (4 * Fintype.card (RI x ⊕ EI x) + 3) + 1 ∧
      ∀ a, ScrClean a → OT c a (fun s => decide (s.2 = reZ x)) := by
  set M := Fintype.card (RI x ⊕ EI x) with hM
  set e : Fin M ≃ RI x ⊕ EI x := (Fintype.equivFin _).symm with he
  let G : (ℕ → Bool) → List Bool := fun z => [!((List.range M).any fun i => z i)]
  have hG : Net G (4 * M + 3) := by
    have := Net.not (Net.any (List.range M) (fun i z => z i) 1 (fun i _ => Net.input i))
    refine this.mono ?_
    rw [List.length_range]
    omega
  have key := test_circ (x := x) (S := S) (nrv := nrv) G hG (N.hze M le_rfl)
    (fun i => elRE (e i)) 0 Fin.elim0 (fun a => Fin.elim0 a)
    (fun a b h => e.injective (elRE_inj h)) (fun i h => by
      generalize e i = p at h
      rcases p with p | p <;> simp [elRE, lO, lR, lE] at h)
  have val : ∀ (a : AI x S nrv → Bool) (s : x.Tp),
      (G (inp (List.ofFn (Fin.append (fun i => lbit s (elRE (e i)))
        (fun i : Fin 0 => a (aV (Fin.elim0 i))))))).getD 0 false = decide (s.1.2 = reZ x) := by
    intro a s
    have e1 : (List.ofFn (Fin.append (fun i => lbit s (elRE (e i)))
        (fun i : Fin 0 => a (aV (Fin.elim0 i))))) = List.ofFn fun i => lbit s (elRE (e i)) := by
      rw [List.ofFn_fin_append]
      simp
    rw [e1]
    show (!((List.range M).any fun i => inp (List.ofFn fun i => lbit s (elRE (e i))) i)) = _
    rw [Bool.eq_iff_iff]
    simp only [Bool.not_eq_true', decide_eq_true_eq, List.any_eq_false, List.mem_range,
      Bool.not_eq_true]
    have hv : ∀ i (hi : i < M), inp (List.ofFn fun i => lbit s (elRE (e i))) i
        = lbit s (elRE (e ⟨i, hi⟩)) := by
      intro i hi
      unfold inp
      rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_ofFn]
    constructor
    · intro h
      have h' : ∀ p, lbit s (elRE p) = false := by
        intro p
        have := h (e.symm p).val (e.symm p).2
        rw [hv _ (e.symm p).2] at this
        simpa using this
      refine Prod.ext (funext fun l => funext fun k => ?_) (funext fun l => funext fun k => ?_)
      · exact h' (.inl ⟨l, k⟩)
      · exact h' (.inr ⟨l, k⟩)
    · intro h i hi
      rw [hv i hi]
      generalize e ⟨i, hi⟩ = p
      rcases p with ⟨l, k⟩ | ⟨l, k⟩
      · show s.1.2.1 l k = false
        rw [h]; rfl
      · show s.1.2.2 l k = false
        rw [h]; rfl
  constructor
  · intro l k
    obtain ⟨c, hc, h⟩ := key.1 l k
    exact ⟨c, hc, fun a ha => h a ha _ (val a)⟩
  · obtain ⟨c, hc, h⟩ := key.2
    exact ⟨c, hc, fun a ha => h a ha _ (val a)⟩

include N in
lemma acc_circ :
    (∀ (l : Fin x.m) (k : Fin 3), ∃ c : QCircuit (n1 x S nrv), c.length ≤ 18 * N.t + 1 ∧
      ∀ a, ScrClean a → FlagT c (aF l k) a (fun s => test x (rvA N a) s.1)) ∧
    ∃ c : QCircuit (n1 x S nrv), c.length ≤ 18 * N.t + 1 ∧
      ∀ a, ScrClean a → OT c a (fun s => test x (rvA N a) s.1) := by
  have key := test_circ (x := x) (S := S) (nrv := nrv) N.Ga N.neta N.ht
    (fun i => lW i) nrv id Function.injective_id
    (fun a b h => Sum.inl.inj h) (fun i h => by simp [lW, lO] at h)
  have val : ∀ (a : AI x S nrv → Bool) (s : x.Tp),
      (N.Ga (inp (List.ofFn (Fin.append (fun i => lbit s (lW i))
        (fun i : Fin nrv => a (aV (id i))))))).getD 0 false = test x (rvA N a) s.1.1 := by
    intro a s
    rw [List.ofFn_fin_append]
    exact N.vala s.1.1 _
  constructor
  · intro l k
    obtain ⟨c, hc, h⟩ := key.1 l k
    exact ⟨c, hc, fun a ha => h a ha _ (val a)⟩
  · obtain ⟨c, hc, h⟩ := key.2
    exact ⟨c, hc, fun a ha => h a ha _ (val a)⟩

/-! ### Rotation circuits -/

noncomputable def instrC (cA cB : QCircuit (n1 x S nrv)) : RotationInstr → QCircuit (n1 x S nrv)
  | .callA => cA
  | .callB => cB
  | .gate g => if h : g ∈ Matrix.unitaryGroup (Fin 2) ℂ then oGate x S nrv g h else []

noncomputable def progC (cA cB : QCircuit (n1 x S nrv)) (p : RotationProgram) :
    QCircuit (n1 x S nrv) := p.flatMap (instrC cA cB)

lemma length_progC (cA cB : QCircuit (n1 x S nrv)) (p : RotationProgram) (M : ℕ)
    (hA : cA.length ≤ M) (hB : cB.length ≤ M) : (progC cA cB p).length ≤ p.length * (M + 1) := by
  unfold progC
  rw [List.length_flatMap]
  have := List.sum_le_card_nsmul (p.map fun i => (instrC cA cB i).length) (M + 1) (fun n hn => by
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 hn
    cases i with
    | callA => exact hA.trans (Nat.le_succ _)
    | callB => exact hB.trans (Nat.le_succ _)
    | gate g =>
      simp only [instrC]
      split_ifs
      · exact Nat.le_add_left _ _
      · exact Nat.zero_le _)
  simpa using this

lemma flatten_gate (g : Matrix (Fin 2) (Fin 2) ℂ) :
    L56.flatten (g.map (algebraMap ℂ (Matrix x.Sp x.Sp ℂ))) = oMat g := by
  ext ⟨s, o⟩ ⟨s', o'⟩
  simp only [L56.flatten, oMat, Matrix.of_apply, Matrix.map_apply, Matrix.algebraMap_matrix_apply,
    Algebra.algebraMap_self, RingHom.id_apply]

lemma prog_Rz (a : AI x S nrv → Bool) (cA cB : QCircuit (n1 x S nrv))
    (PA PB : Matrix x.Sp x.Sp ℂ) (hA : Rz a cA (L56.flatten (cNot PA)))
    (hB : Rz a cB (L56.flatten (cNot PB))) (p : RotationProgram)
    (hp : ∀ g, RotationInstr.gate g ∈ p → g ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    Rz a (progC cA cB p) (L56.flatten (programOp PA PB p)) := by
  induction p with
  | nil =>
    have : programOp PA PB ([] : RotationProgram) = 1 := by simp [programOp]
    rw [this]
    intro ψ
    rw [show progC cA cB ([] : RotationProgram) = [] from rfl, unitary_nil, Matrix.one_mulVec]
    congr 1
    have e1 : ∀ (inst : DecidableEq x.Sp) (v : x.Tp → ℂ),
        L56.flatten (S := x.Sp) 1 *ᵥ v = v := by
      intro _ v
      rw [L56.flatten_one, Matrix.one_mulVec]
    symm
    convert e1 inferInstance ψ
  | cons i p ih =>
    have hi : Rz a (instrC cA cB i) (L56.flatten (instrOp PA PB i)) := by
      cases i with
      | callA => exact hA
      | callB => exact hB
      | gate g =>
        have hg := hp g (by simp)
        simp only [instrC, dif_pos hg]
        have e : L56.flatten (instrOp PA PB (.gate g)) = oMat g := flatten_gate g
        rw [e]
        exact oGate_Rz g hg a
    have := hi.append (ih fun g hg => hp g (by simp [hg]))
    rw [← L56.flatten_mul] at this
    have e : programOp PA PB (i :: p) = programOp PA PB p * instrOp PA PB i := by simp [programOp]
    rw [e]
    exact this

/-! ### Reflections about the encryption state -/

lemma projRE_eq (M : Matrix x.RE x.RE ℂ) (φ : EuclideanSpace ℂ x.RE)
    (h : ∀ re, (M *ᵥ delta0 x) re = φ re) :
    projOf ((wOf M)ᴴ) (fun s => decide (s.2 = reZ x)) = x.projRE φ := by
  have hc : ∀ re, M re (reZ x) = φ re := by
    intro re
    rw [← h]
    unfold Matrix.mulVec dotProduct delta0
    simp
  unfold projOf
  rw [Matrix.conjTranspose_conjTranspose]
  ext ⟨w, re⟩ ⟨w', re'⟩
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, RedCtx.projRE, Matrix.of_apply]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single w]
  · rw [Finset.sum_eq_single (reZ x)]
    · simp only [wOf, Matrix.of_apply, decide_true, if_true, mul_one, hc]
      by_cases hw : w = w'
      · subst hw
        simp [hc]
      · simp [hw, Ne.symm hw]
    · intro re'' _ hre
      simp [hre]
    · simp
  · intro v _ hv
    simp [wOf, Ne.symm hv]
  · simp

end TightPQRepetition.Main.Dev.T51Q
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

lemma PS.single {b : ∀ i, (D i).α → Bool} (h : PBl D z b) : PS D z (fun i a => [b i a]) := by
  refine PS.mk (PB.const z 1) (fun _ _ => le_rfl) ?_ ?_
  · exact PBl.congr (PBl.const (D := fun j : I × ℕ => D j.1) (fun j => decide (j.2 < 1)))
      fun _ _ => rfl
  · refine PBl.congr (PBl.and (PBl.const (D := fun j : I × ℕ => D j.1) (fun j => decide (j.2 = 0)))
      h.pos) fun j a => ?_
    rcases j with ⟨i, _ | p⟩ <;> simp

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

lemma PS.mark {b : ∀ i, (D i).α → Bool} (h : PBl D z b) :
    PS D z (fun i a => if b i a then [true] else []) :=
  PS.ite h (PS.single (PBl.const (fun _ => true))) PS.nil

/-- A count in unary. -/
lemma flatMap_mark (l : List ℕ) (p : ℕ → Bool) :
    l.flatMap (fun j => if p j then [true] else []) = List.replicate (l.countP p) true := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, ih, List.countP_cons]
    cases p a
    · simp
    · simp [List.replicate_succ]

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

include hV in
lemma verdict_PS {lam : I → ℕ} (hlam : PB z lam) {r T : ∀ i, (D i).α → Bits}
    (τ : ∀ i, (D i).α → List (Bits × Bits)) (h1 : PS D z r) (h2 : PS D z T)
    (hT : ∀ i a, T i a = pack (flattenPairs (τ i a))) :
    PBl D z (fun i a => V.verdict (lam i) (r i a) (τ i a)) := by
  obtain ⟨_, _, _, _, _, ⟨s, hs, hg⟩⟩ := hV
  have hin := PS.append (PS.packOne h1) h2
  have h := PS.callPoly hin (fun i x => [V.verdict (lam i) ((unpack x).headD [])
    (pairUp (unpack x).tail)]) hs hlam (fun i m => hg (lam i) m)
  refine (PS.bit h (fun _ => 0)).congr fun i a => ?_
  have pu : ∀ l : List (Bits × Bits), pairUp (flattenPairs l) = l := by
    intro l
    induction l with
    | nil => rfl
    | cons p l ih =>
      show pairUp (p.1 :: p.2 :: flattenPairs l) = p :: l
      rw [pairUp, ih]
  rw [hT, unpack_packOne_append, unpack_pack]
  simp [pu]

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

/-! The preprocessor `T` of Lemma 3.7 and its circuits. -/

namespace TightPQRepetition.Main.Dev.L37

open TightPQRepetition.Main TightPQRepetition.Main.Dev.Circ MIPRE.SAT TightPQRepetition.Main.PreImpl

section Params

variable (E : EncScheme) (V : Verifier)

/-! ## State invariants -/

end Params

/-! ## Circuits -/

section Circuits

variable (E : EncScheme) (V : Verifier) (hE : E.IsEfficient) (hV : V.IsEfficient)
variable {I : Type} {D : I → Dom} {z : I → ℕ}

lemma pb_idx {T : I → ℕ} (hT : PB z T) :
    PB (fun x : Σ i, Fin (T i) => z x.1) (fun x => x.2.val) := by
  obtain ⟨c, d, k⟩ := hT
  exact ⟨c, d, fun x => le_trans (le_of_lt x.2.2) (k x.1)⟩

lemma pb_sg {T g : I → ℕ} (hg : PB z g) :
    PB (fun x : Σ i, Fin (T i) => z x.1) (fun x => g x.1) :=
  PB.comp hg (fun x : Σ i, Fin (T i) => x.1)

lemma PS.sg {T : I → ℕ} {f : ∀ i, (D i).α → Bits} (h : PS D z f) :
    PS (fun x : Σ i, Fin (T i) => D x.1) (fun x => z x.1) (fun x => f x.1) :=
  PS.reindex h (fun x : Σ i, Fin (T i) => x.1)

/-- Counting in unary over a range. -/
lemma count_PS (hn : PB z (fun i => (D i).n)) {T : I → ℕ} (hT : PB z T)
    (p : ∀ i, ℕ → (D i).α → Bool)
    (hp : PBl (fun x : Σ i, Fin (T i) => D x.1) (fun x => z x.1) (fun x a => p x.1 x.2.val a)) :
    PS D z (fun i a => List.replicate ((List.range (T i)).countP (fun j => p i j a)) true) := by
  have := PS.concat hn hT (f := fun i l a => if p i l a then [true] else []) (PS.mark hp)
  exact this.congr fun i a => (flatMap_mark _ _).symm

include hV in
lemma pb_vc {lam : I → ℕ} (hlam : PB z lam) : PB z (fun i => V.coins (lam i)) :=
  pb_of_le_poly (g := lam) hV.2.1 hlam (fun _ => ⟨_, le_rfl, le_rfl⟩)

include hV in
lemma pb_rounds {lam : I → ℕ} (hlam : PB z lam) : PB z (fun i => V.rounds (lam i)) :=
  pb_of_le_poly (g := lam) hV.1 hlam (fun _ => ⟨_, le_rfl, le_rfl⟩)

include hE hV in
lemma accJ_PS (hn : PB z (fun i => (D i).n)) (ix : I → PreIndex)
    (hlam : PB z (fun i => (ix i).lam)) {j : I → ℕ} (hj : PB z j)
    {r A : ∀ i, (D i).α → Bits} (hr : PS D z r) (hA : PS D z A) :
    PBl D z (fun i a => accJ E V (ix i) (j i) (r i a) (A i a)) := by
  set lam : I → ℕ := fun i => (ix i).lam with hl
  set m : I → ℕ := fun i => V.rounds (lam i) with hm'
  have hm : PB z m := pb_rounds V hV hlam
  let rj : ∀ i, (D i).α → Bits := fun i a => coordCoins (wI E V (ix i)) (j i) (r i a)
  have hrj : PS D z rj :=
    PS.take (PS.drop hr (fun i => j i * wI E V (ix i))) (fun i => wI E V (ix i))
  let ans : ∀ i, (D i).α → List Bits := fun i a =>
    (List.range (m i)).map fun l => coordMsg (j i) ((unpack (A i a)).getD l [])
  have hans : PS D z (fun i a => pack (ans i a)) := by
    have hl' := pb_idx (z := z) hm
    have h1 := PS.item (D := fun x : Σ i, Fin (m i) => D x.1) (z := fun x => z x.1)
      (pb_sg hn) (f := fun x => A x.1) (PS.sg (T := m) hA) hl'
    have h2 := PS.item (D := fun x : Σ i, Fin (m i) => D x.1) (z := fun x => z x.1)
      (pb_sg hn) h1 (k := fun x => j x.1) (pb_sg hj)
    have := PS.concat hn hm (f := fun i l a => TightPQRepetition.Main.packOne
      ((unpack ((unpack (A i a)).getD l [])).getD (j i) [])) (PS.packOne h2)
    refine this.congr fun i a => ?_
    simp only [ans]
    rw [pack_map_range]
    rfl
  let plain : ∀ i, (D i).α → List Bits := fun i a =>
    plainAnswers E V (lam i) (rj i a) (ans i a)
  have hplain : PS D z (fun i a => pack (plain i a)) :=
    plain_PS E V hE hn hlam ans hrj hans (fun _ _ => unpack_pack _)
  have hplen : ∀ i a, (plain i a).length = m i := by
    intro i a; simp [plain, ans, plainAnswers]
  let rq : ∀ i, (D i).α → Bits := fun i a => hatQueryCoins V (lam i) (rj i a)
  have hrq : PS D z rq := PS.take hrj (fun i => V.coins (lam i))
  -- the transcript
  let τ : ∀ i, (D i).α → List (Bits × Bits) := fun i a =>
    (List.range (m i)).map fun l =>
      (V.query (lam i) (rq i a) l ((plain i a).take l), (plain i a).getD l [])
  have hτ : PS D z (fun i a => pack (flattenPairs (τ i a))) := by
    have hl' := pb_idx (z := z) hm
    have hn' : PB (fun x : Σ i, Fin (m i) => z x.1) (fun x => (D x.1).n) := pb_sg hn
    have hpi := PS.item (D := fun x : Σ i, Fin (m i) => D x.1) (z := fun x => z x.1) hn'
      (f := fun x a => pack (plain x.1 a)) (PS.sg (T := m) hplain) hl'
    have htake : PS (fun x : Σ i, Fin (m i) => D x.1) (fun x => z x.1)
        (fun x a => pack ((plain x.1 a).take x.2.val)) := by
      have hn'' : PB (fun y : Σ x : (Σ i, Fin (m i)), Fin x.2.val => z y.1.1)
          (fun y => (D y.1.1).n) := pb_sg (T := fun x : Σ i, Fin (m i) => x.2.val) hn'
      have h3 := PS.item (D := fun y : Σ x : (Σ i, Fin (m i)), Fin x.2.val => D y.1.1)
        (z := fun y => z y.1.1) hn'' (f := fun y a => pack (plain y.1.1 a))
        (PS.sg (T := fun x : Σ i, Fin (m i) => x.2.val)
          (PS.sg (T := m) hplain)) (pb_idx (z := fun x : Σ i, Fin (m i) => z x.1) hl')
      have := PS.concat (D := fun x : Σ i, Fin (m i) => D x.1) (z := fun x => z x.1) hn'
        (T := fun x => x.2.val) hl' (f := fun x l a => TightPQRepetition.Main.packOne
          ((unpack (pack (plain x.1 a))).getD l [])) (PS.packOne h3)
      refine this.congr fun x a => ?_
      have hle : x.2.val ≤ (plain x.1 a).length := by rw [hplen]; exact le_of_lt x.2.2
      simp only [unpack_pack]
      have e : (plain x.1 a).take x.2.val =
          (List.range x.2.val).map (fun l => (plain x.1 a).getD l []) := by
        refine List.ext_getElem (by simp; omega) fun l h1 h2 => ?_
        have : l < (plain x.1 a).length := by simp at h1; omega
        simp [this]
      rw [e, pack_map_range]
    have hq := query_PS (D := fun x : Σ i, Fin (m i) => D x.1) (z := fun x => z x.1) V hV
      (lam := fun x => lam x.1) (j := fun x => x.2.val) (pb_sg hlam) hl'
      (r := fun x => rq x.1) (fun x a => (plain x.1 a).take x.2.val) (PS.sg (T := m) hrq) htake
      (fun _ _ => rfl)
    have := PS.concat hn hm (f := fun i l a =>
      TightPQRepetition.Main.packOne (V.query (lam i) (rq i a) l ((plain i a).take l)) ++
        TightPQRepetition.Main.packOne ((unpack (pack (plain i a))).getD l []))
      (PS.append (PS.packOne hq) (PS.packOne hpi))
    refine this.congr fun i a => ?_
    have hu : ∀ l : List Bits, unpack (l.flatMap TightPQRepetition.Main.packOne) = l := unpack_pack
    simp only [τ, flattenPairs, pack, List.flatMap_assoc, List.flatMap_map,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, hu]
  have hv := verdict_PS V hV hlam τ hrq hτ (fun _ _ => rfl)
  refine hv.congr fun i a => ?_
  unfold accJ
  have e1 : (tauOf V (ix i).lam (j i) (A i a)).map Prod.snd = ans i a := by
    simp [tauOf, ans, lam, m, Function.comp]
  have e2 : (tauOf V (ix i).lam (j i) (A i a)).length = m i := by simp [tauOf, m, lam]
  simp only [hatV, e1, e2]
  rfl

include hV in
lemma pb_chain (hE : E.IsEfficient) {lam : I → ℕ} (hlam : PB z lam) :
    PB z (fun i => chainCoins E V (lam i)) := by
  obtain ⟨C, hC, hCm, hCb⟩ := chain_bound (E := E) (V := V) hE hV
  exact pb_of_le_poly (g := lam) hC hlam (fun _ => ⟨_, le_rfl, hCb _⟩)

end Circuits

end TightPQRepetition.Main.Dev.L37
end

section
set_option autoImplicit false

/-! Polynomial-size netlists for the classical functions of Algorithm 1: the joint query, the
acceptance test of the other coordinates, and the sampler of the first coordinate. -/

namespace TightPQRepetition.Main.Dev.L54

open QAlgorithms TightPQRepetition.Main TightPQRepetition.Main.Dev.Circ
  TightPQRepetition.Main.Dev.L37 TightPQRepetition.Main.PreImpl

/-! ### Polynomial bounds -/

lemma PB.polyBound_of {g : ℕ → ℕ} (h : PB (fun n => n) g) : PolyBound g := by
  obtain ⟨c, d, k⟩ := h
  refine polyBound_of_le_aux (polyBound_mul (polyBound_const c)
    (polyBound_pow (polyBound_add polyBound_id (polyBound_const 1)) d)) k
where
  polyBound_of_le_aux {p q : ℕ → ℕ} (hq : PolyBound q) (h : ∀ n, p n ≤ q n) : PolyBound p := by
    obtain ⟨P, hP⟩ := hq
    exact ⟨P, fun n => (h n).trans (hP n)⟩

/-- A uniform bound for a family indexed over the security parameter. -/
lemma PB.uniform {I : Type} {z g : I → ℕ} (h : PB z g) :
    ∃ T : ℕ → ℕ, PolyBound T ∧ ∀ i, g i ≤ T (z i) := by
  obtain ⟨c, d, k⟩ := h
  refine ⟨fun n => c * (n + 1) ^ d, polyBound_mul (polyBound_const c)
    (polyBound_pow (polyBound_add polyBound_id (polyBound_const 1)) d), k⟩

/-! ### The strategy -/

lemma step_sizes (S : Strategy) (a : ℕ) :
    (S.stepAt a).inW.length + (S.stepAt a).circ.length + (S.stepAt a).outW.length ≤ S.size := by
  unfold Strategy.stepAt Strategy.size
  by_cases h : a < S.steps.length
  · rw [List.getD_eq_getElem _ _ h]
    have : (S.steps[a].inW.length + S.steps[a].circ.size + S.steps[a].outW.length) ≤
        (S.steps.map fun s => s.inW.length + s.circ.size + s.outW.length).sum :=
      List.le_sum_of_mem (List.mem_map.2 ⟨_, List.getElem_mem h, rfl⟩)
    simp only [Circuit.size] at this ⊢
    omega
  · rw [List.getD_eq_default _ _ (by omega)]
    show 0 + 0 + 0 ≤ _
    omega

lemma n_le_size (S : Strategy) : S.n ≤ S.size := by unfold Strategy.size; omega

/-- The answers in `Z_a`, read from the wires of `B` given as a string. -/
def zz (S : Strategy) (w : Bits) (a : ℕ) : Bits := (S.stepAt a).outW.map fun j => w.getD j.val false

lemma zAt_eq (x : RedCtx) (w : x.Wq) (a : ℕ) : x.zAt w a = zz x.B (toBits w) a := by
  unfold RedCtx.zAt zz
  refine List.map_congr_left fun j _ => ?_
  rw [toBits, List.getD_eq_getElem (List.ofFn w) _ (by simp), List.getElem_ofFn]

section Net

variable (E : EncScheme) (V : Verifier) (hE : E.IsEfficient) (hV : V.IsEfficient)
variable (B : ℕ → Strategy)
variable {J : Type} {D : J → Dom} {z : J → ℕ}

lemma zz_PS (hn : PB z (fun j => (D j).n)) {lam a : J → ℕ}
    (hout : PB z (fun j => ((B (lam j)).stepAt (a j)).outW.length))
    {wS : ∀ j, (D j).α → Bits} (hw : PS D z wS) :
    PS D z (fun j α => zz (B (lam j)) (wS j α) (a j)) := by
  set len : J → ℕ := fun j => ((B (lam j)).stepAt (a j)).outW.length with hlen
  have h1 : PS (fun y : Σ j, Fin (len j) => D y.1) (fun y => z y.1)
      (fun y α => [(wS y.1 α).getD
        ((((B (lam y.1)).stepAt (a y.1)).outW.map Fin.val).getD y.2.val 0) false]) :=
    PS.single (PS.bit (PS.sg (T := len) hw)
      (fun y => (((B (lam y.1)).stepAt (a y.1)).outW.map Fin.val).getD y.2.val 0))
  have := PS.concat hn hout (f := fun j l α => [(wS j α).getD
    ((((B (lam j)).stepAt (a j)).outW.map Fin.val).getD l 0) false]) h1
  refine this.congr fun j α => ?_
  unfold zz
  have e : ∀ (l : List ℕ) (g : ℕ → Bool),
      (List.range l.length).flatMap (fun k => [g (l.getD k 0)]) = l.map g := by
    intro l g
    rw [← List.map_eq_flatMap]
    refine List.ext_getElem (by simp) fun k h1 h2 => ?_
    have hk : k < l.length := by simpa using h1
    simp [hk]
  have := e (((B (lam j)).stepAt (a j)).outW.map Fin.val) (fun p => (wS j α).getD p false)
  rw [List.length_map, List.map_map] at this
  exact this.symm

/-- The query of an internal verifier with coins `r`, coordinate `i + 1`, round `l`. -/
def imF (lam : ℕ) (r : Bits) (i l : ℕ) (w : Bits) : Bits :=
  (hatV E V).query lam r l ((List.range l).map fun a => coordMsg (i + 1) (zz (B lam) w a))

include hE hV in
lemma imF_PS (hn : PB z (fun j => (D j).n)) {lam i l : J → ℕ} (hlam : PB z lam) (hi : PB z i)
    (hl : PB z l) (hsize : PB z (fun j => (B (lam j)).size)) {rS wS : ∀ j, (D j).α → Bits}
    (hr : PS D z rS) (hw : PS D z wS) :
    PS D z (fun j α => imF E V B (lam j) (rS j α) (i j) (l j) (wS j α)) := by
  have hl' := pb_idx (z := z) hl
  have hn' : PB (fun y : Σ j, Fin (l j) => z y.1) (fun y => (D y.1).n) := pb_sg hn
  have hout : PB (fun y : Σ j, Fin (l j) => z y.1)
      (fun y => ((B (lam y.1)).stepAt y.2.val).outW.length) :=
    PB.le (pb_sg (T := l) hsize) fun y => by
      have := step_sizes (B (lam y.1)) y.2.val
      omega
  have hz := zz_PS B (D := fun y : Σ j, Fin (l j) => D y.1) (z := fun y => z y.1) hn'
    (lam := fun y => lam y.1) (a := fun y => y.2.val) hout (wS := fun y => wS y.1)
    (PS.sg (T := l) hw)
  have hit := PS.item (D := fun y : Σ j, Fin (l j) => D y.1) (z := fun y => z y.1) hn' hz
    (k := fun y => i y.1 + 1) (PB.add (pb_sg (T := l) hi) (PB.const _ 1))
  have hA := PS.concat hn hl (f := fun j a α => TightPQRepetition.Main.packOne
    (coordMsg (i j + 1) (zz (B (lam j)) (wS j α) a))) (PS.packOne hit)
  refine (hatQuery_PS E V hE hV hn hlam hl
    (fun j α => (List.range (l j)).map fun a => coordMsg (i j + 1) (zz (B (lam j)) (wS j α) a))
    hr hA (fun j α => ?_)).congr fun j α => rfl
  rw [← pack_map_range, unpack_pack]

end Net

/-! ### The two netlists -/

variable (E : EncScheme) (V : Verifier) (hE : E.IsEfficient) (hV : V.IsEfficient)
variable (B : ℕ → Strategy) (k' t' : ℕ → ℕ)

/-- Coins of the internal verifiers. -/
abbrev RV (lam : ℕ) := Fin (k' lam - 1) → Qubits ((hatV E V).coins lam)

/-- The joint query of round `l`. -/
def queryF (lam : ℕ) (rv : RV E V k' lam) (l : ℕ) (e w : Bits) : Bits :=
  pack (e :: List.ofFn fun i => imF E V B lam (toBits (rv i)) i l w)

/-- The number of accepting internal verifiers. -/
def countF (lam : ℕ) (rv : RV E V k' lam) (w : Bits) : ℕ :=
  (List.finRange (k' lam - 1)).countP fun i =>
    (hatV E V).verdict lam (toBits (rv i))
      ((List.range (V.rounds lam)).map fun l =>
        (imF E V B lam (toBits (rv i)) i l w, coordMsg (i.val + 1) (zz (B lam) w l)))

/-- Exactly `t' - 1` internal verifiers accept. -/
def accF (lam : ℕ) (rv : RV E V k' lam) (w : Bits) : Bool :=
  decide ((countF E V B k' lam rv w : ℤ) = (t' lam : ℤ) - 1)

/-- The length of the message of round `l`. -/
def eL (lam l : ℕ) : ℕ := (hatV E V).qLen lam l

include hE hV in
lemma query_length (lam l : ℕ) (r : Bits) (as : List Bits) :
    ((hatV E V).query lam r l as).length = eL E V lam l := by
  have henc := hE.2.2.2.2.2.1
  have hgen := hE.2.2.2.2.1
  have hvq := hV.2.2.2.1
  have hq : eL E V lam l = (pack [zeros (E.pkLen lam), zeros (E.ctLen lam (V.qLen lam l)),
      zeros (if l = 0 then 0 else E.ctLen lam (E.skLen lam))]).length := rfl
  have hk : (hatKeys E V lam r (l - 1)).2.length = E.skLen lam := (hgen _ _).2
  rw [hq]
  show (hatMessage E V lam l _ _ _).length = _
  unfold hatMessage
  simp only [pack_cons, pack_nil, List.append_nil, List.length_append, length_packOne]
  by_cases h0 : l = 0
  · simp [h0, zeros, hgen, henc, hvq]
  · simp [h0, zeros, hgen, henc, hvq, hk]

include hE hV in
lemma pb_eL {I : Type} {z lam l : I → ℕ} (hlam : PB z lam) (hl : PB z l) :
    PB z (fun i => eL E V (lam i) (l i)) := by
  obtain ⟨P, hP⟩ := hatQuery_len E V hE hV
  refine PB.polyBound (polyBound_eval P) (PB.add hlam hl) fun i => ?_
  rw [← query_length E V hE hV (lam i) (l i) [] []]
  exact hP _ _ _ _

include hE hV in
lemma pb_hcoins {I : Type} {z lam : I → ℕ} (hlam : PB z lam) :
    PB z (fun i => (hatV E V).coins (lam i)) := by
  show PB z (fun i => V.coins (lam i) + chainCoins E V (lam i))
  exact PB.add (pb_vc V hV hlam) (pb_chain E V hV hE hlam)

lemma pb_k {I : Type} {z lam : I → ℕ} {k : ℕ → ℕ} (hk : PolyBound k) (hlam : PB z lam) :
    PB z (fun i => k (lam i)) :=
  PB.polyBound hk hlam fun _ => le_rfl

/-! ### The sampler -/

end TightPQRepetition.Main.Dev.L54
end

section
set_option autoImplicit false

/-! Algorithm 1: the circuit of one round of one attempt and its action. -/

namespace TightPQRepetition.Main.Dev.T51Q

open QAlgorithms Matrix TightPQRepetition.Main TightPQRepetition.Main.Dev.Circ
  TightPQRepetition.Main.Dev.Rev TightPQRepetition.Main.Dev.Prob
open TightPQRepetition.Main.Dev.L54 (cinv unitary_cinv length_cinv test)
open scoped ComplexConjugate Classical

variable {x : RedCtx} {S nrv : ℕ} (N : Nets x S nrv)

/-- Auxiliary bits with the same scratch, coins and data. -/
structure Same (a a' : AI x S nrv → Bool) : Prop where
  s : ∀ k, a' (aS k) = a (aS k)
  t : ∀ k, a' (aT k) = a (aT k)
  v : ∀ k, a' (aV k) = a (aV k)
  q : ∀ l k, a' (aQ l k) = a (aQ l k)
  k : ∀ l j, a' (aK l j) = a (aK l j)

lemma Same.refl (a : AI x S nrv → Bool) : Same a a :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

lemma Same.trans {a b c : AI x S nrv → Bool} (h : Same a b) (h' : Same b c) : Same a c :=
  ⟨fun k => (h'.s k).trans (h.s k), fun k => (h'.t k).trans (h.t k),
    fun k => (h'.v k).trans (h.v k), fun l k => (h'.q l k).trans (h.q l k),
    fun l k => (h'.k l k).trans (h.k l k)⟩

lemma Same.clean {a a' : AI x S nrv → Bool} (h : Same a a') (c : Clean a) : Clean a' :=
  ⟨fun k => (h.s k).trans (c.1 k), fun k => (h.t k).trans (c.2 k)⟩

lemma Same.rv {a a' : AI x S nrv → Bool} (h : Same a a') : rvA N a' = rvA N a := by
  unfold rvA
  exact congrArg N.rvOf (funext h.v)

lemma Same.xorE {a a' : AI x S nrv → Bool} (h : Same a a') (l : Fin x.m) (d : Bool) :
    T51Q.xorE a' l d = T51Q.xorE a l d := by
  have e1 : (fun k => a' (aQ l k)) = fun k => a (aQ l k) := funext (h.q l)
  have e2 : (fun k => a' (aK l k)) = fun k => a (aK l k) := funext (h.k l)
  unfold T51Q.xorE msgb headA prevA
  rw [e1, e2]

lemma same_update (a : AI x S nrv → Bool) (l : Fin x.m) (j : Fin 3) (b : Bool) :
    Same a (Function.update a (aF l j) b) := by
  constructor <;> intros <;> exact Function.update_of_ne (by simp) _ _

lemma same_setP {P : Type} (a : AI x S nrv → Bool) (ea : P → AI x S nrv) (y : P → Bool)
    (h : ∀ p, (∀ k, ea p ≠ aS k) ∧ (∀ k, ea p ≠ aT k) ∧ (∀ k, ea p ≠ aV k) ∧
      (∀ l k, ea p ≠ aQ l k) ∧ (∀ l k, ea p ≠ aK l k)) : Same a (setP a ea y) := by
  have off : ∀ i : AI x S nrv, (∀ p, ea p ≠ i) → setP a ea y i = a i := fun i hi =>
    Function.extend_apply' _ _ _ (fun ⟨p, hp⟩ => hi p hp)
  exact ⟨fun k => off _ (fun p => (h p).1 k), fun k => off _ (fun p => (h p).2.1 k),
    fun k => off _ (fun p => (h p).2.2.1 k), fun l k => off _ (fun p => (h p).2.2.2.1 l k),
    fun l k => off _ (fun p => (h p).2.2.2.2 l k)⟩

abbrev eJ (l : Fin x.m) : RI x ⊕ EI x → AI x S nrv := fun p => aJ l p
abbrev eH (l : Fin x.m) : PL x l → AI x S nrv := fun p => aH l (incP l p)

lemma eJ_inj (l : Fin x.m) : Function.Injective (eJ (S := S) (nrv := nrv) l) := fun a b h => by
  simpa [eJ] using h

lemma eH_inj (l : Fin x.m) : Function.Injective (eH (S := S) (nrv := nrv) l) := fun a b h =>
  incP_inj l (by simpa [eH] using h)

lemma same_J (a : AI x S nrv → Bool) (l : Fin x.m) (y : RI x ⊕ EI x → Bool) :
    Same a (setP a (eJ l) y) :=
  same_setP a _ _ fun p => by simp [eJ]

/-- The auxiliary bits after a round with flags `f1`, `f2`, discarded `y` and measured `p`. -/
noncomputable def alpha (a : AI x S nrv → Bool) (l : Fin x.m) (f1 : Bool) (y : x.RE) (f2 : Bool)
    (p : Qubits (x.rLen l) × Qubits (x.eLen l)) : AI x S nrv → Bool :=
  setP (Function.update (setP (Function.update a (aF l 1) f1) (eJ l) (reB x y)) (aF l 2) f2)
    (eH l) (abB l p)

/-- The rotation circuit `C_{ε,δ}` for the encryption state `φ`. -/
noncomputable def rotM (rv : x.RVer) (l : Fin x.m) (φ : EuclideanSpace ℂ x.RE) :
    Matrix x.Tp x.Tp ℂ := x.rot (x.projRE φ) (x.piAcc rv l)

noncomputable def PpM (φ : EuclideanSpace ℂ x.RE) (f : Bool) : Matrix x.Sp x.Sp ℂ :=
  if f then x.projRE φ else 1 - x.projRE φ

noncomputable def PaM (rv : x.RVer) (l : Fin x.m) (f : Bool) : Matrix x.Sp x.Sp ℂ :=
  if f then x.piAcc rv l else 1 - x.piAcc rv l

/-- The logical state of a branch of a round. -/
noncomputable def branch (rv : x.RVer) (l : Fin x.m) (φd φq : EuclideanSpace ℂ x.RE)
    (f1 : Bool) (y : x.RE) (f2 : Bool) (p : Qubits (x.rLen l) × Qubits (x.eLen l))
    (χ : x.Tp → ℂ) : x.Tp → ℂ :=
  sw2 l p.1 p.2 (x.lift (x.uVer rv l) *ᵥ (x.lift (PaM rv l f2) *ᵥ
    ((rotM rv l φq)ᴴ *ᵥ appV x (x.lift (PpM φd f1) *ᵥ (rotM rv l φd *ᵥ χ)) y φq)))

/-- The auxiliary bits are ready for round `l`. -/
structure Fresh (a : AI x S nrv → Bool) (l : Fin x.m) : Prop where
  f1 : a (aF l 1) = false
  f2 : a (aF l 2) = false
  j : ∀ p, a (aJ l p) = false
  h : ∀ p, a (aH l p) = false

lemma sum_bool_V1 (a1 a0 : AI x S nrv → Bool) (u v : x.Tp → ℂ) (g : Bool → AI x S nrv → Bool)
    (w : Bool → x.Tp → ℂ) (h1 : g true = a1) (h0 : g false = a0) (hu : w true = u)
    (hv : w false = v) : V1 a1 u + V1 a0 v = ∑ f : Bool, V1 (g f) (w f) := by
  rw [Fintype.sum_bool, h1, h0, hu, hv]

variable {c0 : ℝ} (hS : x.Standing c0) (hl : 1 ≤ x.lam)

/-- The lengths of the basic circuits. -/
def Mb (x : RedCtx) (S : ℕ) {nrv : ℕ} (N : Nets x S nrv) : ℕ :=
  100 * N.t + x.B.size + x.m * (3 * (19 * N.t) + x.B.size) + Fintype.card (RI x)
    + x.m * (19 * N.t) + 18 * (4 * Fintype.card (RI x ⊕ EI x) + 3) + 18 * N.t + 10

include N hS hl in
lemma body_circ (l : Fin x.m) : ∃ (cd body : QCircuit (n1 x S nrv)),
    cd.length ≤ Mb x S N ∧
    body.length ≤ (2 * (x.prog x.epsQ x.delta).length + 8) * (10 * Mb x S N + 1) ∧
    (∀ a : AI x S nrv → Bool, Clean a → ∃ M : Matrix x.RE x.RE ℂ,
      (∀ a' : AI x S nrv → Bool, Clean a' → xorE a' l true = xorE a l true → Rz a' cd (x.lift (wOf M))) ∧
      ∀ re, (M *ᵥ delta0 x) re = phiA a l true re) ∧
    (∃ uC aF0 : QCircuit (n1 x S nrv), uC.length ≤ Mb x S N ∧ aF0.length ≤ Mb x S N ∧
      (∀ a, Clean a → Rz a uC (x.lift (x.uChain (rvA N a) l))) ∧
      (∀ a, ScrClean a → FlagT aF0 (aF l 0) a (fun s => test x (rvA N a) s.1))) ∧
    ∀ a, Clean a → Fresh a l → ∀ χ,
      Circuit.unitary body *ᵥ V1 a χ
        = ∑ f1 : Bool, ∑ y : x.RE, ∑ f2 : Bool, ∑ p : Qubits (x.rLen l) × Qubits (x.eLen l),
          V1 (alpha a l f1 y f2 p)
            (branch (rvA N a) l (phiA a l true) (phiA a l false) f1 y f2 p χ) := by
  have hsize : ∀ j : Fin x.m, (x.B.stepAt j).circ.length ≤ x.B.size := by
    intro j
    have := TightPQRepetition.Main.Dev.L54.step_sizes x.B j.val
    omega
  obtain ⟨cd, hcd, hd⟩ := prep_circ N hS.scheme hS.verifier l true
  obtain ⟨cq, hcq, hq⟩ := prep_circ N hS.scheme hS.verifier l false
  obtain ⟨uC, huC, hU⟩ := uChain_circ N hS (3 * (19 * N.t) + x.B.size)
    (fun j => Nat.add_le_add_left (hsize j) _) l
  obtain ⟨uV, huV, hV⟩ := uVer_circ N hS l
  obtain ⟨zF, zO, hzO, hzOt⟩ := zero_circ (x := x) N
  obtain ⟨zF1, hzF1, hzF1t⟩ := zF l 1
  obtain ⟨aFl, aO, haO, haOt⟩ := acc_circ N
  obtain ⟨aF2, haF2, haF2t⟩ := aFl l 2
  obtain ⟨aF0, haF0, haF0t⟩ := aFl l 0
  obtain ⟨s1, hs1, h1⟩ := swap_circ (x := x) (S := S) (nrv := nrv) N le_rfl elRE elRE_inj (eJ l)
    (eJ_inj l) (fun p k => by simp [eJ])
  obtain ⟨s2, hs2, h2⟩ := swap_circ (x := x) (S := S) (nrv := nrv) N (card_PL l) (elRE ∘ incP l)
    (elRE_inj.comp (incP_inj l)) (eH l) (eH_inj l) (fun p k => by simp [eH])
  set p := x.prog x.epsQ x.delta with hp
  have hpg : ∀ g, RotationInstr.gate g ∈ p → g ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
    (hS.rotation x.epsQ x.delta (L56.epsQ_pos x hl).1 (L56.epsQ_pos x hl).2
      (L56.delta_pos x c0 hS hl).1 (L56.delta_pos x c0 hS hl).2).1
  set cA := uC ++ aO ++ cinv uC with hcA
  set cBd := cinv cd ++ zO ++ cinv (cinv cd) with hcBd
  set cBq := cinv cq ++ zO ++ cinv (cinv cq) with hcBq
  set rd := progC cA cBd p with hrd
  set rq := progC cA cBq p with hrq
  set body := rd ++ (cinv cd ++ zF1 ++ cinv (cinv cd)) ++ s1 ++ cq ++ cinv rq
    ++ (uC ++ aF2 ++ cinv uC) ++ uV ++ s2 with hbody
  have b1 : cd.length ≤ Mb x S N := by unfold Mb; omega
  have b2 : cq.length ≤ Mb x S N := by unfold Mb; omega
  have b3 : uC.length ≤ Mb x S N := by unfold Mb; omega
  have b4 : uV.length ≤ Mb x S N := by
    have := huV.trans (Nat.add_le_add_left (hsize l) _)
    unfold Mb; omega
  have b5 : zO.length ≤ Mb x S N := by unfold Mb; omega
  have b6 : zF1.length ≤ Mb x S N := by unfold Mb; omega
  have b7 : aO.length ≤ Mb x S N := by unfold Mb; omega
  have b8 : aF2.length ≤ Mb x S N := by unfold Mb; omega
  have b9 : aF0.length ≤ Mb x S N := by unfold Mb; omega
  have b10 : s1.length ≤ Mb x S N := by unfold Mb; omega
  have b11 : s2.length ≤ Mb x S N := by unfold Mb; omega
  refine ⟨cd, body, b1, ?_, hd, ⟨uC, aF0, b3, b9, hU, haF0t⟩, fun a ha hfr χ => ?_⟩
  · have lA : cA.length ≤ 3 * Mb x S N := by
      simp only [hcA, List.length_append, length_cinv]; omega
    have lBd : cBd.length ≤ 3 * Mb x S N := by
      simp only [hcBd, List.length_append, length_cinv]; omega
    have lBq : cBq.length ≤ 3 * Mb x S N := by
      simp only [hcBq, List.length_append, length_cinv]; omega
    have ld := length_progC cA cBd p _ lA lBd
    have lq := length_progC cA cBq p _ lA lBq
    have hsmall : p.length * (3 * Mb x S N + 1) ≤ p.length * (10 * Mb x S N + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    have e : (2 * p.length + 8) * (10 * Mb x S N + 1)
        = p.length * (10 * Mb x S N + 1) + p.length * (10 * Mb x S N + 1)
          + 8 * (10 * Mb x S N + 1) := by ring
    simp only [hbody, hrd, hrq, List.length_append, length_cinv]
    omega
  set rv := rvA N a with hrv
  set φd := phiA a l true with hφd
  set φq := phiA a l false with hφq
  -- the controlled projectors, for all auxiliary bits with the same data
  have hacc : ∀ a', Same a a' → Rz a' cA (L56.flatten (cNot (x.piAcc rv l))) := by
    intro a' hs
    have := cnot_circ uC aO (x.uChain (rvA N a') l) (fun s => test x (rvA N a') s.1) a'
      (hU a' (hs.clean ha)) (haOt a' (hs.clean ha).1)
    have e : projOf (x.uChain (rvA N a') l) (fun s => test x (rvA N a') s.1)
        = x.piAcc rv l := by
      rw [hs.rv N]
      unfold projOf RedCtx.piAcc RedCtx.piVer test
      simp only [decide_eq_true_eq]
      rfl
    rw [e] at this
    exact this
  have hrec : ∀ (c : QCircuit (n1 x S nrv)) (d : Bool), (∀ a : AI x S nrv → Bool, Clean a → ∃ M : Matrix x.RE x.RE ℂ,
      (∀ a' : AI x S nrv → Bool, Clean a' → xorE a' l d = xorE a l d → Rz a' c (x.lift (wOf M))) ∧
      ∀ re, (M *ᵥ delta0 x) re = phiA a l d re) →
      ∃ M : Matrix x.RE x.RE ℂ, (∀ a', Same a a' → Rz a' c (x.lift (wOf M))) ∧
        (∀ a', Same a a' → Rz a' (cinv c) (x.lift ((wOf M)ᴴ))) ∧
        projOf ((wOf M)ᴴ) (fun s => decide (s.2 = reZ x)) = x.projRE (phiA a l d) := by
    intro c d h
    obtain ⟨M, hM, hv⟩ := h a ha
    have hM' : ∀ a', Same a a' → Rz a' c (x.lift (wOf M)) := fun a' hs =>
      hM a' (hs.clean ha) (hs.xorE l d)
    refine ⟨M, hM', fun a' hs => ?_, projRE_eq M _ hv⟩
    have := (hM' a' hs).inv
    rwa [lift_conjT] at this
  have hB : ∀ (c : QCircuit (n1 x S nrv)) (d : Bool), (∀ a : AI x S nrv → Bool, Clean a → ∃ M : Matrix x.RE x.RE ℂ,
      (∀ a' : AI x S nrv → Bool, Clean a' → xorE a' l d = xorE a l d → Rz a' c (x.lift (wOf M))) ∧
      ∀ re, (M *ᵥ delta0 x) re = phiA a l d re) → ∀ a', Same a a' →
      Rz a' (cinv c ++ zO ++ cinv (cinv c)) (L56.flatten (cNot (x.projRE (phiA a l d)))) := by
    intro c d h a' hs
    obtain ⟨M, _, hMi, hP⟩ := hrec c d h
    have := cnot_circ (cinv c) zO _ _ a' (hMi a' hs) (hzOt a' (hs.clean ha).1)
    rwa [hP] at this
  have hrotd : ∀ a', Same a a' → Rz a' rd (rotM rv l φd) := fun a' hs =>
    prog_Rz a' cA cBd _ _ (hacc a' hs) (hB cd true hd a' hs) p hpg
  have hrotq : ∀ a', Same a a' → Rz a' (cinv rq) (rotM rv l φq)ᴴ := fun a' hs =>
    (prog_Rz a' cA cBq _ _ (hacc a' hs) (hB cq false hq a' hs) p hpg).inv
  set χ1 := rotM rv l φd *ᵥ χ with hχ1
  have step1 : Circuit.unitary rd *ᵥ V1 a χ = V1 a χ1 := hrotd a (Same.refl a) χ
  -- recording the test of the dummy
  set a1 : Bool → AI x S nrv → Bool := fun f1 => Function.update a (aF l 1) f1 with ha1
  have s1' : ∀ f1, Same a (a1 f1) := fun f1 => same_update a l 1 f1
  have u0 : ∀ (b : AI x S nrv → Bool) (j : Fin 3), b (aF l j) = false →
      Function.update b (aF l j) false = b := by
    intro b j hb
    rw [← hb]; exact Function.update_eq_self _ _
  have step2 : Circuit.unitary (cinv cd ++ zF1 ++ cinv (cinv cd)) *ᵥ V1 a χ1
      = ∑ f1 : Bool, V1 (a1 f1) (x.lift (PpM φd f1) *ᵥ χ1) := by
    obtain ⟨M, _, hMi, hP⟩ := hrec cd true hd
    have := rec_circ (cinv cd) zF1 _ (fun s => decide (s.2 = reZ x)) a (aF l 1) hfr.f1
      (hMi a (Same.refl a)) (hMi _ (same_update a l 1 true)) (hzF1t a ha.1) χ1
    rw [hP] at this
    rw [this]
    refine sum_bool_V1 _ _ _ _ a1 (fun f => x.lift (PpM φd f) *ᵥ χ1) rfl (u0 a 1 hfr.f1)
      ?_ ?_
    · simp [PpM, hφd]
    · simp [PpM, hφd]
  have hsum : ∀ (U : QCircuit (n1 x S nrv)) {ι : Type} [Fintype ι]
      (f : ι → Qubits (n1 x S nrv) → ℂ),
      Circuit.unitary U *ᵥ (∑ i, f i) = ∑ i, Circuit.unitary U *ᵥ f i :=
    fun U ι _ f => Matrix.mulVec_sum _ _ _
  rw [hbody]
  have U : ∀ (c d : QCircuit (n1 x S nrv)) (v : Qubits (n1 x S nrv) → ℂ),
      Circuit.unitary (c ++ d) *ᵥ v = Circuit.unitary d *ᵥ (Circuit.unitary c *ᵥ v) := by
    intro c d v
    rw [unitary_append, ← Matrix.mulVec_mulVec]
  rw [U _ s2, U _ uV, U _ (uC ++ aF2 ++ cinv uC), U _ (cinv rq), U _ cq, U _ s1,
    U rd, step1, step2]
  simp only [hsum]
  refine Finset.sum_congr rfl fun f1 _ => ?_
  set χ2 := x.lift (PpM φd f1) *ᵥ χ1 with hχ2
  have a1J : ∀ p, a1 f1 (eJ l p) = false := fun p => by
    simp only [ha1, eJ]
    rw [Function.update_of_ne (by simp)]
    exact hfr.j p
  rw [h1 (a1 f1) ((s1' f1).clean ha).1 a1J χ2]
  simp only [hsum]
  conv_rhs => rw [← Equiv.sum_comp (reB x).symm]
  refine Finset.sum_congr (by congr!) fun bk _ => ?_
  obtain ⟨y, rfl⟩ := (reB x).surjective bk
  rw [Equiv.symm_apply_apply, swapped_RE]
  set b := setP (a1 f1) (eJ l) (reB x y) with hb
  have sb : Same a b := (s1' f1).trans (same_J _ l _)
  have step4 : Circuit.unitary cq *ᵥ V1 b (sw1 y χ2) = V1 b (appV x χ2 y φq) := by
    obtain ⟨M, hM, _, _⟩ := hrec cq false hq
    obtain ⟨M', hM', hv'⟩ := hq a ha
    have hR := hM' b (sb.clean ha) (sb.xorE l false)
    rw [hR]
    refine congrArg (V1 b) (funext fun t => ?_)
    rw [lift_wOf]
    have e : (fun re => sw1 y χ2 ((t.1.1, re), t.2))
        = χ2 ((t.1.1, y), t.2) • delta0 x := by
      funext re
      simp [sw1, delta0]
    rw [e, Matrix.mulVec_smul, Pi.smul_apply, hv', smul_eq_mul]
    rfl
  rw [step4, hrotq b sb]
  set χ3 := (rotM rv l φq)ᴴ *ᵥ appV x χ2 y φq with hχ3
  have bF : b (aF l 2) = false := by
    rw [hb]
    unfold setP
    rw [Function.extend_apply' _ _ _ (fun ⟨p, hp⟩ => by simp [eJ] at hp)]
    simp only [ha1]
    rw [Function.update_of_ne (by simp)]
    exact hfr.f2
  have sb' : Same a (Function.update b (aF l 2) true) := sb.trans (same_update _ _ _ _)
  have hU' : ∀ a', Same a a' → Rz a' uC (x.lift (x.uChain rv l)) := by
    intro a' hs
    have := hU a' (hs.clean ha)
    rwa [hs.rv N] at this
  have step6 : Circuit.unitary (uC ++ aF2 ++ cinv uC) *ᵥ V1 b χ3
      = ∑ f2 : Bool, V1 (Function.update b (aF l 2) f2) (x.lift (PaM rv l f2) *ᵥ χ3) := by
    have := rec_circ uC aF2 _ (fun s => test x (rvA N b) s.1) b (aF l 2) bF (hU' b sb)
      (hU' _ sb') (haF2t b (sb.clean ha).1) χ3
    have e : projOf (x.uChain rv l) (fun s => test x (rvA N b) s.1) = x.piAcc rv l := by
      rw [sb.rv N]
      unfold projOf RedCtx.piAcc RedCtx.piVer test
      simp only [decide_eq_true_eq]
      rfl
    rw [e] at this
    rw [this]
    refine sum_bool_V1 _ _ _ _ (fun f => Function.update b (aF l 2) f)
      (fun f => x.lift (PaM rv l f) *ᵥ χ3) rfl (u0 b 2 bF) ?_ ?_
    · simp [PaM]
    · simp [PaM]
  rw [step6]
  simp only [hsum]
  refine Finset.sum_congr rfl fun f2 _ => ?_
  set b2 := Function.update b (aF l 2) f2 with hb2
  have sb2 : Same a b2 := sb.trans (same_update _ _ _ _)
  have hV' : Rz b2 uV (x.lift (x.uVer rv l)) := by
    have := hV b2 (sb2.clean ha)
    rwa [sb2.rv N] at this
  rw [hV']
  have b2H : ∀ p, b2 (eH l p) = false := by
    intro p
    simp only [hb2, eH]
    rw [Function.update_of_ne (by simp), hb]
    unfold setP
    rw [Function.extend_apply' _ _ _ (fun ⟨q, hq⟩ => by simp [eJ] at hq)]
    simp only [ha1]
    rw [Function.update_of_ne (by simp)]
    exact hfr.h _
  rw [h2 b2 (sb2.clean ha).1 b2H]
  conv_rhs => rw [← Equiv.sum_comp (abB l).symm]
  refine Finset.sum_congr (by congr!) fun bk _ => ?_
  obtain ⟨p, rfl⟩ := (abB l).surjective bk
  rw [Equiv.symm_apply_apply, swapped_l]
  rfl

end TightPQRepetition.Main.Dev.T51Q
end

section
set_option autoImplicit false

/-! Algorithm 1: one attempt as a prover with one round step per round, and its run. -/

namespace TightPQRepetition.Main.Dev.T51Q

open QAlgorithms Matrix TightPQRepetition.Main TightPQRepetition.Main.Dev.Circ
  TightPQRepetition.Main.Dev.Rev TightPQRepetition.Main.Dev.Prob
open TightPQRepetition.Main.Dev.L54 (cinv unitary_cinv length_cinv test)
open scoped ComplexConjugate Classical

variable {x : RedCtx} {S nrv : ℕ} (N : Nets x S nrv)

/-! ### Wires of a round -/

def inE (x : RedCtx) (S nrv : ℕ) (l : Fin x.m) : List (AI x S nrv) :=
  (if (l : ℕ) = 0 then List.ofFn (fun k : Fin nrv => (aV k : AI x S nrv)) else [])
    ++ List.ofFn (fun k : Fin (x.V.qLen x.lam l) => (aQ l k : AI x S nrv))
    ++ List.ofFn (fun k : Fin (x.E.skLen x.lam) => (aK l k : AI x S nrv))

noncomputable def inW1 (x : RedCtx) (S nrv : ℕ) (l : Fin x.m) : List (Fin (n1 x S nrv)) :=
  (inE x S nrv l).map fun i => iw x S nrv (.inr i)

def outE (x : RedCtx) (S nrv : ℕ) (l : Fin x.m) : List (Idx x S nrv) :=
  [Sum.inr (aF l 0), Sum.inr (aF l 1), Sum.inr (aF l 2)]
    ++ List.ofFn (fun k : Fin (x.rLen l) => (Sum.inr (aH l (.inl ⟨l, k⟩)) : Idx x S nrv))
    ++ (x.B.stepAt l).outW.map fun j => (Sum.inl (lW j) : Idx x S nrv)

noncomputable def outW1 (x : RedCtx) (S nrv : ℕ) (l : Fin x.m) : List (Fin (n1 x S nrv)) :=
  (outE x S nrv l).map (iw x S nrv)

lemma inE_nodup (l : Fin x.m) : (inE x S nrv l).Nodup := by
  unfold inE
  have h1 : (List.ofFn fun k : Fin nrv => (aV k : AI x S nrv)).Nodup :=
    List.nodup_ofFn.2 fun a b h => by simpa [aV] using h
  have h2 : (List.ofFn fun k : Fin (x.V.qLen x.lam l) => (aQ l k : AI x S nrv)).Nodup :=
    List.nodup_ofFn.2 fun a b h => by simpa [aQ] using h
  have h3 : (List.ofFn fun k : Fin (x.E.skLen x.lam) => (aK l k : AI x S nrv)).Nodup :=
    List.nodup_ofFn.2 fun a b h => by simpa [aK] using h
  refine List.Nodup.append (List.Nodup.append ?_ h2 ?_) h3 ?_
  · split_ifs
    · exact h1
    · exact List.nodup_nil
  · intro i hi hj
    split_ifs at hi
    · obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hi
      obtain ⟨k', hk⟩ := List.mem_ofFn.1 hj
      simp [aV, aQ] at hk
    · simp at hi
  · intro i hi hj
    obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hj
    rcases List.mem_append.1 hi with hi | hi
    · split_ifs at hi
      · obtain ⟨k', hk⟩ := List.mem_ofFn.1 hi
        simp [aV, aK] at hk
      · simp at hi
    · obtain ⟨k', hk⟩ := List.mem_ofFn.1 hi
      simp [aQ, aK] at hk

lemma inW1_nodup (l : Fin x.m) : (inW1 x S nrv l).Nodup :=
  (inE_nodup l).map fun a b h => Sum.inr.inj ((iw x S nrv).injective h)

lemma outE_nodup (l : Fin x.m) (h : (x.B.stepAt l).outW.Nodup) : (outE x S nrv l).Nodup := by
  unfold outE
  refine List.Nodup.append (List.Nodup.append ?_ ?_ ?_) ?_ ?_
  · simp [aF]
  · exact List.nodup_ofFn.2 fun a b h => by simpa [aH] using h
  · intro i hi hj
    obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hj
    simp [aF, aH] at hi
  · exact h.map fun a b h => by simpa [lW] using h
  · intro i hi hj
    obtain ⟨j, _, rfl⟩ := List.mem_map.1 hj
    rcases List.mem_append.1 hi with hi | hi
    · simp at hi
    · obtain ⟨k, hk⟩ := List.mem_ofFn.1 hi
      simp at hk

lemma outW1_nodup (l : Fin x.m) (h : (x.B.stepAt l).outW.Nodup) : (outW1 x S nrv l).Nodup :=
  (outE_nodup l h).map (iw x S nrv).injective

/-! ### Loading the incoming message -/

/-- Setting the auxiliary wires listed in `w`, which are `false`. -/
noncomputable def setL (w : List (AI x S nrv)) (b : Bits) (a : AI x S nrv → Bool) :
    AI x S nrv → Bool :=
  fun i => xor (a i) ((w.zip b).any fun p => decide (p.1 = i) && p.2)

lemma load_V1 (w : List (AI x S nrv)) (b : Bits) (a : AI x S nrv → Bool) (ψ : x.Tp → ℂ) :
    loadX (w.map fun i => iw x S nrv (.inr i)) b *ᵥ V1 a ψ = V1 (setL w b a) ψ := by
  funext y
  obtain ⟨⟨t, a'⟩, rfl⟩ := (bas (x := x) (S := S) (nrv := nrv)).surjective y
  rw [loadX_mulVec]
  have e : (fun j => xor (bas (t, a') j) (flipMask (w.map fun i => iw x S nrv (.inr i)) b j))
      = bas (t, fun i => xor (a' i) ((w.zip b).any fun p => decide (p.1 = i) && p.2)) := by
    funext j
    obtain ⟨z, rfl⟩ := (iw x S nrv).surjective j
    have m : flipMask (w.map fun i => iw x S nrv (.inr i)) b (iw x S nrv z)
        = (w.zip b).any fun p => decide (Sum.inr p.1 = z) && p.2 := by
      unfold flipMask
      rw [List.zip_map_left, List.any_map]
      congr 1
      funext p
      simp
    rw [m]
    rcases z with z | z
    · rw [bas_l, bas_l]
      have : ((w.zip b).any fun p => decide ((Sum.inr p.1 : Idx x S nrv) = Sum.inl z) && p.2)
          = false := by
        rw [List.any_eq_false]
        intro p _
        simp
      rw [this, Bool.xor_false]
    · rw [bas_a, bas_a]
      congr 2
      funext p
      simp
  rw [e, V1_bas, V1_bas]
  refine if_congr ?_ rfl rfl
  unfold setL
  constructor
  · intro h
    funext i
    have := congrFun h i
    rw [← this]
    simp
  · intro h
    funext i
    have := congrFun h i
    rw [this]
    simp

lemma setL_off (w : List (AI x S nrv)) (b : Bits) (a : AI x S nrv → Bool) (i : AI x S nrv)
    (h : i ∉ w) : setL w b a i = a i := by
  unfold setL
  have : ((w.zip b).any fun p => decide (p.1 = i) && p.2) = false := by
    rw [List.any_eq_false]
    intro p hp
    simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
    intro e
    exact absurd (e ▸ (List.of_mem_zip hp).1) h
  rw [this, Bool.xor_false]

lemma any_zip_get {α : Type} [DecidableEq α] (w : List α) (hw : w.Nodup) (b : Bits) (k : ℕ)
    (hk : k < w.length) (i : α) (hi : w[k] = i) :
    ((w.zip b).any fun p => decide (p.1 = i) && p.2) = b.getD k false := by
  induction w generalizing b k with
  | nil => simp at hk
  | cons a w ih =>
    rw [List.nodup_cons] at hw
    cases b with
    | nil => simp
    | cons c b =>
      rw [List.zip_cons_cons, List.any_cons]
      cases k with
      | zero =>
        simp only [List.getElem_cons_zero] at hi
        have : ((w.zip b).any fun p => decide (p.1 = i) && p.2) = false := by
          rw [List.any_eq_false]
          intro p hp
          simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
          intro e
          exact absurd (hi ▸ e ▸ (List.of_mem_zip hp).1) hw.1
        rw [this]
        simp [hi]
      | succ k =>
        have hk' : k < w.length := by simpa using hk
        simp only [List.getElem_cons_succ] at hi
        have ne : a ≠ i := fun e => hw.1 (e ▸ hi ▸ List.getElem_mem hk')
        rw [ih hw.2 b k hk' hi]
        simp [ne]

lemma setL_get (w : List (AI x S nrv)) (hw : w.Nodup) (b : Bits) (a : AI x S nrv → Bool) (k : ℕ)
    (hk : k < w.length) (i : AI x S nrv) (hi : w[k] = i) (ha : a i = false) :
    setL w b a i = b.getD k false := by
  unfold setL
  rw [any_zip_get w hw b k hk i hi, ha, Bool.false_xor]

lemma notMem_inE (l : Fin x.m) (i : AI x S nrv) (h1 : ∀ k, i ≠ aV k) (h2 : ∀ k, i ≠ aQ l k)
    (h3 : ∀ k, i ≠ aK l k) : i ∉ inE x S nrv l := by
  unfold inE
  simp only [List.mem_append, not_or]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · split_ifs
    · rw [List.mem_ofFn]
      rintro ⟨k, rfl⟩
      exact h1 k rfl
    · simp
  · rw [List.mem_ofFn]
    rintro ⟨k, rfl⟩
    exact h2 k rfl
  · rw [List.mem_ofFn]
    rintro ⟨k, rfl⟩
    exact h3 k rfl

/-- The message string written in round `l`. -/
def msgS (l : ℕ) (u q sk : Bits) : Bits := (if l = 0 then u else []) ++ q ++ sk

section Loaded

variable (l : Fin x.m) (u q sk : Bits) (a : AI x S nrv → Bool)
  (hu : u.length = nrv) (hq : q.length = x.V.qLen x.lam l) (hsk : sk.length = x.E.skLen x.lam)

include hu hq hsk in
lemma msg_get (k : ℕ) (hk : k < (inE x S nrv l).length) (i : AI x S nrv)
    (hi : (inE x S nrv l)[k] = i) (ha : a i = false) :
    setL (inE x S nrv l) (msgS l u q sk) a i = (msgS l u q sk).getD k false :=
  setL_get _ (inE_nodup l) _ _ k hk i hi ha

include hu hq hsk in
lemma load_q (ha : ∀ k, a (aQ l k) = false) (k : Fin (x.V.qLen x.lam l)) :
    setL (inE x S nrv l) (msgS l u q sk) a (aQ l k) = q.getD k false := by
  set p := (if (l : ℕ) = 0 then nrv else 0) with hp
  have lp : (if (l : ℕ) = 0 then List.ofFn (fun k : Fin nrv => (aV k : AI x S nrv)) else []).length
      = p := by
    rw [hp]; split_ifs <;> simp
  have lu : (if (l : ℕ) = 0 then u else []).length = p := by
    rw [hp]; split_ifs <;> simp [hu]
  have hk : p + k.val < (inE x S nrv l).length := by
    unfold inE
    simp only [List.length_append, lp, List.length_ofFn]
    omega
  rw [msg_get l u q sk a hu hq hsk (p + k.val) hk (aQ l k) ?_ (ha k)]
  · unfold msgS
    rw [List.getD_append _ _ _ _ (by rw [List.length_append, lu, hq]; omega),
      List.getD_append_right _ _ _ _ (by rw [lu]; omega), lu, Nat.add_sub_cancel_left]
  · rw [← Option.some_inj, ← List.getElem?_eq_getElem]
    unfold inE
    rw [List.getElem?_append_left (by simp only [List.length_append, lp, List.length_ofFn]; omega),
      List.getElem?_append_right (by rw [lp]; omega), lp, Nat.add_sub_cancel_left,
      List.getElem?_eq_getElem (by simp)]
    simp

include hu hq hsk in
lemma load_k (ha : ∀ k, a (aK l k) = false) (k : Fin (x.E.skLen x.lam)) :
    setL (inE x S nrv l) (msgS l u q sk) a (aK l k) = sk.getD k false := by
  set p := (if (l : ℕ) = 0 then nrv else 0) with hp
  have lp : (if (l : ℕ) = 0 then List.ofFn (fun k : Fin nrv => (aV k : AI x S nrv)) else []).length
      = p := by
    rw [hp]; split_ifs <;> simp
  have lu : (if (l : ℕ) = 0 then u else []).length = p := by
    rw [hp]; split_ifs <;> simp [hu]
  have hk : p + x.V.qLen x.lam l + k.val < (inE x S nrv l).length := by
    unfold inE
    simp only [List.length_append, lp, List.length_ofFn]
    omega
  rw [msg_get l u q sk a hu hq hsk _ hk (aK l k) ?_ (ha k)]
  · unfold msgS
    rw [List.getD_append_right _ _ _ _ (by rw [List.length_append, lu, hq]; omega),
      List.length_append, lu, hq, Nat.add_sub_cancel_left]
  · rw [← Option.some_inj, ← List.getElem?_eq_getElem]
    unfold inE
    rw [List.getElem?_append_right (by simp only [List.length_append, lp, List.length_ofFn]; omega)]
    simp only [List.length_append, lp, List.length_ofFn]
    rw [Nat.add_sub_cancel_left, List.getElem?_eq_getElem (by simp)]
    simp

include hu hq hsk in
lemma load_v (hl : (l : ℕ) = 0) (ha : ∀ k, a (aV k) = false) (k : Fin nrv) :
    setL (inE x S nrv l) (msgS l u q sk) a (aV k) = u.getD k false := by
  have hk : k.val < (inE x S nrv l).length := by
    unfold inE
    simp only [if_pos hl, List.length_append, List.length_ofFn]
    omega
  rw [msg_get l u q sk a hu hq hsk _ hk (aV k) ?_ (ha k)]
  · unfold msgS
    rw [if_pos hl, List.getD_append _ _ _ _ (by rw [List.length_append]; omega),
      List.getD_append _ _ _ _ (by omega)]
  · unfold inE
    simp only [if_pos hl]
    rw [List.getElem_append_left (by simp only [List.length_append, List.length_ofFn]; omega),
      List.getElem_append_left (by simp), List.getElem_ofFn]

end Loaded

/-! ### Measuring -/

/-- The measured string of a branch with flags `e`, `true`, `true`. -/
def ostr (l : Fin x.m) (e : Bool) (a : Qubits (x.rLen l)) (c : Qubits (x.B.outLen l)) : Bits :=
  [e, true, true] ++ toBits a ++ toBits c

noncomputable def zproj (l : ℕ) (cs : Bits) (χ : x.Tp → ℂ) : x.Tp → ℂ :=
  fun t => if x.zAt t.1.1 l = cs then χ t else 0

lemma outcome_V1 (l : Fin x.m) (cs : Bits) (a : AI x S nrv → Bool) (χ : x.Tp → ℂ)
    (f0 f1 f2 : Bool) (r : Qubits (x.rLen l)) (c : Qubits (x.B.outLen l))
    (hcs : cs = [f0, f1, f2] ++ toBits r ++ toBits c) :
    outcomeProj (outW1 x S nrv l) cs *ᵥ V1 a χ
      = if a (aF l 0) = f0 ∧ a (aF l 1) = f1 ∧ a (aF l 2) = f2 ∧
          (∀ k, a (aH l (.inl ⟨l, k⟩)) = r k)
        then V1 a (zproj l (toBits c) χ) else 0 := by
  funext y
  obtain ⟨⟨t, a'⟩, rfl⟩ := (bas (x := x) (S := S) (nrv := nrv)).surjective y
  have em : (outW1 x S nrv l).map (bas (t, a'))
      = [a' (aF l 0), a' (aF l 1), a' (aF l 2)]
        ++ toBits (fun k : Fin (x.rLen l) => a' (aH l (.inl ⟨l, k⟩))) ++ x.zAt t.1.1 l := by
    unfold outW1 outE
    rw [List.map_map, List.map_append, List.map_append, List.map_map, toBits, List.map_ofFn]
    congr 1
    · congr 1
      · simp [bas_a]
      · congr 1
        funext k
        exact bas_a t a' _
    · unfold RedCtx.zAt
      refine List.map_congr_left fun j _ => ?_
      exact bas_l t a' _
  have iff : (outW1 x S nrv l).map (bas (t, a')) = cs ↔
      (a' (aF l 0) = f0 ∧ a' (aF l 1) = f1 ∧ a' (aF l 2) = f2 ∧
        (∀ k, a' (aH l (.inl ⟨l, k⟩)) = r k)) ∧ x.zAt t.1.1 l = toBits c := by
    rw [em, hcs]
    constructor
    · intro h
      have h1 := List.append_inj h (by simp [toBits])
      have h2 := List.append_inj h1.1 (by simp)
      simp only [List.cons.injEq, and_true] at h2
      refine ⟨⟨h2.1.1, h2.1.2.1, h2.1.2.2, fun k => ?_⟩, h1.2⟩
      exact congrFun (List.ofFn_injective h2.2) k
    · rintro ⟨⟨h0, h1, h2, h3⟩, h4⟩
      rw [h0, h1, h2, h4, funext h3]
  unfold outcomeProj
  rw [mulVec_diagonal, V1_bas]
  simp only [iff]
  by_cases ha : a' = a
  · subst ha
    split_ifs <;> simp_all [V1_bas, zproj]
  · split_ifs <;> simp [V1_bas, ha]

lemma zproj_sw2 (l : Fin x.m) (a : Qubits (x.rLen l)) (b : Qubits (x.eLen l))
    (c : Qubits (x.B.outLen l)) (χ : x.Tp → ℂ) :
    zproj l (toBits c) (sw2 l a b χ) = x.lift (x.measOp l a b c) *ᵥ χ := by
  funext t
  obtain ⟨⟨w, R, E⟩, o⟩ := t
  rw [lift_mulVec]
  unfold zproj sw2 Matrix.mulVec dotProduct RedCtx.measOp
  simp only [Matrix.of_apply, ite_mul, one_mul, zero_mul]
  by_cases hz : x.zAt w l = toBits c ∧ R l = (fun _ => false) ∧ E l = (fun _ => false)
  · obtain ⟨hz, hR, hE⟩ := hz
    rw [if_pos hz, if_pos ⟨hR, hE⟩]
    rw [Finset.sum_eq_single (w, (Function.update R l a, Function.update E l b))]
    · rw [if_pos]
      refine ⟨by simp, by simp, hz, ?_⟩
      have eR : Function.update (Function.update R l a) l (fun _ => false) = R := by
        rw [Function.update_idem, ← hR, Function.update_eq_self]
      have eE : Function.update (Function.update E l b) l (fun _ => false) = E := by
        rw [Function.update_idem, ← hE, Function.update_eq_self]
      simp only [eR, eE]
    · rintro ⟨w', R', E'⟩ _ hne
      rw [if_neg]
      rintro ⟨h1, h2, _, h4⟩
      refine hne ?_
      simp only [Prod.mk.injEq] at h4 h1 h2
      obtain ⟨hw, hR', hE'⟩ := h4
      subst hw
      refine Prod.ext rfl (Prod.ext ?_ ?_)
      · show R' = Function.update R l a
        rw [hR', Function.update_idem, ← h1, Function.update_eq_self]
      · show E' = Function.update E l b
        rw [hE', Function.update_idem, ← h2, Function.update_eq_self]
    · simp
  · rw [Finset.sum_eq_zero]
    · split_ifs with h1 h2
      · exact absurd ⟨h1, h2⟩ hz
      · rfl
      · rfl
    · rintro ⟨w', R', E'⟩ _
      rw [if_neg]
      rintro ⟨_, _, h3, h4⟩
      simp only [Prod.mk.injEq] at h4
      obtain ⟨hw, hR, hE⟩ := h4
      subst hw
      exact hz ⟨h3, by rw [hR, Function.update_self], by rw [hE, Function.update_self]⟩

/-! ### The circuits of the rounds -/

variable {c0 : ℝ} (hS : x.Standing c0) (hl : 1 ≤ x.lam)

noncomputable def cdC (l : Fin x.m) : QCircuit (n1 x S nrv) :=
  Classical.choose (body_circ N hS hl l)

noncomputable def bodyC (l : Fin x.m) : QCircuit (n1 x S nrv) :=
  Classical.choose (Classical.choose_spec (body_circ N hS hl l))

noncomputable def uC0 (l : Fin x.m) : QCircuit (n1 x S nrv) :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec (body_circ N hS hl l))).2.2.2.1

noncomputable def aF0C (l : Fin x.m) : QCircuit (n1 x S nrv) :=
  Classical.choose (Classical.choose_spec
    (Classical.choose_spec (Classical.choose_spec (body_circ N hS hl l))).2.2.2.1)

noncomputable def circ1 (l : Fin x.m) : QCircuit (n1 x S nrv) :=
  if (l : ℕ) = 0 then
    cdC N hS hl l ++ (uC0 N hS hl l ++ aF0C N hS hl l ++ cinv (uC0 N hS hl l)) ++ bodyC N hS hl l
  else bodyC N hS hl l

noncomputable def step1 (l : Fin x.m) : RoundStep (n1 x S nrv) :=
  ⟨inW1 x S nrv l, circ1 N hS hl l, outW1 x S nrv l⟩

lemma circ1_length (l : Fin x.m) :
    (circ1 N hS hl l).length
      ≤ 5 * Mb x S N + (2 * (x.prog x.epsQ x.delta).length + 8) * (10 * Mb x S N + 1) := by
  have h := Classical.choose_spec (Classical.choose_spec (body_circ N hS hl l))
  have hu := Classical.choose_spec (Classical.choose_spec h.2.2.2.1)
  have h1 : (cdC N hS hl l).length ≤ Mb x S N := h.1
  have h2 : (bodyC N hS hl l).length
      ≤ (2 * (x.prog x.epsQ x.delta).length + 8) * (10 * Mb x S N + 1) := h.2.1
  have h3 : (uC0 N hS hl l).length ≤ Mb x S N := hu.1
  have h4 : (aF0C N hS hl l).length ≤ Mb x S N := hu.2.1
  unfold circ1
  split_ifs <;> (try simp only [List.length_append, length_cinv]) <;> omega

lemma body_run (l : Fin x.m) (a : AI x S nrv → Bool) (ha : Clean a) (hf : Fresh a l)
    (χ : x.Tp → ℂ) :
    Circuit.unitary (bodyC N hS hl l) *ᵥ V1 a χ
      = ∑ f1 : Bool, ∑ y : x.RE, ∑ f2 : Bool, ∑ p : Qubits (x.rLen l) × Qubits (x.eLen l),
          V1 (alpha a l f1 y f2 p)
            (branch (rvA N a) l (phiA a l true) (phiA a l false) f1 y f2 p χ) :=
  (Classical.choose_spec (Classical.choose_spec (body_circ N hS hl l))).2.2.2.2 a ha hf χ

/-! ### The auxiliary bits of a branch -/

lemma alpha_off (a : AI x S nrv → Bool) (l : Fin x.m) (f1 : Bool) (y : x.RE) (f2 : Bool)
    (p : Qubits (x.rLen l) × Qubits (x.eLen l)) (i : AI x S nrv) (h1 : i ≠ aF l 1)
    (h2 : i ≠ aF l 2) (h3 : ∀ q, i ≠ aJ l q) (h4 : ∀ q, i ≠ aH l q) :
    alpha a l f1 y f2 p i = a i := by
  unfold alpha setP
  rw [Function.extend_apply' _ _ _ (fun ⟨q, hq⟩ => h4 _ hq.symm), Function.update_of_ne h2,
    Function.extend_apply' _ _ _ (fun ⟨q, hq⟩ => h3 _ hq.symm), Function.update_of_ne h1]

lemma alpha_f1 (a : AI x S nrv → Bool) (l : Fin x.m) (f1 : Bool) (y : x.RE) (f2 : Bool)
    (p : Qubits (x.rLen l) × Qubits (x.eLen l)) : alpha a l f1 y f2 p (aF l 1) = f1 := by
  unfold alpha setP
  rw [Function.extend_apply' _ _ _ (fun ⟨q, hq⟩ => by simp [eH, aF, aH] at hq),
    Function.update_of_ne (by simp [aF]),
    Function.extend_apply' _ _ _ (fun ⟨q, hq⟩ => by simp [eJ, aF, aJ] at hq),
    Function.update_self]

lemma alpha_f2 (a : AI x S nrv → Bool) (l : Fin x.m) (f1 : Bool) (y : x.RE) (f2 : Bool)
    (p : Qubits (x.rLen l) × Qubits (x.eLen l)) : alpha a l f1 y f2 p (aF l 2) = f2 := by
  unfold alpha setP
  rw [Function.extend_apply' _ _ _ (fun ⟨q, hq⟩ => by simp [eH, aF, aH] at hq),
    Function.update_self]

lemma alpha_J (a : AI x S nrv → Bool) (l : Fin x.m) (f1 : Bool) (y : x.RE) (f2 : Bool)
    (p : Qubits (x.rLen l) × Qubits (x.eLen l)) (q : RI x ⊕ EI x) :
    alpha a l f1 y f2 p (aJ l q) = reB x y q := by
  unfold alpha setP
  rw [Function.extend_apply' _ _ _ (fun ⟨r, hr⟩ => by simp [eH, aJ, aH] at hr),
    Function.update_of_ne (by simp [aF, aJ])]
  exact (eJ_inj l).extend_apply _ _ q

lemma alpha_H (a : AI x S nrv → Bool) (l : Fin x.m) (f1 : Bool) (y : x.RE) (f2 : Bool)
    (p : Qubits (x.rLen l) × Qubits (x.eLen l)) (q : PL x l) :
    alpha a l f1 y f2 p (aH l (incP l q)) = abB l p q := by
  unfold alpha setP
  exact (eH_inj l).extend_apply _ _ q

lemma alpha_R (a : AI x S nrv → Bool) (l : Fin x.m) (f1 : Bool) (y : x.RE) (f2 : Bool)
    (p : Qubits (x.rLen l) × Qubits (x.eLen l)) (k : Fin (x.rLen l)) :
    alpha a l f1 y f2 p (aH l (.inl ⟨l, k⟩)) = p.1 k :=
  alpha_H a l f1 y f2 p (.inl k)

/-- The state of the auxiliary bits before round `l`. -/
structure Inv (u : Bits) (l : ℕ) {κ : Type} (A : κ → AI x S nrv → Bool) : Prop where
  inj : Function.Injective A
  clean : ∀ i, Clean (A i)
  coins : l ≠ 0 → ∀ i (k : Fin nrv), A i (aV k) = u.getD k false
  coins0 : l = 0 → ∀ i (k : Fin nrv), A i (aV k) = false
  flags : ∀ i (l' : Fin x.m), l ≤ l' → ∀ j, (l' : ℕ) ≠ 0 → A i (aF l' j) = false
  fresh : ∀ i (l' : Fin x.m), l ≤ l' → Fresh (A i) l'
  q : ∀ i (l' : Fin x.m), l ≤ l' → ∀ k, A i (aQ l' k) = false
  k : ∀ i (l' : Fin x.m), l ≤ l' → ∀ k, A i (aK l' k) = false

/-- The auxiliary bits after loading and a successful round. -/
noncomputable def nextA (u q sk : Bits) (l : Fin x.m) {κ : Type} (A : κ → AI x S nrv → Bool)
    (r : Qubits (x.rLen l)) (i : κ × x.RE × Qubits (x.eLen l)) : AI x S nrv → Bool :=
  alpha (setL (inE x S nrv l) (msgS l u q sk) (A i.1)) l true i.2.1 true (r, i.2.2)

variable {u q sk : Bits}

lemma setL_inj (w : List (AI x S nrv)) (b : Bits) : Function.Injective (setL (x := x) w b) := by
  intro a a' h
  funext i
  have := congrFun h i
  unfold setL at this
  exact Bool.xor_left_inj.1 this

lemma next_inv {l : Fin x.m} {κ : Type} {A : κ → AI x S nrv → Bool} (hA : Inv u l A)
    (hu : u.length = nrv) (hq : q.length = x.V.qLen x.lam l) (hsk : sk.length = x.E.skLen x.lam)
    (r : Qubits (x.rLen l)) : Inv u (l + 1) (nextA u q sk l A r) := by
  have off : ∀ (i : κ × x.RE × Qubits (x.eLen l)) (j : AI x S nrv),
      j ≠ aF l 1 → j ≠ aF l 2 → (∀ p, j ≠ aJ l p) → (∀ p, j ≠ aH l p) → j ∉ inE x S nrv l →
      nextA u q sk l A r i j = A i.1 j := by
    intro i j h1 h2 h3 h4 h5
    unfold nextA
    rw [alpha_off _ _ _ _ _ _ _ h1 h2 h3 h4, setL_off _ _ _ _ h5]
  have later : ∀ l' : Fin x.m, (l : ℕ) + 1 ≤ l' → l' ≠ l := fun l' h e => by subst e; omega
  have mV : ∀ k : Fin nrv, (l : ℕ) ≠ 0 → (aV k : AI x S nrv) ∉ inE x S nrv l := by
    intro k h0
    unfold inE
    rw [if_neg h0, List.nil_append]
    simp [aV, aQ, aK]
  have coins : ∀ (i : κ × x.RE × Qubits (x.eLen l)) (k : Fin nrv),
      nextA u q sk l A r i (aV k) = u.getD k false := by
    intro i k
    have e : nextA u q sk l A r i (aV k)
        = setL (inE x S nrv l) (msgS l u q sk) (A i.1) (aV k) := by
      unfold nextA
      exact alpha_off _ _ _ _ _ _ _ (by simp [aV, aF]) (by simp [aV, aF]) (by simp [aV, aJ])
        (by simp [aV, aH])
    rw [e]
    by_cases h0 : (l : ℕ) = 0
    · exact load_v l u q sk _ hu hq hsk h0 (hA.coins0 h0 i.1) k
    · rw [setL_off _ _ _ _ (mV k h0)]
      exact hA.coins h0 i.1 k
  refine ⟨?_, ?_, fun _ => coins, fun h => by omega, ?_, ?_, ?_, ?_⟩
  · rintro ⟨i, y, b⟩ ⟨i', y', b'⟩ h
    have hy : y = y' := by
      refine (reB x).injective (funext fun p => ?_)
      have := congrFun h (aJ l p)
      unfold nextA at this
      rwa [alpha_J, alpha_J] at this
    have hb : b = b' := by
      funext k
      have := congrFun h (aH l (incP l (.inr k)))
      unfold nextA at this
      rw [alpha_H, alpha_H] at this
      exact this
    have hi : i = i' := by
      refine hA.inj (setL_inj (inE x S nrv l) (msgS l u q sk) (funext fun j => ?_))
      have fr : ∀ i : κ, (∀ j : AI x S nrv, (j = aF l 1 ∨ j = aF l 2 ∨ (∃ p, j = aJ l p) ∨
          ∃ p, j = aH l p) → setL (inE x S nrv l) (msgS l u q sk) (A i) j = false) := by
        intro i j hj
        have fi := hA.fresh i l le_rfl
        rw [setL_off]
        · rcases hj with rfl | rfl | ⟨p, rfl⟩ | ⟨p, rfl⟩
          exacts [fi.f1, fi.f2, fi.j p, fi.h p]
        · refine notMem_inE l j ?_ ?_ ?_ <;> intro k <;>
            rcases hj with rfl | rfl | ⟨p, rfl⟩ | ⟨p, rfl⟩ <;> simp [aV, aQ, aK, aF, aJ, aH]
      by_cases hj : j = aF l 1 ∨ j = aF l 2 ∨ (∃ p, j = aJ l p) ∨ ∃ p, j = aH l p
      · rw [fr i j hj, fr i' j hj]
      · simp only [not_or, not_exists] at hj
        have := congrFun h j
        unfold nextA at this
        rwa [alpha_off _ _ _ _ _ _ _ hj.1 hj.2.1 hj.2.2.1 hj.2.2.2,
          alpha_off _ _ _ _ _ _ _ hj.1 hj.2.1 hj.2.2.1 hj.2.2.2] at this
    rw [hi, hy, hb]
  · intro i
    constructor
    · intro k
      rw [off i _ (by simp [aS, aF]) (by simp [aS, aF]) (by simp [aS, aJ]) (by simp [aS, aH])
        (notMem_inE l _ (by simp [aS, aV]) (by simp [aS, aQ]) (by simp [aS, aK]))]
      exact (hA.clean i.1).1 k
    · intro k
      rw [off i _ (by simp [aT, aF]) (by simp [aT, aF]) (by simp [aT, aJ]) (by simp [aT, aH])
        (notMem_inE l _ (by simp [aT, aV]) (by simp [aT, aQ]) (by simp [aT, aK]))]
      exact (hA.clean i.1).2 k
  · intro i l' h j h0
    have ne := later l' h
    rw [off i _ (by simp [aF, ne]) (by simp [aF, ne]) (by simp [aF, aJ]) (by simp [aF, aH])
      (notMem_inE l _ (by simp [aF, aV]) (by simp [aF, aQ]) (by simp [aF, aK]))]
    exact hA.flags i.1 l' (by omega) j h0
  · intro i l' h
    have ne := later l' h
    have fi := hA.fresh i.1 l' (by omega)
    have mF : ∀ j, (aF l' j : AI x S nrv) ∉ inE x S nrv l := fun j =>
      notMem_inE l _ (by simp [aF, aV]) (by simp [aF, aQ]) (by simp [aF, aK])
    constructor
    · rw [off i _ (by simp [aF, ne]) (by simp [aF, ne]) (by simp [aF, aJ]) (by simp [aF, aH])
        (mF _)]
      exact fi.f1
    · rw [off i _ (by simp [aF, ne]) (by simp [aF, ne]) (by simp [aF, aJ]) (by simp [aF, aH])
        (mF _)]
      exact fi.f2
    · intro p
      rw [off i _ (by simp [aF, aJ]) (by simp [aF, aJ]) (by simp [aJ, ne]) (by simp [aJ, aH])
        (notMem_inE l _ (by simp [aJ, aV]) (by simp [aJ, aQ]) (by simp [aJ, aK]))]
      exact fi.j p
    · intro p
      rw [off i _ (by simp [aF, aH]) (by simp [aF, aH]) (by simp [aJ, aH]) (by simp [aH, ne])
        (notMem_inE l _ (by simp [aH, aV]) (by simp [aH, aQ]) (by simp [aH, aK]))]
      exact fi.h p
  · intro i l' h k
    have ne := later l' h
    rw [off i _ (by simp [aQ, aF]) (by simp [aQ, aF]) (by simp [aQ, aJ]) (by simp [aQ, aH])]
    · exact hA.q i.1 l' (by omega) k
    · refine notMem_inE l _ (by simp [aQ, aV]) (fun k' e => ?_) (by simp [aQ, aK])
      simp only [aQ, Sum.inr.injEq, Sum.inl.injEq, Sigma.mk.injEq] at e
      exact ne e.1
  · intro i l' h k
    have ne := later l' h
    rw [off i _ (by simp [aK, aF]) (by simp [aK, aF]) (by simp [aK, aJ]) (by simp [aK, aH])]
    · exact hA.k i.1 l' (by omega) k
    · refine notMem_inE l _ (by simp [aK, aV]) (by simp [aK, aQ]) (fun k' e => ?_)
      simp only [aK, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at e
      exact ne e.1

/-! ### One successful round -/

variable (rv : x.RVer)

/-- The body of a round followed by the measurement, on a family loaded with `q` and `sk`. -/
lemma round_body (l : Fin x.m) (hq : q.length = x.V.qLen x.lam l)
    (hsk : sk.length = x.E.skLen x.lam) {κ : Type} [Fintype κ] (B : κ → AI x S nrv → Bool)
    (χ : κ → x.Tp → ℂ) (e : Bool) (hc : ∀ i, Clean (B i)) (hf : ∀ i, Fresh (B i) l)
    (he : ∀ i, B i (aF l 0) = e) (hrv : ∀ i, rvA N (B i) = rv)
    (hQ : ∀ i (k : Fin (x.V.qLen x.lam l)), B i (aQ l k) = q.getD k false)
    (hK : ∀ i (k : Fin (x.E.skLen x.lam)), B i (aK l k) = sk.getD k false)
    (a : Qubits (x.rLen l)) (c : Qubits (x.B.outLen l)) :
    outcomeProj (outW1 x S nrv l) (ostr l e a c) *ᵥ
        (Circuit.unitary (bodyC N hS hl l) *ᵥ ∑ i, V1 (B i) (χ i))
      = ∑ i : κ × x.RE × Qubits (x.eLen l),
          V1 (alpha (B i.1) l true i.2.1 true (a, i.2.2))
            (Kop x rv l a i.2.2 c (preV x rv l q sk (χ i.1) i.2.1)) := by
  have hhead : ∀ i, headA (B i) l false = q := by
    intro i
    unfold headA
    rw [if_neg (by decide)]
    refine List.ext_getElem (by simp [hq]) fun k h1 h2 => ?_
    rw [List.getElem_ofFn, hQ, List.getD_eq_getElem _ _ h2]
  have hprev : ∀ i, prevA (B i) l = sk := by
    intro i
    unfold prevA
    refine List.ext_getElem (by simp [hsk]) fun k h1 h2 => ?_
    rw [List.getElem_ofFn, hK, List.getD_eq_getElem _ _ h2]
  have hd : ∀ i, phiA (B i) l true = x.encZero l sk := by
    intro i
    unfold phiA RedCtx.encZero
    rw [hprev]
    rfl
  have hq' : ∀ i, phiA (B i) l false = x.encState l q sk := by
    intro i
    unfold phiA
    rw [hprev, hhead]
  rw [Matrix.mulVec_sum, Matrix.mulVec_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [body_run N hS hl l (B i) (hc i) (hf i), hrv, hd, hq']
  have pr : ∀ (f1 : Bool) (y : x.RE) (f2 : Bool) (p : Qubits (x.rLen l) × Qubits (x.eLen l))
      (w : x.Tp → ℂ),
      outcomeProj (outW1 x S nrv l) (ostr l e a c) *ᵥ V1 (alpha (B i) l f1 y f2 p) w
        = if f1 = true ∧ f2 = true ∧ p.1 = a then
            V1 (alpha (B i) l f1 y f2 p) (zproj l (toBits c) w) else 0 := by
    intro f1 y f2 p w
    rw [outcome_V1 l (ostr l e a c) _ w e true true a c rfl]
    refine if_congr ?_ rfl rfl
    have e0 : alpha (B i) l f1 y f2 p (aF l 0) = e := by
      rw [alpha_off _ _ _ _ _ _ _ (by simp [aF]) (by simp [aF]) (by simp [aF, aJ])
        (by simp [aF, aH]), he]
    simp only [e0, alpha_f1, alpha_f2, alpha_R, true_and, funext_iff]
  simp only [Matrix.mulVec_sum, pr]
  refine (Finset.sum_eq_single true ?_ ?_).trans ?_
  · intro f1 _ h
    simp [h]
  · simp
  conv_rhs => rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  refine (Finset.sum_eq_single true ?_ ?_).trans ?_
  · intro f2 _ h
    simp [h]
  · simp
  conv_lhs => rw [Fintype.sum_prod_type]
  refine (Finset.sum_eq_single a ?_ ?_).trans ?_
  · intro p _ h
    simp [h]
  · simp
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [if_pos ⟨rfl, rfl, rfl⟩]
  refine congrArg (V1 _) ?_
  unfold branch
  rw [zproj_sw2]
  rfl

/-! ### The run of the successful branch -/

variable (rq : Qubits (x.V.coins x.lam)) (V' : x.Rr → x.Zs → ℝ)

/-- The external query of round `l` after the answers `ans`. -/
def qOf (l : ℕ) (ans : List Bits) : Bits := x.V.query x.lam (toBits rq) l ans

/-- The success weight of the run of rounds `l, …` of one attempt, summed over the outcomes with
accepting flags. -/
noncomputable def Tc (u : Bits) : ℕ → (rnd : Fin x.m) → x.Rr → x.Zs → List Bits → Bits →
    (Qubits (n1 x S nrv) → ℂ) → ℝ
  | 0, _, _, _, _, _, _ => 0
  | f + 1, rnd, A, C, ans, sk, v =>
    ∑ a : Qubits (x.rLen rnd), ∑ c : Qubits (x.B.outLen rnd),
      let v' := outcomeProj (outW1 x S nrv rnd) (ostr rnd (decide ((rnd : ℕ) = 0)) a c) *ᵥ
        ((step1 N hS hl rnd).op (msgS rnd u (qOf rq rnd ans) sk) *ᵥ v)
      if h : (rnd : ℕ) + 1 < x.m then
        Tc u f ⟨(rnd : ℕ) + 1, h⟩ (Function.update A rnd a) (Function.update C rnd c)
          (ans ++ [ansOf x x.lam (toBits a) (toBits c)]) (x.skOf (toBits a)) v'
      else V' (Function.update A rnd a) (Function.update C rnd c) * nsq v'

lemma sk_len (hS : x.Standing c0) (b : Bits) : (x.skOf b).length = x.E.skLen x.lam :=
  (hS.scheme.2.2.2.2.1 _ _).2

lemma q_len (hS : x.Standing c0) (l : ℕ) (ans : List Bits) :
    (qOf (x := x) rq l ans).length = x.V.qLen x.lam l := hS.verifier.2.2.2.1 _ _ _ _

/-- Loading a family before round `l`. -/
lemma load_fam {l : Fin x.m} {κ : Type} [Fintype κ] (w : List (AI x S nrv)) (b : Bits)
    (A : κ → AI x S nrv → Bool) (χ : κ → x.Tp → ℂ) :
    loadX (w.map fun i => iw x S nrv (.inr i)) b *ᵥ (∑ i, V1 (A i) (χ i))
      = ∑ i, V1 (setL w b (A i)) (χ i) := by
  rw [Matrix.mulVec_sum]
  exact Finset.sum_congr rfl fun i _ => load_V1 _ _ _ _

variable (hrvOf : ∀ r : Fin nrv → Bool, True)

set_option maxHeartbeats 1000000 in
/-- The run from round `l ≥ 1` on. -/
lemma Tc_Gs (u : Bits) (hu : u.length = nrv) (hrv : N.rvOf (fun k => u.getD k false) = rv) (f : ℕ) :
    ∀ (rnd : Fin x.m), (rnd : ℕ) ≠ 0 → ∀ (A : x.Rr) (C : x.Zs) (ans : List Bits) (sk : Bits),
      sk.length = x.E.skLen x.lam → ∀ (κ : Type) [Fintype κ] (B : κ → AI x S nrv → Bool)
        (χ : κ → x.Tp → ℂ), Inv u rnd B →
      Tc N hS hl rq V' u f rnd A C ans sk (∑ i, V1 (B i) (χ i))
        = ∑ i, ∑ y : x.RE, Gs x V' rq rv f rnd A C ans
            (preV x rv rnd (qOf rq rnd ans) sk (χ i) y) := by
  induction f with
  | zero => intros; simp [Tc, Gs]
  | succ f ih =>
    intro rnd h0 A C ans sk hsk κ _ B χ hB
    have hq := q_len rq hS (x := x) rnd ans
    set q := qOf rq rnd ans with hqd
    set B' : κ → AI x S nrv → Bool := fun i => setL (inE x S nrv rnd) (msgS rnd u q sk) (B i)
      with hB'
    have off : ∀ (i : κ) (j : AI x S nrv), (∀ k, j ≠ aQ rnd k) → (∀ k, j ≠ aK rnd k) →
        (∀ k, j ≠ aV k) → B' i j = B i j := fun i j h1 h2 h3 =>
      setL_off _ _ _ _ (notMem_inE rnd j h3 h1 h2)
    have hc : ∀ i, Clean (B' i) := fun i =>
      ⟨fun k => (off i _ (by simp [aS, aQ]) (by simp [aS, aK]) (by simp [aS, aV])).trans
        ((hB.clean i).1 k),
        fun k => (off i _ (by simp [aT, aQ]) (by simp [aT, aK]) (by simp [aT, aV])).trans
          ((hB.clean i).2 k)⟩
    have hf : ∀ i, Fresh (B' i) rnd := by
      intro i
      have fi := hB.fresh i rnd le_rfl
      exact ⟨(off i _ (by simp [aF, aQ]) (by simp [aF, aK]) (by simp [aF, aV])).trans fi.f1,
        (off i _ (by simp [aF, aQ]) (by simp [aF, aK]) (by simp [aF, aV])).trans fi.f2,
        fun p => (off i _ (by simp [aJ, aQ]) (by simp [aJ, aK]) (by simp [aJ, aV])).trans (fi.j p),
        fun p => (off i _ (by simp [aH, aQ]) (by simp [aH, aK]) (by simp [aH, aV])).trans (fi.h p)⟩
    have he : ∀ i, B' i (aF rnd 0) = decide ((rnd : ℕ) = 0) := by
      intro i
      rw [off i _ (by simp [aF, aQ]) (by simp [aF, aK]) (by simp [aF, aV]),
        hB.flags i rnd le_rfl 0 h0, decide_eq_false h0]
    have mV : ∀ k : Fin nrv, (aV k : AI x S nrv) ∉ inE x S nrv rnd := by
      intro k
      unfold inE
      rw [if_neg h0, List.nil_append]
      simp [aV, aQ, aK]
    have hr : ∀ i, rvA N (B' i) = rv := by
      intro i
      unfold rvA
      rw [← hrv]
      refine congrArg N.rvOf (funext fun k => ?_)
      exact (setL_off _ _ _ _ (mV k)).trans (hB.coins h0 i k)
    have hQ : ∀ i (k : Fin (x.V.qLen x.lam rnd)), B' i (aQ rnd k) = q.getD k false := fun i k =>
      load_q rnd u q sk _ hu hq hsk (hB.q i rnd le_rfl) k
    have hK : ∀ i (k : Fin (x.E.skLen x.lam)), B' i (aK rnd k) = sk.getD k false := fun i k =>
      load_k rnd u q sk _ hu hq hsk (hB.k i rnd le_rfl) k
    have round : ∀ (a : Qubits (x.rLen rnd)) (c : Qubits (x.B.outLen rnd)),
        outcomeProj (outW1 x S nrv rnd) (ostr rnd (decide ((rnd : ℕ) = 0)) a c) *ᵥ
          ((step1 N hS hl rnd).op (msgS rnd u q sk) *ᵥ ∑ i, V1 (B i) (χ i))
        = ∑ i : κ × x.RE × Qubits (x.eLen rnd), V1 (nextA u q sk rnd B a i)
            (Kop x rv rnd a i.2.2 c (preV x rv rnd q sk (χ i.1) i.2.1)) := by
      intro a c
      have e1 : (step1 N hS hl rnd).op (msgS rnd u q sk) *ᵥ ∑ i, V1 (B i) (χ i)
          = Circuit.unitary (bodyC N hS hl rnd) *ᵥ ∑ i, V1 (B' i) (χ i) := by
        unfold step1 RoundStep.op
        simp only [circ1, if_neg h0]
        rw [← Matrix.mulVec_mulVec]
        unfold inW1
        rw [load_fam (l := rnd)]
      rw [e1]
      exact round_body N hS hl rv rnd hq hsk B' χ _ hc hf he hr hQ hK a c
    have sum_swap : ∀ (g : Qubits (x.rLen rnd) → Qubits (x.eLen rnd) → Qubits (x.B.outLen rnd) →
        κ → x.RE → ℝ), (∑ a, ∑ c, ∑ i : κ × x.RE × Qubits (x.eLen rnd), g a i.2.2 c i.1 i.2.1)
          = ∑ i : κ, ∑ y : x.RE, ∑ a, ∑ b, ∑ c, g a b c i y := by
      intro g
      have split : ∀ h : κ × x.RE × Qubits (x.eLen rnd) → ℝ,
          ∑ i, h i = ∑ i, ∑ y, ∑ b, h (i, y, b) := fun h => by
        rw [Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun i _ => Fintype.sum_prod_type _
      simp only [split]
      calc (∑ a, ∑ c, ∑ i, ∑ y, ∑ b, g a b c i y)
          = ∑ a, ∑ i, ∑ c, ∑ y, ∑ b, g a b c i y :=
            Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = ∑ i, ∑ a, ∑ c, ∑ y, ∑ b, g a b c i y := Finset.sum_comm
        _ = ∑ i, ∑ a, ∑ y, ∑ c, ∑ b, g a b c i y :=
            Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = ∑ i, ∑ y, ∑ a, ∑ c, ∑ b, g a b c i y :=
            Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ i, ∑ y, ∑ a, ∑ b, ∑ c, g a b c i y :=
            Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun y _ =>
              Finset.sum_congr rfl fun a _ => Finset.sum_comm
    rw [Tc]
    simp only [← hqd, round, Gs]
    split_ifs with h
    · have step : ∀ (a : Qubits (x.rLen rnd)) (c : Qubits (x.B.outLen rnd)),
          Tc N hS hl rq V' u f ⟨(rnd : ℕ) + 1, h⟩ (Function.update A rnd a)
            (Function.update C rnd c) (ans ++ [ansOf x x.lam (toBits a) (toBits c)])
            (x.skOf (toBits a))
            (∑ i : κ × x.RE × Qubits (x.eLen rnd), V1 (nextA u q sk rnd B a i)
              (Kop x rv rnd a i.2.2 c (preV x rv rnd q sk (χ i.1) i.2.1)))
          = ∑ i : κ × x.RE × Qubits (x.eLen rnd), ∑ y : x.RE,
              Gs x V' rq rv f ⟨(rnd : ℕ) + 1, h⟩ (Function.update A rnd a)
                (Function.update C rnd c) (ans ++ [ansOf x x.lam (toBits a) (toBits c)])
                (preV x rv ⟨(rnd : ℕ) + 1, h⟩
                  (qOf rq ((rnd : ℕ) + 1) (ans ++ [ansOf x x.lam (toBits a) (toBits c)]))
                  (x.skOf (toBits a))
                  (Kop x rv rnd a i.2.2 c (preV x rv rnd q sk (χ i.1) i.2.1)) y) := by
        intro a c
        exact ih ⟨(rnd : ℕ) + 1, h⟩ (Nat.succ_ne_zero _) _ _ _ _ (sk_len hS _) _ _ _
          (next_inv hB hu hq hsk a)
      simp only [step]
      rw [sum_swap (fun a b c i y => ∑ y' : x.RE,
        Gs x V' rq rv f ⟨(rnd : ℕ) + 1, h⟩ (Function.update A rnd a)
          (Function.update C rnd c) (ans ++ [ansOf x x.lam (toBits a) (toBits c)])
          (preV x rv ⟨(rnd : ℕ) + 1, h⟩
            (qOf rq ((rnd : ℕ) + 1) (ans ++ [ansOf x x.lam (toBits a) (toBits c)]))
            (x.skOf (toBits a)) (Kop x rv rnd a b c (preV x rv rnd q sk (χ i) y)) y'))]
      rfl
    · have nn : ∀ (a : Qubits (x.rLen rnd)) (c : Qubits (x.B.outLen rnd)),
          nsq (∑ i : κ × x.RE × Qubits (x.eLen rnd), V1 (nextA u q sk rnd B a i)
              (Kop x rv rnd a i.2.2 c (preV x rv rnd q sk (χ i.1) i.2.1)))
          = ∑ i : κ × x.RE × Qubits (x.eLen rnd),
              nsq (Kop x rv rnd a i.2.2 c (preV x rv rnd q sk (χ i.1) i.2.1)) := fun a c =>
        nsq_fam _ (next_inv hB hu hq hsk a).inj _
      simp only [nn, Finset.mul_sum]
      exact sum_swap (fun a b c i y => V' (Function.update A rnd a) (Function.update C rnd c)
        * nsq (Kop x rv rnd a b c (preV x rv rnd q sk (χ i) y)))

/-! ### The first round -/

noncomputable def psiB (x : RedCtx) : x.Tp → ℂ :=
  fun t => if t.1.2 = reZ x ∧ t.2 = 0 then x.B.init t.1.1 else 0

/-- The initial state of one attempt. -/
noncomputable def init1 (x : RedCtx) (S nrv : ℕ) : Qubits (n1 x S nrv) → ℂ :=
  V1 (fun _ => false) (psiB x)

lemma nsq_init (hS : x.Standing c0) : nsq (init1 x S nrv) = 1 := by
  have e : nsq (init1 x S nrv) = nsq (psiB x) := by
    have := nsq_fam (x := x) (S := S) (nrv := nrv) (fun _ : Unit => fun _ => false)
      (fun _ _ _ => rfl) (fun _ => psiB x)
    simpa [init1] using this
  have hv : ‖x.B.init‖ = 1 := hS.valid.1
  have hv2 : ∑ w : x.Wq, ‖x.B.init w‖ ^ 2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq, hv, one_pow]
  rw [e, ← hv2]
  unfold nsq psiB
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_eq_single (reZ x)]
  · rw [Finset.sum_eq_single 0]
    · simp
    · intro o _ ho
      simp [ho]
    · simp
  · intro re _ h
    simp [h]
  · simp

/-- The first message loaded. -/
noncomputable def a1 (x : RedCtx) (S nrv : ℕ) (r0 : Fin x.m) (u q sk : Bits) : AI x S nrv → Bool :=
  setL (inE x S nrv r0) (msgS r0 u q sk) (fun _ => false)

/-- The state of the first round before the body. -/
lemma first_pre (r0 : Fin x.m) (h0 : (r0 : ℕ) = 0) (u q : Bits) (hu : u.length = nrv)
    (hq : q.length = x.V.qLen x.lam r0)
    (hrv : N.rvOf (fun k => u.getD k false) = rv) :
    let a := a1 x S nrv r0 u q (zeros (x.E.skLen x.lam))
    (step1 N hS hl r0).op (msgS r0 u q (zeros (x.E.skLen x.lam))) *ᵥ init1 x S nrv
      = Circuit.unitary (bodyC N hS hl r0) *ᵥ
        (V1 (Function.update a (aF r0 0) true) (x.lift (x.piAcc rv r0) *ᵥ psi0 x r0)
          + V1 a (x.lift (1 - x.piAcc rv r0) *ᵥ psi0 x r0)) := by
  intro a
  have hz : (zeros (x.E.skLen x.lam)).length = x.E.skLen x.lam := by simp [zeros]
  have hc : Clean a := by
    constructor <;> intro k
    · exact setL_off _ _ _ _ (notMem_inE r0 _ (by simp [aS, aV]) (by simp [aS, aQ])
        (by simp [aS, aK]))
    · exact setL_off _ _ _ _ (notMem_inE r0 _ (by simp [aT, aV]) (by simp [aT, aQ])
        (by simp [aT, aK]))
  have hr : rvA N a = rv := by
    unfold rvA
    rw [← hrv]
    exact congrArg N.rvOf (funext fun k => load_v r0 u q _ _ hu hq hz h0 (fun _ => rfl) k)
  have hF : a (aF r0 0) = false :=
    setL_off _ _ _ _ (notMem_inE r0 _ (by simp [aF, aV]) (by simp [aF, aQ]) (by simp [aF, aK]))
  have hprev : prevA a r0 = zeros (x.E.skLen x.lam) := by
    unfold prevA
    refine List.ext_getElem (by simp [zeros]) fun k h1 h2 => ?_
    have hk : k < x.E.skLen x.lam := by simpa using h1
    rw [List.getElem_ofFn]
    refine (load_k r0 u q _ (fun _ => false) hu hq hz (fun _ => rfl) ⟨k, hk⟩).trans ?_
    rw [List.getD_eq_getElem _ _ h2]
  have h := (Classical.choose_spec (Classical.choose_spec (body_circ N hS hl r0)))
  have hu' := Classical.choose_spec (Classical.choose_spec h.2.2.2.1)
  obtain ⟨M, hM, hv⟩ := h.2.2.1 a hc
  have hcd : Rz a (cdC N hS hl r0) (x.lift (wOf M)) := hM a hc rfl
  have hphi : phiA a r0 true = x.encZero r0 [] := by
    unfold phiA RedCtx.encZero
    rw [hprev]
    unfold RedCtx.encState
    refine congrArg (WithLp.toLp 2) (funext fun p => ?_)
    refine if_congr (and_congr Iff.rfl ?_) rfl rfl
    refine forall_congr' fun l => forall_congr' fun hle => ?_
    have : x.msgAt r0 (headA a r0 true) (zeros (x.E.skLen x.lam)) p.1 l
        = x.msgAt r0 (zeros (x.V.qLen x.lam r0)) [] p.1 l := by
      unfold RedCtx.msgAt
      by_cases e : l = r0
      · subst e
        simp [h0, hatMessage, headA]
      · simp only [if_neg e]
    rw [this]
  have e1 : x.lift (wOf M) *ᵥ psiB x = psi0 x r0 := by
    funext t
    rw [lift_wOf]
    have e : (fun re => psiB x ((t.1.1, re), t.2))
        = (if t.2 = 0 then x.B.init t.1.1 else 0) • delta0 x := by
      funext re
      unfold psiB delta0
      by_cases h1 : re = reZ x <;> by_cases h2 : t.2 = 0 <;> simp [h1, h2]
    rw [e, Matrix.mulVec_smul, Pi.smul_apply, hv, hphi, smul_eq_mul]
    unfold psi0
    split_ifs <;> simp
  have hU : ∀ a', Same a a' → Rz a' (uC0 N hS hl r0) (x.lift (x.uChain rv r0)) := by
    intro a' hs
    have := hu'.2.2.1 a' (hs.clean hc)
    rwa [hs.rv N, hr] at this
  have hs' : Same a (Function.update a (aF r0 0) true) := same_update _ _ _ _
  have hrec := rec_circ (uC0 N hS hl r0) (aF0C N hS hl r0) _ (fun s => test x (rvA N a) s.1) a
    (aF r0 0) hF (hU a (Same.refl a)) (hU _ hs') (hu'.2.2.2 a hc.1) (psi0 x r0)
  have e2 : projOf (x.uChain rv r0) (fun s => test x (rvA N a) s.1) = x.piAcc rv r0 := by
    rw [hr]
    unfold projOf RedCtx.piAcc RedCtx.piVer test
    simp only [decide_eq_true_eq]
    try rfl
  rw [e2] at hrec
  unfold step1 RoundStep.op
  simp only [circ1, if_pos h0]
  rw [← Matrix.mulVec_mulVec]
  unfold inW1 init1
  rw [load_V1, unitary_append (n := n1 x S nrv), ← Matrix.mulVec_mulVec,
    unitary_append (n := n1 x S nrv), ← Matrix.mulVec_mulVec]
  change Circuit.unitary (bodyC N hS hl r0) *ᵥ (Circuit.unitary
    (uC0 N hS hl r0 ++ aF0C N hS hl r0 ++ cinv (uC0 N hS hl r0)) *ᵥ
      (Circuit.unitary (cdC N hS hl r0) *ᵥ V1 a (psiB x))) = _
  rw [hcd, e1, hrec]

end TightPQRepetition.Main.Dev.T51Q
end

section
set_option autoImplicit false

/-! Algorithm 1: the first round of one attempt. -/

namespace TightPQRepetition.Main.Dev.T51Q

open QAlgorithms Matrix TightPQRepetition.Main TightPQRepetition.Main.Dev.Circ
  TightPQRepetition.Main.Dev.Rev TightPQRepetition.Main.Dev.Prob
open TightPQRepetition.Main.Dev.L54 (cinv unitary_cinv length_cinv test unitary_star_mul)
open scoped ComplexConjugate Classical

variable {x : RedCtx} {S nrv : ℕ} (N : Nets x S nrv)
variable {c0 : ℝ} (hS : x.Standing c0) (hl : 1 ≤ x.lam)

lemma nsq_eq_norm {α : Type} [Fintype α] (v : α → ℂ) :
    nsq v = ‖(WithLp.toLp 2 v : EuclideanSpace ℂ α)‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  rfl

lemma nsq_mulVec {α : Type} [Fintype α] [DecidableEq α] (U : Matrix α α ℂ)
    (hU : U ∈ Matrix.unitaryGroup α ℂ) (v : α → ℂ) : nsq (U *ᵥ v) = nsq v := by
  rw [nsq_eq_norm, nsq_eq_norm]
  have := norm_act_unitary hU (WithLp.toLp 2 v)
  exact congrArg (· ^ 2) this

/-- A round does not change the first flag. -/
lemma alpha_f0 (a : AI x S nrv → Bool) (l l' : Fin x.m) (f1 : Bool) (y : x.RE) (f2 : Bool)
    (p : Qubits (x.rLen l) × Qubits (x.eLen l)) : alpha a l f1 y f2 p (aF l' 0) = a (aF l' 0) :=
  alpha_off _ _ _ _ _ _ _ (by simp [aF]) (by simp [aF]) (by simp [aF, aJ]) (by simp [aF, aH])

/-- Projecting on the value of one wire. -/
lemma single_proj (j : Fin (n1 x S nrv)) (b : Bool) (v : Qubits (n1 x S nrv) → ℂ)
    (y : Qubits (n1 x S nrv)) :
    (outcomeProj [j] [b] *ᵥ v) y = if y j = b then v y else 0 := by
  unfold outcomeProj
  rw [mulVec_diagonal]
  simp

lemma proj_f0 (l : Fin x.m) (b : Bool) (a : AI x S nrv → Bool) (χ : x.Tp → ℂ) :
    outcomeProj [iw x S nrv (.inr (aF l 0))] [b] *ᵥ V1 a χ
      = if a (aF l 0) = b then V1 a χ else 0 := by
  funext y
  obtain ⟨⟨t, a'⟩, rfl⟩ := (bas (x := x) (S := S) (nrv := nrv)).surjective y
  rw [single_proj, bas_a]
  by_cases h : a' = a
  · subst h
    split_ifs <;> rfl
  · split_ifs <;> simp [V1_bas, h]

lemma proj_body (l : Fin x.m) (b : Bool) (a : AI x S nrv → Bool) (ha : Clean a) (hf : Fresh a l)
    (χ : x.Tp → ℂ) :
    outcomeProj [iw x S nrv (.inr (aF l 0))] [b] *ᵥ
        (Circuit.unitary (bodyC N hS hl l) *ᵥ V1 a χ)
      = if a (aF l 0) = b then Circuit.unitary (bodyC N hS hl l) *ᵥ V1 a χ else 0 := by
  rw [body_run N hS hl l a ha hf]
  simp only [Matrix.mulVec_sum, proj_f0, alpha_f0]
  split_ifs
  · rfl
  · simp

lemma proj_wrong (l : Fin x.m) (e : Bool) (a : AI x S nrv → Bool) (ha : Clean a) (hf : Fresh a l)
    (he : a (aF l 0) ≠ e) (χ : x.Tp → ℂ) (r : Qubits (x.rLen l)) (c : Qubits (x.B.outLen l)) :
    outcomeProj (outW1 x S nrv l) (ostr l e r c) *ᵥ
        (Circuit.unitary (bodyC N hS hl l) *ᵥ V1 a χ) = 0 := by
  rw [body_run N hS hl l a ha hf]
  simp only [Matrix.mulVec_sum]
  refine Finset.sum_eq_zero fun f1 _ => Finset.sum_eq_zero fun y _ =>
    Finset.sum_eq_zero fun f2 _ => Finset.sum_eq_zero fun p _ => ?_
  rw [outcome_V1 l (ostr l e r c) _ _ e true true r c rfl, if_neg]
  rintro ⟨h, _⟩
  rw [alpha_f0] at h
  exact he h

lemma enc_prev0 (r0 : Fin x.m) (h0 : (r0 : ℕ) = 0) (q p p' : Bits) :
    x.encState r0 q p = x.encState r0 q p' := by
  unfold RedCtx.encState
  refine congrArg (WithLp.toLp 2) (funext fun s => ?_)
  refine if_congr (and_congr Iff.rfl ?_) rfl rfl
  refine forall_congr' fun l => forall_congr' fun _ => ?_
  have : x.msgAt r0 q p s.1 l = x.msgAt r0 q p' s.1 l := by
    unfold RedCtx.msgAt
    by_cases e : l = r0
    · subst e
      simp [h0, hatMessage]
    · simp only [if_neg e]
  rw [this]

lemma preV_prev0 (rv : x.RVer) (r0 : Fin x.m) (h0 : (r0 : ℕ) = 0) (q p p' : Bits) (χ : x.Tp → ℂ)
    (y : x.RE) : preV x rv r0 q p χ y = preV x rv r0 q p' χ y := by
  unfold preV RedCtx.encZero
  rw [enc_prev0 r0 h0 q p p', enc_prev0 r0 h0 _ p p']

variable (rq : Qubits (x.V.coins x.lam)) (V' : x.Rr → x.Zs → ℝ) (rv : x.RVer)

section First

variable (r0 : Fin x.m) (h0 : (r0 : ℕ) = 0) (u : Bits) (hu : u.length = nrv)
  (hrv : N.rvOf (fun k => u.getD k false) = rv)

include h0 hu in
/-- The auxiliary bits after the first message. -/
lemma a1_facts (q : Bits) (hq : q.length = x.V.qLen x.lam r0) :
    let a := a1 x S nrv r0 u q (zeros (x.E.skLen x.lam))
    Clean a ∧ Fresh a r0 ∧ a (aF r0 0) = false := by
  intro a
  have off : ∀ i : AI x S nrv, (∀ k, i ≠ aV k) → (∀ k, i ≠ aQ r0 k) → (∀ k, i ≠ aK r0 k) →
      a i = false := fun i h1 h2 h3 => setL_off _ _ _ _ (notMem_inE r0 i h1 h2 h3)
  refine ⟨⟨fun k => off _ (by simp [aS, aV]) (by simp [aS, aQ]) (by simp [aS, aK]),
    fun k => off _ (by simp [aT, aV]) (by simp [aT, aQ]) (by simp [aT, aK])⟩,
    ⟨off _ (by simp [aF, aV]) (by simp [aF, aQ]) (by simp [aF, aK]),
    off _ (by simp [aF, aV]) (by simp [aF, aQ]) (by simp [aF, aK]),
    fun p => off _ (by simp [aJ, aV]) (by simp [aJ, aQ]) (by simp [aJ, aK]),
    fun p => off _ (by simp [aH, aV]) (by simp [aH, aQ]) (by simp [aH, aK])⟩,
    off _ (by simp [aF, aV]) (by simp [aF, aQ]) (by simp [aF, aK])⟩

include h0 hu hrv in
/-- The weight of a failed first test. -/
lemma fail_run (q : Bits) (hq : q.length = x.V.qLen x.lam r0) :
    nsq (outcomeProj [iw x S nrv (.inr (aF r0 0))] [false] *ᵥ
        ((step1 N hS hl r0).op (msgS r0 u q (zeros (x.E.skLen x.lam))) *ᵥ init1 x S nrv))
      = wFail x r0 rv := by
  rw [first_pre N hS hl rv r0 h0 u q hu hq hrv]
  obtain ⟨hc, hf, hF⟩ := a1_facts r0 h0 u hu q hq (S := S) (nrv := nrv)
  set a := a1 x S nrv r0 u q (zeros (x.E.skLen x.lam)) with ha
  set a' := Function.update a (aF r0 0) true with ha'
  have hc' : Clean a' := (same_update a r0 0 true).clean hc
  have hf' : Fresh a' r0 := by
    have off : ∀ i : AI x S nrv, i ≠ aF r0 0 → a' i = a i := fun i h =>
      Function.update_of_ne h _ _
    exact ⟨(off _ (by simp [aF])).trans hf.f1, (off _ (by simp [aF])).trans hf.f2,
      fun p => (off _ (by simp [aF, aJ])).trans (hf.j p),
      fun p => (off _ (by simp [aF, aH])).trans (hf.h p)⟩
  have hF' : a' (aF r0 0) = true := Function.update_self _ _ _
  rw [Matrix.mulVec_add, Matrix.mulVec_add, proj_body N hS hl r0 false a' hc' hf',
    proj_body N hS hl r0 false a hc hf, hF', hF, if_neg (by decide), if_pos rfl, zero_add,
    nsq_mulVec _ (circuit_unitary _)]
  have := nsq_fam (x := x) (S := S) (nrv := nrv) (fun _ : Unit => a) (fun _ _ _ => rfl)
    (fun _ => x.lift (1 - x.piAcc rv r0) *ᵥ psi0 x r0)
  simpa [wFail] using this

set_option maxHeartbeats 1000000 in
include h0 hu hrv in
/-- The success weight of one attempt. -/
lemma first_run :
    Tc N hS hl rq V' u x.m r0 (fun _ _ => false) (fun _ _ => false) [] (zeros (x.E.skLen x.lam))
        (init1 x S nrv)
      = wSucc x V' r0 rq rv := by
  set sk := zeros (x.E.skLen x.lam) with hsk0
  set q := qOf rq r0 [] with hqd
  have hq := q_len rq hS (x := x) r0 []
  rw [← hqd] at hq
  have hsk : sk.length = x.E.skLen x.lam := by simp [sk, zeros]
  obtain ⟨hc, hf, hF⟩ := a1_facts r0 h0 u hu q hq (S := S) (nrv := nrv)
  set a := a1 x S nrv r0 u q sk with ha
  set a' := Function.update a (aF r0 0) true with ha'
  set A : Unit → AI x S nrv → Bool :=
    fun _ => Function.update (fun _ => false) (aF r0 0) true with hA
  set B : Unit → AI x S nrv → Bool := fun i => setL (inE x S nrv r0) (msgS r0 u q sk) (A i) with hB
  have mF : (aF r0 0 : AI x S nrv) ∉ inE x S nrv r0 :=
    notMem_inE r0 _ (by simp [aF, aV]) (by simp [aF, aQ]) (by simp [aF, aK])
  have hBa : ∀ i, B i = a' := by
    intro i
    funext j
    by_cases h : j = aF r0 0
    · subst h
      rw [ha', Function.update_self]
      simp only [hB, hA]
      rw [setL_off _ _ _ _ mF, Function.update_self]
    · rw [ha', Function.update_of_ne h]
      simp only [hB, hA, ha, a1, setL, Function.update_of_ne h]
  have offA : ∀ (i : Unit) (j : AI x S nrv), j ≠ aF r0 0 → A i j = false := fun i j h =>
    Function.update_of_ne h _ _
  have inv : Inv u r0 A := by
    refine ⟨fun _ _ _ => rfl, fun i => ⟨fun k => offA i _ (by simp [aS, aF]),
      fun k => offA i _ (by simp [aT, aF])⟩, fun h => absurd h0 h,
      fun _ i k => offA i _ (by simp [aV, aF]), fun i l' _ j h => offA i _ ?_,
      fun i l' _ => ⟨offA i _ (by simp [aF]), offA i _ (by simp [aF]),
        fun p => offA i _ (by simp [aF, aJ]), fun p => offA i _ (by simp [aF, aH])⟩,
      fun i l' _ k => offA i _ (by simp [aQ, aF]), fun i l' _ k => offA i _ (by simp [aK, aF])⟩
    intro e
    simp only [aF, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at e
    exact h (e.1 ▸ h0)
  have hca' : Clean a' := (same_update a r0 0 true).clean hc
  have off' : ∀ i : AI x S nrv, i ≠ aF r0 0 → a' i = a i := fun i h => Function.update_of_ne h _ _
  have hf' : Fresh a' r0 :=
    ⟨(off' _ (by simp [aF])).trans hf.f1, (off' _ (by simp [aF])).trans hf.f2,
      fun p => (off' _ (by simp [aF, aJ])).trans (hf.j p),
      fun p => (off' _ (by simp [aF, aH])).trans (hf.h p)⟩
  have hr : rvA N a' = rv := by
    unfold rvA
    rw [← hrv]
    refine congrArg N.rvOf (funext fun k => ?_)
    rw [off' _ (by simp [aV, aF])]
    exact load_v r0 u q sk (fun _ => false) hu hq hsk h0 (fun _ => rfl) k
  set χ0 : Unit → x.Tp → ℂ := fun _ => x.lift (x.piAcc rv r0) *ᵥ psi0 x r0 with hχ0
  have round : ∀ (r : Qubits (x.rLen r0)) (c : Qubits (x.B.outLen r0)),
      outcomeProj (outW1 x S nrv r0) (ostr r0 (decide ((r0 : ℕ) = 0)) r c) *ᵥ
        ((step1 N hS hl r0).op (msgS r0 u q sk) *ᵥ init1 x S nrv)
      = ∑ i : Unit × x.RE × Qubits (x.eLen r0), V1 (nextA u q sk r0 A r i)
          (Kop x rv r0 r i.2.2 c (preV x rv r0 q sk (χ0 i.1) i.2.1)) := by
    intro r c
    rw [first_pre N hS hl rv r0 h0 u q hu hq hrv]
    change outcomeProj (outW1 x S nrv r0) (ostr r0 (decide ((r0 : ℕ) = 0)) r c) *ᵥ
      (Circuit.unitary (bodyC N hS hl r0) *ᵥ
        (V1 a' (x.lift (x.piAcc rv r0) *ᵥ psi0 x r0)
          + V1 a (x.lift (1 - x.piAcc rv r0) *ᵥ psi0 x r0))) = _
    rw [decide_eq_true h0, Matrix.mulVec_add, Matrix.mulVec_add,
      proj_wrong N hS hl r0 true a hc hf (by rw [hF]; decide), add_zero]
    have e : V1 a' (x.lift (x.piAcc rv r0) *ᵥ psi0 x r0)
        = ∑ i : Unit, V1 (B i) (χ0 i) := by
      rw [Fintype.sum_unique, hBa default]
    rw [e]
    have := round_body N hS hl rv r0 hq hsk B χ0 true (fun i => hBa i ▸ hca')
      (fun i => hBa i ▸ hf') (fun i => by rw [hBa i]; exact Function.update_self _ _ _)
      (fun i => by rw [hBa i]; exact hr)
      (fun i k => by
        rw [hBa i, off' _ (by simp [aQ, aF])]
        exact load_q r0 u q sk (fun _ => false) hu hq hsk (fun _ => rfl) k)
      (fun i k => by
        rw [hBa i, off' _ (by simp [aK, aF])]
        exact load_k r0 u q sk (fun _ => false) hu hq hsk (fun _ => rfl) k) r c
    exact this
  have sum_swap : ∀ (g : Qubits (x.rLen r0) → Qubits (x.eLen r0) → Qubits (x.B.outLen r0) →
      x.RE → ℝ), (∑ a, ∑ c, ∑ i : Unit × x.RE × Qubits (x.eLen r0), g a i.2.2 c i.2.1)
        = ∑ y : x.RE, ∑ a, ∑ b, ∑ c, g a b c y := by
    intro g
    have split : ∀ h : Unit × x.RE × Qubits (x.eLen r0) → ℝ,
        ∑ i, h i = ∑ y, ∑ b, h ((), y, b) := fun h => by
      rw [Fintype.sum_prod_type, Fintype.sum_unique]
      exact Fintype.sum_prod_type _
    simp only [split]
    calc (∑ a, ∑ c, ∑ y, ∑ b, g a b c y)
        = ∑ a, ∑ y, ∑ c, ∑ b, g a b c y := Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ y, ∑ a, ∑ c, ∑ b, g a b c y := Finset.sum_comm
      _ = ∑ y, ∑ a, ∑ b, ∑ c, g a b c y :=
          Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
  have W : wSucc x V' r0 rq rv
      = ∑ y : x.RE, Gs x V' rq rv x.m r0 (fun _ _ => false) (fun _ _ => false) []
          (preV x rv r0 q sk (χ0 ()) y) := by
    unfold wSucc
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [preV_prev0 rv r0 h0 _ sk []]
    rfl
  rw [W]
  obtain ⟨f, hm⟩ : ∃ f, x.m = f + 1 := ⟨x.m - 1, by have := hS.rounds; omega⟩
  have key : ∀ g, g = f + 1 → Tc N hS hl rq V' u g r0 (fun _ _ => false) (fun _ _ => false) []
        sk (init1 x S nrv)
      = ∑ y : x.RE, Gs x V' rq rv g r0 (fun _ _ => false) (fun _ _ => false) []
          (preV x rv r0 q sk (χ0 ()) y) := by
    rintro g rfl
    rw [Tc]
    simp only [← hqd, round, Gs]
    split_ifs with h
    · have step : ∀ (r : Qubits (x.rLen r0)) (c : Qubits (x.B.outLen r0)),
          Tc N hS hl rq V' u f ⟨(r0 : ℕ) + 1, h⟩ (Function.update (fun _ _ => false) r0 r)
            (Function.update (fun _ _ => false) r0 c) ([] ++ [ansOf x x.lam (toBits r) (toBits c)])
            (x.skOf (toBits r))
            (∑ i : Unit × x.RE × Qubits (x.eLen r0), V1 (nextA u q sk r0 A r i)
              (Kop x rv r0 r i.2.2 c (preV x rv r0 q sk (χ0 i.1) i.2.1)))
          = ∑ i : Unit × x.RE × Qubits (x.eLen r0), ∑ y : x.RE,
              Gs x V' rq rv f ⟨(r0 : ℕ) + 1, h⟩ (Function.update (fun _ _ => false) r0 r)
                (Function.update (fun _ _ => false) r0 c)
                ([] ++ [ansOf x x.lam (toBits r) (toBits c)])
                (preV x rv ⟨(r0 : ℕ) + 1, h⟩
                  (qOf rq ((r0 : ℕ) + 1) ([] ++ [ansOf x x.lam (toBits r) (toBits c)]))
                  (x.skOf (toBits r))
                  (Kop x rv r0 r i.2.2 c (preV x rv r0 q sk (χ0 i.1) i.2.1)) y) := by
        intro r c
        exact Tc_Gs N hS hl rv rq V' u hu hrv f ⟨(r0 : ℕ) + 1, h⟩ (Nat.succ_ne_zero _) _ _ _ _
          (sk_len hS _) _ _ _ (next_inv inv hu hq hsk r)
      simp only [step]
      rw [sum_swap (fun r b c y => ∑ y' : x.RE,
        Gs x V' rq rv f ⟨(r0 : ℕ) + 1, h⟩ (Function.update (fun _ _ => false) r0 r)
          (Function.update (fun _ _ => false) r0 c) ([] ++ [ansOf x x.lam (toBits r) (toBits c)])
          (preV x rv ⟨(r0 : ℕ) + 1, h⟩
            (qOf rq ((r0 : ℕ) + 1) ([] ++ [ansOf x x.lam (toBits r) (toBits c)]))
            (x.skOf (toBits r)) (Kop x rv r0 r b c (preV x rv r0 q sk (χ0 ()) y)) y'))]
      rfl
    · have nn : ∀ (r : Qubits (x.rLen r0)) (c : Qubits (x.B.outLen r0)),
          nsq (∑ i : Unit × x.RE × Qubits (x.eLen r0), V1 (nextA u q sk r0 A r i)
              (Kop x rv r0 r i.2.2 c (preV x rv r0 q sk (χ0 i.1) i.2.1)))
          = ∑ i : Unit × x.RE × Qubits (x.eLen r0),
              nsq (Kop x rv r0 r i.2.2 c (preV x rv r0 q sk (χ0 i.1) i.2.1)) := fun r c =>
        nsq_fam _ (next_inv inv hu hq hsk r).inj _
      simp only [nn, Finset.mul_sum]
      exact sum_swap (fun r b c y => V' (Function.update (fun _ _ => false) r0 r)
        (Function.update (fun _ _ => false) r0 c)
        * nsq (Kop x rv r0 r b c (preV x rv r0 q sk (χ0 ()) y)))
  exact key x.m hm

end First

end TightPQRepetition.Main.Dev.T51Q
end

section
set_option autoImplicit false

/-! Claim 5.4.1: the hybrid argument. -/

namespace TightPQRepetition.Main.Dev.C541

open QAlgorithms TightPQRepetition.Main TightPQRepetition.Main.Dev.Circ
  TightPQRepetition.Main.Dev.Rev

/-! ## `unpack` -/

lemma pack_two (u v : Bits) : pack [u, v] = packOne u ++ packOne v := by simp [pack]

lemma length_pack_two (u v : Bits) : (pack [u, v]).length = 2 * u.length + 2 * v.length + 2 := by
  rw [pack_two, List.length_append, length_packOne, length_packOne]; omega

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

lemma avgCoins_append (a b : ℕ) (f : Bits → ℝ) :
    avgCoins (a + b) f = avgCoins a (fun u => avgCoins b (fun v => f (u ++ v))) := by
  unfold avgCoins
  rw [← Finset.mul_sum, ← mul_assoc, ← mul_inv, ← pow_add, ← Fintype.sum_prod_type']
  congr 1
  refine (Fintype.sum_equiv (Fin.appendEquiv a b) _ _ (fun p => ?_)).symm
  simp [toBits, Fin.appendEquiv, List.ofFn_fin_append]

/-! ## Slices -/

/-! ## Blocks -/

section
variable (E : EncScheme) (V : Verifier) (lam : ℕ)

/-! ## The hybrids -/

end

/-! ## The reduction test -/

/-! ## Negligibility -/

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

/-! ## The run of the power -/

section Run

variable (S : Strategy) (V : Verifier) (k t : ℕ → ℕ) (lam K : ℕ)

end Run

/-! ## Independence -/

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

lemma acceptProb_nonneg (S : Strategy) (V : Verifier) (lam : ℕ) : 0 ≤ S.acceptProb V lam := by
  rw [accept_eq_sum]
  unfold avgCoins
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun r _ => ?_)
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun u _ => ?_)
  refine Finset.sum_nonneg fun f _ => ?_
  split_ifs
  · positivity
  · rfl

end TightPQRepetition.Main.Dev.L35
end

section
set_option autoImplicit false

/-! Algorithm 1: the prover running all `N` attempts side by side, and its success. -/

namespace TightPQRepetition.Main.Dev.T51Q

open QAlgorithms Matrix TightPQRepetition.Main TightPQRepetition.Main.Dev.Circ
  TightPQRepetition.Main.Dev.Rev TightPQRepetition.Main.Dev.Prob
open TightPQRepetition.Main.Dev.L35 (tens copies_tens load_tens outcome_tens splitEquiv norm_tens
  avgCoins_prod chunk part finRange_flatMap_val)
open scoped ComplexConjugate Classical

variable {x : RedCtx} {S nrv : ℕ} (N : Nets x S nrv)
variable {c0 : ℝ} (hS : x.Standing c0) (hl : 1 ≤ x.lam)

/-! ### The controller -/

/-- The number of measured wires of one copy in round `j`. -/
def lenW (x : RedCtx) (j : ℕ) : ℕ := 3 + x.rLen j + (x.B.stepAt j).outW.length

def aStr (x : RedCtx) (j : ℕ) (b : Bits) : Bits := (b.drop 3).take (x.rLen j)

def cStr (x : RedCtx) (j : ℕ) (b : Bits) : Bits := b.drop (3 + x.rLen j)

/-- The first copy whose first test accepted. -/
noncomputable def selV (x : RedCtx) (items : List Bits) : ℕ :=
  (List.range x.N).findIdx fun i => (coordCoins (lenW x 0) i (items.getD 2 [])).headD false

/-- The measured block of the selected copy in round `j`. -/
noncomputable def selBlk (x : RedCtx) (j : ℕ) (items : List Bits) : Bits :=
  coordCoins (lenW x j) (selV x items) (items.getD (2 * j + 2) [])

noncomputable def skIn (x : RedCtx) (j : ℕ) (items : List Bits) : Bits :=
  if j = 0 then zeros (x.E.skLen x.lam)
  else x.skOf (aStr x (j - 1) (selBlk x (j - 1) items))

noncomputable def toCoreF (x : RedCtx) (S nrv : ℕ) (j : ℕ) (v : Bits) : Bits :=
  if h : j < x.m then
    (List.range x.N).flatMap fun i =>
      padTo (inW1 x S nrv ⟨j, h⟩).length
        (msgS j (coordCoins nrv i ((unpack v).headD [])) ((unpack v).getD (2 * j + 1) [])
          (skIn x j (unpack v)))
  else []

noncomputable def toVerifierF (x : RedCtx) (j : ℕ) (v : Bits) : Bits :=
  if j < x.m then
    x.E.dec x.lam (x.skOf (aStr x j (selBlk x j (unpack v))))
      (coordMsg 0 (cStr x j (selBlk x j (unpack v))))
  else []

/-- The prover. -/
noncomputable def Aof : Strategy where
  n := x.N * n1 x S nrv
  init := WithLp.toLp 2 (tens (fun _ : Fin x.N => init1 x S nrv))
  steps := List.ofFn fun l : Fin x.m => RoundStep.power x.N (step1 N hS hl l)
  tape := x.N * nrv
  toCore := toCoreF x S nrv
  toVerifier := toVerifierF x

lemma stepAt_A (l : Fin x.m) :
    (Aof N hS hl).stepAt l = RoundStep.power x.N (step1 N hS hl l) := by
  unfold Strategy.stepAt Aof
  rw [List.getD_eq_getElem _ _ (by simp)]
  simp

lemma length_outW1 (l : Fin x.m) : (outW1 x S nrv l).length = lenW x l := by
  unfold outW1 outE lenW
  simp
  ring

lemma outLen_A (l : Fin x.m) : (Aof N hS hl).outLen l = x.N * lenW x l := by
  unfold Strategy.outLen
  rw [stepAt_A, ← length_outW1 (S := S) (nrv := nrv)]
  show ((List.finRange x.N).flatMap fun i => (outW1 x S nrv l).map (copyWire i)).length = _
  simp [List.length_flatMap]

/-! ### Sums over outcome sequences as nested sums -/

section Peel

variable {σ : Type} (step : σ → Bits → σ) (F : σ → ℝ)

def Rsum : List ℕ → σ → ℝ
  | [], s => F s
  | n :: rest, s => ∑ o : Qubits n, Rsum rest (step s (toBits o))

lemma sum_peel (m : ℕ) : ∀ (len : Fin m → ℕ) (s : σ),
    ∑ f : (j : Fin m) → Qubits (len j), F ((List.ofFn fun j => toBits (f j)).foldl step s)
      = Rsum step F (List.ofFn len) s := by
  induction m with
  | zero =>
    intro len s
    rw [Fintype.sum_unique]
    simp [Rsum]
  | succ m ih =>
    intro len s
    rw [← Equiv.sum_comp (Fin.consEquiv fun j : Fin (m + 1) => Qubits (len j)),
      Fintype.sum_prod_type, List.ofFn_succ]
    show _ = ∑ o : Qubits (len 0), Rsum step F (List.ofFn fun i => len i.succ) (step s (toBits o))
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [← ih (fun i => len i.succ) (step s (toBits o))]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [List.ofFn_succ, List.foldl_cons]
    rfl

end Peel

/-! ### The history of the selected attempt -/

def skH (x : RedCtx) (os : List Bits) : Bits :=
  if os = [] then zeros (x.E.skLen x.lam)
  else x.skOf (aStr x (os.length - 1) (os.getD (os.length - 1) []))

def ansH (x : RedCtx) (os : List Bits) : List Bits :=
  os.mapIdx fun l o => x.E.dec x.lam (x.skOf (aStr x l o)) (coordMsg 0 (cStr x l o))

variable (rq : Qubits (x.V.coins x.lam))

def qH (os : List Bits) : Bits := qOf rq os.length (ansH x os)

lemma ansH_snoc (os : List Bits) (o : Bits) :
    ansH x (os ++ [o]) = ansH x os
      ++ [x.E.dec x.lam (x.skOf (aStr x os.length o)) (coordMsg 0 (cStr x os.length o))] := by
  unfold ansH
  rw [List.mapIdx_append]
  simp

lemma skH_snoc (os : List Bits) (o : Bits) :
    skH x (os ++ [o]) = x.skOf (aStr x os.length o) := by
  unfold skH
  rw [if_neg (by simp)]
  simp

/-- The verdict of the external verifier on the transcript of the history `os`. -/
noncomputable def Pay (os : List Bits) : ℝ :=
  if x.V.verdict x.lam (toBits rq) ((List.range x.m).map fun i =>
      (x.V.query x.lam (toBits rq) i ((ansH x os).take i), (ansH x os).getD i [])) = true
  then 1 else 0

/-- The payoff on the measured coins and answers. -/
noncomputable def Vp (A : x.Rr) (C : x.Zs) : ℝ :=
  if x.V.verdict x.lam (toBits rq) ((List.range x.m).map fun i =>
      let ans := List.ofFn fun l : Fin x.m =>
        x.E.dec x.lam (x.skOf (toBits (A l))) (coordMsg 0 (toBits (C l)))
      (x.V.query x.lam (toBits rq) i (ans.take i), ans.getD i [])) = true
  then 1 else 0

/-- The weight of the successful outcomes of one attempt, as strings. The first test must
accept. -/
noncomputable def T2 (u : Bits) : ℕ → Fin x.m → List Bits → (Qubits (n1 x S nrv) → ℂ) → ℝ
  | 0, _, _, _ => 0
  | f + 1, rnd, os, v =>
    ∑ o : Qubits (lenW x rnd),
      if (rnd : ℕ) = 0 → (toBits o).headD false = true then
        (let v' := outcomeProj (outW1 x S nrv rnd) (toBits o) *ᵥ
            ((step1 N hS hl rnd).op (msgS rnd u (qH rq os) (skH x os)) *ᵥ v)
        if h : (rnd : ℕ) + 1 < x.m then T2 u f ⟨(rnd : ℕ) + 1, h⟩ (os ++ [toBits o]) v'
        else Pay rq (os ++ [toBits o]) * nsq v')
      else 0

lemma nsq_nonneg {α : Type} [Fintype α] (v : α → ℂ) : 0 ≤ nsq v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma Pay_nonneg (os : List Bits) : 0 ≤ Pay rq os := by
  unfold Pay
  split_ifs <;> norm_num

lemma T2_nonneg (u : Bits) (f : ℕ) : ∀ (rnd : Fin x.m) (os : List Bits)
    (v : Qubits (n1 x S nrv) → ℂ), 0 ≤ T2 N hS hl rq u f rnd os v := by
  induction f with
  | zero => intros; simp [T2]
  | succ f ih =>
    intro rnd os v
    rw [T2]
    refine Finset.sum_nonneg fun o _ => ?_
    split_ifs
    all_goals first
      | exact le_rfl
      | exact ih _ _ _
      | exact mul_nonneg (Pay_nonneg rq _) (nsq_nonneg _)

/-- The outcome string with accepting tests. -/
def emb (l : Fin x.m) (e : Bool) (p : Qubits (x.rLen l) × Qubits (x.B.outLen l)) :
    Qubits (lenW x l) :=
  fun k => (ostr l e p.1 p.2).getD k false

lemma length_ostr (l : Fin x.m) (e : Bool) (a : Qubits (x.rLen l)) (c : Qubits (x.B.outLen l)) :
    (ostr l e a c).length = lenW x l := by
  unfold ostr lenW toBits
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_ofFn]
  show 0 + 1 + 1 + 1 + x.rLen l + x.B.outLen l = 3 + x.rLen l + x.B.outLen l
  omega

lemma toBits_emb (l : Fin x.m) (e : Bool) (p : Qubits (x.rLen l) × Qubits (x.B.outLen l)) :
    toBits (emb l e p) = ostr l e p.1 p.2 := by
  refine List.ext_getElem (by rw [length_ostr]; simp [toBits]) fun k h1 h2 => ?_
  simp only [toBits, emb, List.getElem_ofFn]
  exact List.getD_eq_getElem _ _ h2

lemma ostr_a (l : Fin x.m) (e : Bool) (a : Qubits (x.rLen l)) (c : Qubits (x.B.outLen l)) :
    aStr x l (ostr l e a c) = toBits a ∧ cStr x l (ostr l e a c) = toBits c := by
  have h3 : ([e, true, true] : Bits).length = 3 := rfl
  have ha : (toBits a).length = x.rLen l := by simp [toBits]
  constructor
  · unfold aStr ostr
    rw [List.append_assoc, List.drop_left' h3, List.take_left' ha]
  · unfold cStr ostr
    rw [List.drop_left' (by simp [toBits]; omega)]

lemma emb_inj (l : Fin x.m) (e : Bool) : Function.Injective (emb (x := x) l e) := by
  intro p p' h
  have h' := congrArg toBits h
  rw [toBits_emb, toBits_emb] at h'
  have h1 := congrArg (aStr x l) h'
  have h2 := congrArg (cStr x l) h'
  rw [(ostr_a l e _ _).1, (ostr_a l e _ _).1] at h1
  rw [(ostr_a l e _ _).2, (ostr_a l e _ _).2] at h2
  exact Prod.ext (List.ofFn_injective h1) (List.ofFn_injective h2)

/-- The history `os` agrees with the measured coins and answers. -/
structure Agree (os : List Bits) (n : ℕ) (A : x.Rr) (C : x.Zs) : Prop where
  len : os.length = n
  a : ∀ l : Fin x.m, (l : ℕ) < n → aStr x l (os.getD l []) = toBits (A l)
  c : ∀ l : Fin x.m, (l : ℕ) < n → cStr x l (os.getD l []) = toBits (C l)

lemma agree_snoc {os : List Bits} {A : x.Rr} {C : x.Zs} (rnd : Fin x.m)
    (h : Agree os rnd A C) (e : Bool) (a : Qubits (x.rLen rnd)) (c : Qubits (x.B.outLen rnd)) :
    Agree (os ++ [ostr rnd e a c]) (rnd + 1) (Function.update A rnd a)
      (Function.update C rnd c) := by
  have key : ∀ l : Fin x.m, (l : ℕ) < (rnd : ℕ) + 1 → (l ≠ rnd ∧ (l : ℕ) < rnd ∧
      (os ++ [ostr rnd e a c]).getD l [] = os.getD l []) ∨ (l = rnd ∧
      (os ++ [ostr rnd e a c]).getD l [] = ostr rnd e a c) := by
    intro l hl'
    by_cases hlr : l = rnd
    · right
      refine ⟨hlr, ?_⟩
      rw [hlr, List.getD_append_right _ _ _ _ (le_of_eq h.len), h.len, Nat.sub_self]
      rfl
    · left
      have : (l : ℕ) < rnd := by
        have : (l : ℕ) ≠ rnd := fun e' => hlr (Fin.ext e')
        omega
      exact ⟨hlr, this, List.getD_append _ _ _ _ (by rw [h.len]; exact this)⟩
  refine ⟨by simp [h.len], fun l hl' => ?_, fun l hl' => ?_⟩
  · rcases key l hl' with ⟨ne, lt, g⟩ | ⟨rfl, g⟩
    · rw [g, Function.update_of_ne ne]
      exact h.a l lt
    · rw [g, Function.update_self]
      exact (ostr_a l e a c).1
  · rcases key l hl' with ⟨ne, lt, g⟩ | ⟨rfl, g⟩
    · rw [g, Function.update_of_ne ne]
      exact h.c l lt
    · rw [g, Function.update_self]
      exact (ostr_a l e a c).2

lemma Pay_Vp {os : List Bits} {A : x.Rr} {C : x.Zs} (h : Agree os x.m A C) :
    Pay rq os = Vp rq A C := by
  have e : ansH x os = List.ofFn fun l : Fin x.m =>
      x.E.dec x.lam (x.skOf (toBits (A l))) (coordMsg 0 (toBits (C l))) := by
    refine List.ext_getElem (by simp [ansH, h.len]) fun k h1 h2 => ?_
    have hk : k < x.m := by simpa using h2
    have hk' : k < os.length := by rw [h.len]; exact hk
    simp only [ansH, List.getElem_mapIdx, List.getElem_ofFn]
    rw [← List.getD_eq_getElem _ [] hk']
    rw [h.a ⟨k, hk⟩ hk, h.c ⟨k, hk⟩ hk]
  unfold Pay Vp
  rw [e]

lemma Tc_le_T2 (u : Bits) (f : ℕ) : ∀ (rnd : Fin x.m), (rnd : ℕ) + f = x.m →
    ∀ (A : x.Rr) (C : x.Zs) (os : List Bits) (v : Qubits (n1 x S nrv) → ℂ), Agree os rnd A C →
    Tc N hS hl rq (Vp rq) u f rnd A C (ansH x os) (skH x os) v
      ≤ T2 N hS hl rq u f rnd os v := by
  induction f with
  | zero => intros; simp [Tc, T2]
  | succ f ih =>
    intro rnd hf A C os v hAg
    rw [Tc, T2]
    set e := decide ((rnd : ℕ) = 0) with he
    set G : Qubits (lenW x rnd) → ℝ := fun o =>
      if (rnd : ℕ) = 0 → (toBits o).headD false = true then
        (let v' := outcomeProj (outW1 x S nrv rnd) (toBits o) *ᵥ
            ((step1 N hS hl rnd).op (msgS rnd u (qH rq os) (skH x os)) *ᵥ v)
        if h : (rnd : ℕ) + 1 < x.m then
          T2 N hS hl rq u f ⟨(rnd : ℕ) + 1, h⟩ (os ++ [toBits o]) v'
        else Pay rq (os ++ [toBits o]) * nsq v')
      else 0 with hG
    have Gnn : ∀ o, 0 ≤ G o := by
      intro o
      simp only [hG]
      split_ifs
      all_goals first
        | exact le_rfl
        | exact T2_nonneg N hS hl rq u _ _ _ _
        | exact mul_nonneg (Pay_nonneg rq _) (nsq_nonneg _)
    have inj : Function.Injective (emb (x := x) rnd e) := emb_inj rnd e
    refine le_trans ?_ (Finset.sum_le_univ_sum_of_nonneg
      (s := Finset.univ.image (emb (x := x) rnd e)) Gnn)
    rw [Finset.sum_image (fun p _ p' _ h => inj h), Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun c _ => ?_
    have hq : qOf rq rnd (ansH x os) = qH rq os := by unfold qH; rw [hAg.len]
    have hsel : (rnd : ℕ) = 0 → (ostr rnd e a c).headD false = true := by
      intro h0
      simp [ostr, he, h0]
    simp only [hG, toBits_emb, hq]
    rw [if_pos hsel]
    have hAg' := agree_snoc rnd hAg e a c
    by_cases h : (rnd : ℕ) + 1 < x.m
    · rw [dif_pos h, dif_pos h]
      have e1 : ansH x os ++ [ansOf x x.lam (toBits a) (toBits c)]
          = ansH x (os ++ [ostr rnd e a c]) := by
        rw [ansH_snoc, hAg.len, (ostr_a rnd e a c).1, (ostr_a rnd e a c).2]
        rfl
      have e2 : x.skOf (toBits a) = skH x (os ++ [ostr rnd e a c]) := by
        rw [skH_snoc, hAg.len, (ostr_a rnd e a c).1]
      rw [e1, e2]
      exact ih ⟨(rnd : ℕ) + 1, h⟩ (by simp; omega) _ _ _ _ hAg'
    · rw [dif_neg h, dif_neg h]
      have hm : (rnd : ℕ) + 1 = x.m := by have := rnd.2; omega
      rw [hm] at hAg'
      rw [Pay_Vp rq hAg']

/-! ### The run of all attempts -/

/-- The measured string of all copies. -/
def glob {K L : ℕ} (o : Fin K → Qubits L) : Bits := (List.finRange K).flatMap fun k => toBits (o k)

variable (u : Bits)

/-- The state after the history `hist`. -/
structure Good (st : RunState (Aof N hS hl).n) (os : List Bits) (i : ℕ)
    (v : Fin x.N → Qubits (n1 x S nrv) → ℂ) : Prop where
  ket : WithLp.ofLp (show EuclideanSpace ℂ (Qubits (x.N * n1 x S nrv)) from st.ket) = tens v
  len : st.hist.length = os.length
  q : st.answers = ansH x os
  items : ∀ extra : List Bits, ∃ pre : List Bits, flattenPairs st.hist ++ extra = pre ++ extra
    ∧ pre.length = 2 * os.length
    ∧ (∀ l < os.length, ∃ g : Bits, pre.getD (2 * l + 1) [] = g
        ∧ coordCoins (lenW x l) i g = os.getD l [])
  sel : os ≠ [] → ∀ extra : List Bits,
    selV x (u :: (flattenPairs st.hist ++ extra)) = i

lemma length_glob {K L : ℕ} (o : Fin K → Qubits L) : (glob o).length = K * L := by
  unfold glob
  simp [List.length_flatMap, toBits]

lemma chunk_glob {K L : ℕ} (o : Fin K → Qubits L) (i : Fin K) :
    coordCoins L i (glob o) = toBits (o i) := by
  unfold glob
  induction K with
  | zero => exact i.elim0
  | succ K ih =>
    have hL : (toBits (o 0)).length = L := by simp [toBits]
    rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
    refine Fin.cases ?_ (fun j => ?_) i
    · unfold coordCoins
      simp only [Fin.val_zero, Nat.zero_mul, List.drop_zero]
      rw [List.take_left' hL]
    · have := ih (fun k => o k.succ) j
      unfold coordCoins at this ⊢
      rw [Fin.val_succ, Nat.add_mul, one_mul, List.drop_append, hL,
        List.drop_eq_nil_of_le (by rw [hL]; omega), List.nil_append, Nat.add_sub_cancel]
      exact this

lemma flattenPairs_snoc' (l : List (Bits × Bits)) (p : Bits × Bits) :
    flattenPairs (l ++ [p]) = flattenPairs l ++ [p.1, p.2] := by
  simp [flattenPairs, List.flatMap_append]

lemma length_flattenPairs' (l : List (Bits × Bits)) : (flattenPairs l).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have : flattenPairs (a :: l) = [a.1, a.2] ++ flattenPairs l := rfl
    rw [this, List.length_append, ih]
    simp only [List.length_cons, List.length_nil]
    omega

/-- The vectors of the copies after one more round. -/
noncomputable def vnext (rnd : Fin x.m) (os : List Bits) (v : Fin x.N → Qubits (n1 x S nrv) → ℂ)
    (o : Fin x.N → Qubits (lenW x rnd)) : Fin x.N → Qubits (n1 x S nrv) → ℂ :=
  fun k => outcomeProj (outW1 x S nrv rnd) (toBits (o k)) *ᵥ
    ((step1 N hS hl rnd).op (msgS rnd (coordCoins nrv k u) (qH rq os) (skH x os)) *ᵥ v k)

/-- The state of the run of the prover after one more measured string. -/
noncomputable def nextSt (st : RunState (Aof N hS hl).n) (c : Bits) : RunState (Aof N hS hl).n :=
  (Aof N hS hl).runStep (x.V.query x.lam (toBits rq)) u st c

lemma good_next (rnd : Fin x.m) (os : List Bits) (hos : os.length = rnd) (i : Fin x.N)
    (st : RunState (Aof N hS hl).n) (v : Fin x.N → Qubits (n1 x S nrv) → ℂ)
    (hu : u.length = x.N * nrv) (G : Good N hS hl u st os i v)
    (o : Fin x.N → Qubits (lenW x rnd))
    (hsel : (rnd : ℕ) = 0 → (∀ k : Fin x.N, k < i → (toBits (o k)).headD false = false)
      ∧ (toBits (o i)).headD false = true) :
    Good N hS hl u (nextSt N hS hl rq u st (glob o)) (os ++ [toBits (o i)]) i
      (vnext N hS hl rq u rnd os v o) := by
  have hlen : st.hist.length = (rnd : ℕ) := G.len.trans hos
  set q := x.V.query x.lam (toBits rq) rnd st.answers with hq
  have hqH : qH rq os = q := by
    unfold qH qOf
    rw [hq, G.q, hos]
  set vw := pack (controllerView u st.hist ++ [q]) with hvw
  have hitems : unpack vw = u :: (flattenPairs st.hist ++ [q]) := by
    rw [hvw, TightPQRepetition.Main.Dev.L37.unpack_pack]
    rfl
  obtain ⟨pre, hpre, hplen, hpg⟩ := G.items [q]
  have hq_item : (unpack vw).getD (2 * (rnd : ℕ) + 1) [] = q := by
    rw [hitems, List.getD_cons_succ, hpre, List.getD_append_right _ _ _ _ (by omega),
      hplen, hos, Nat.sub_self]
    rfl
  have hsk : skIn x rnd (unpack vw) = skH x os := by
    unfold skIn skH
    by_cases h0 : (rnd : ℕ) = 0
    · have : os = [] := List.length_eq_zero_iff.1 (hos.trans h0)
      rw [if_pos h0, if_pos this]
    · have ne : os ≠ [] := fun e => h0 (by rw [← hos, e]; rfl)
      rw [if_neg h0, if_neg ne, hos]
      unfold selBlk
      have s := G.sel ne [q]
      rw [← hitems] at s
      rw [s]
      have hl' : (rnd : ℕ) - 1 < os.length := by omega
      obtain ⟨g, hg, hc⟩ := hpg ((rnd : ℕ) - 1) hl'
      have : (unpack vw).getD (2 * ((rnd : ℕ) - 1) + 2) [] = g := by
        rw [hitems, List.getD_cons_succ, hpre, List.getD_append _ _ _ _ (by omega)]
        exact hg
      rw [this, hc]
  have hx : (Aof N hS hl).toCore rnd vw = (List.finRange x.N).flatMap (fun k : Fin x.N =>
      padTo (inW1 x S nrv rnd).length
        (msgS rnd (coordCoins nrv k.val u) (qH rq os) (skH x os))) := by
    show toCoreF x S nrv rnd vw = _
    unfold toCoreF
    rw [dif_pos rnd.2, hsk, hq_item, ← hqH, hitems]
    simp only [List.headD_cons]
    exact (finRange_flatMap_val x.N (fun k =>
      padTo (inW1 x S nrv rnd).length
        (msgS rnd (coordCoins nrv k u) (qH rq os) (skH x os)))).symm
  have hnext : nextSt N hS hl rq u st (glob o)
      = { ket := act (outcomeProj ((Aof N hS hl).stepAt rnd).outW (glob o)
              * ((Aof N hS hl).stepAt rnd).op ((Aof N hS hl).toCore rnd vw)) st.ket
          hist := st.hist ++ [(q, glob o)]
          answers := st.answers ++ [(Aof N hS hl).toVerifier rnd
              (pack (controllerView u (st.hist ++ [(q, glob o)])))] } := by
    unfold nextSt Strategy.runStep
    simp only [hlen, ← hq, ← hvw]
  have hflat : ∀ extra : List Bits, flattenPairs (st.hist ++ [(q, glob o)]) ++ extra
      = flattenPairs st.hist ++ ([q, glob o] ++ extra) := by
    intro extra
    rw [flattenPairs_snoc', List.append_assoc]
  have hselN : ∀ extra : List Bits,
      selV x (u :: (flattenPairs (st.hist ++ [(q, glob o)]) ++ extra)) = i := by
    intro extra
    by_cases h0 : (rnd : ℕ) = 0
    · have e0 : st.hist = [] := List.length_eq_zero_iff.1 (hlen.trans h0)
      have hc : (u :: (flattenPairs (st.hist ++ [(q, glob o)]) ++ extra)).getD 2 [] = glob o := by
        rw [e0]
        rfl
      unfold selV
      rw [hc]
      have hL : lenW x 0 = lenW x rnd := by rw [h0]
      rw [hL]
      obtain ⟨h1, h2⟩ := hsel h0
      rw [List.findIdx_eq (by simp)]
      refine ⟨?_, fun j hj => ?_⟩
      · rw [List.getElem_range, chunk_glob]
        exact h2
      · have hj' : j < x.N := lt_trans hj i.2
        rw [List.getElem_range]
        have := chunk_glob o ⟨j, hj'⟩
        rw [this]
        exact h1 ⟨j, hj'⟩ hj
    · have ne : os ≠ [] := fun e => h0 (by rw [← hos, e]; rfl)
      rw [hflat]
      exact G.sel ne _
  have hans : (Aof N hS hl).toVerifier rnd (pack (controllerView u (st.hist ++ [(q, glob o)])))
      = x.E.dec x.lam (x.skOf (aStr x rnd (toBits (o i))))
          (coordMsg 0 (cStr x rnd (toBits (o i)))) := by
    show toVerifierF x rnd _ = _
    unfold toVerifierF
    rw [if_pos rnd.2]
    have e1 : unpack (pack (controllerView u (st.hist ++ [(q, glob o)])))
        = u :: (flattenPairs (st.hist ++ [(q, glob o)]) ++ []) := by
      rw [TightPQRepetition.Main.Dev.L37.unpack_pack, List.append_nil]
      rfl
    have e2 : selBlk x rnd (unpack (pack (controllerView u (st.hist ++ [(q, glob o)]))))
        = toBits (o i) := by
      unfold selBlk
      rw [e1, hselN []]
      have : (u :: (flattenPairs (st.hist ++ [(q, glob o)]) ++ [])).getD (2 * (rnd : ℕ) + 2) []
          = glob o := by
        rw [List.getD_cons_succ, List.append_nil, flattenPairs_snoc',
          List.getD_append_right _ _ _ _ (by rw [length_flattenPairs', hlen]; omega),
          length_flattenPairs', hlen, Nat.add_sub_cancel_left]
        rfl
      rw [this, chunk_glob]
    rw [e2]
  refine ⟨?_, ?_, ?_, ?_, fun _ => ?_⟩
  · rw [hnext]
    show (outcomeProj ((Aof N hS hl).stepAt rnd).outW (glob o)
        * ((Aof N hS hl).stepAt rnd).op ((Aof N hS hl).toCore rnd vw)) *ᵥ _ = _
    rw [stepAt_A, hx]
    unfold RoundStep.op
    rw [← mulVec_mulVec, ← mulVec_mulVec, G.ket]
    show outcomeProj ((List.finRange x.N).flatMap fun k =>
          (outW1 x S nrv rnd).map (copyWire k)) (glob o) *ᵥ
      (Circuit.unitary ((List.finRange x.N).flatMap fun k =>
          (circ1 N hS hl rnd).map (copyGate k)) *ᵥ
        (loadX ((List.finRange x.N).flatMap fun k => (inW1 x S nrv rnd).map (copyWire k)) _
          *ᵥ tens v)) = _
    rw [load_tens (inW1 x S nrv rnd) (fun k : Fin x.N =>
        msgS rnd (coordCoins nrv k.val u) (qH rq os) (skH x os)),
      copies_tens (circ1 N hS hl rnd) _ (List.nodup_finRange x.N),
      outcome_tens (outW1 x S nrv rnd) (glob o)
        (by rw [length_glob, length_outW1])]
    congr 1
    funext k
    rw [if_pos (List.mem_finRange k)]
    unfold vnext
    have ec : chunk (outW1 x S nrv rnd).length k (glob o) = toBits (o k) := by
      rw [length_outW1]
      exact chunk_glob o k
    show outcomeProj _ (chunk (outW1 x S nrv rnd).length k (glob o)) *ᵥ _ = _
    rw [ec]
    unfold step1 RoundStep.op
    rw [← mulVec_mulVec]
  · rw [hnext]
    simp [hlen, hos]
  · rw [hnext]
    show st.answers ++ [_] = _
    rw [hans, G.q, ansH_snoc, hos]
  · intro extra
    obtain ⟨pre', hpre', hplen', hpg'⟩ := G.items []
    rw [List.append_nil, List.append_nil] at hpre'
    refine ⟨pre' ++ [q, glob o], ?_, by simp [hplen']; omega, fun l hl' => ?_⟩
    · rw [hnext]
      show flattenPairs (st.hist ++ [(q, glob o)]) ++ extra = _
      rw [flattenPairs_snoc', hpre']
    · have hl'' : l < os.length + 1 := by simpa using hl'
      rcases Nat.lt_succ_iff_lt_or_eq.1 hl'' with hlt | heq
      · obtain ⟨g, hg, hc⟩ := hpg' l hlt
        refine ⟨g, ?_, ?_⟩
        · rw [List.getD_append _ _ _ _ (by omega)]
          exact hg
        · rw [hc, List.getD_append _ _ _ _ hlt]
      · refine ⟨glob o, ?_, ?_⟩
        · rw [List.getD_append_right _ _ _ _ (by omega), hplen', heq,
            Nat.add_sub_cancel_left]
          rfl
        · rw [heq, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, hos]
          exact chunk_glob o i
  · intro extra
    rw [hnext]
    exact hselN extra

end TightPQRepetition.Main.Dev.T51Q
end

section
set_option autoImplicit false

/-! Algorithm 1: the acceptance probability of the prover is at least the success of `H₀`. -/

namespace TightPQRepetition.Main.Dev.T51Q

open QAlgorithms Matrix TightPQRepetition.Main TightPQRepetition.Main.Dev.Circ
  TightPQRepetition.Main.Dev.Rev TightPQRepetition.Main.Dev.Prob
open TightPQRepetition.Main.Dev.L35 (tens norm_tens avgCoins_prod avgCoins_sum accept_eq_sum)
open scoped ComplexConjugate Classical

variable {x : RedCtx} {S nrv : ℕ} (N : Nets x S nrv)
variable {c0 : ℝ} (hS : x.Standing c0) (hl : 1 ≤ x.lam)

/-! ### Total weights -/

lemma nsq_proj_sum {n L : ℕ} (w : List (Fin n)) (hw : w.length = L) (z : Qubits n → ℂ) :
    ∑ c : Qubits L, nsq (outcomeProj w (toBits c) *ᵥ z) = nsq z := by
  unfold nsq
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  obtain ⟨c, hc⟩ : ∃ c : Qubits L, w.map y = toBits c := by
    refine ⟨fun k => y (w[k.val]'(by rw [hw]; exact k.2)), ?_⟩
    refine List.ext_getElem (by simp [toBits, hw]) fun k h1 h2 => ?_
    simp [toBits]
  rw [Finset.sum_eq_single c]
  · unfold outcomeProj
    rw [mulVec_diagonal, if_pos hc, one_mul]
  · intro c' _ h
    unfold outcomeProj
    rw [mulVec_diagonal, if_neg, zero_mul, norm_zero]
    · simp
    · rw [hc]
      exact fun e => h (List.ofFn_injective e).symm
  · simp

lemma nsq_proj_head {n L : ℕ} (j : Fin n) (w : List (Fin n)) (hw : (j :: w).length = L) (b : Bool)
    (z : Qubits n → ℂ) :
    ∑ c : Qubits L, (if (toBits c).headD false = b then
        nsq (outcomeProj (j :: w) (toBits c) *ᵥ z) else 0)
      = nsq (outcomeProj [j] [b] *ᵥ z) := by
  have : ∀ c : Qubits L, (if (toBits c).headD false = b then
        nsq (outcomeProj (j :: w) (toBits c) *ᵥ z) else 0)
      = nsq (outcomeProj (j :: w) (toBits c) *ᵥ (outcomeProj [j] [b] *ᵥ z)) := by
    intro c
    have key : ∀ y, (outcomeProj (j :: w) (toBits c) *ᵥ (outcomeProj [j] [b] *ᵥ z)) y
        = if (toBits c).headD false = b then
            (outcomeProj (j :: w) (toBits c) *ᵥ z) y else 0 := by
      intro y
      unfold outcomeProj
      simp only [mulVec_diagonal, List.map_cons, List.map_nil, List.cons.injEq, and_true]
      by_cases h : y j :: w.map y = toBits c
      · have : (toBits c).headD false = y j := by rw [← h]; rfl
        rw [if_pos h, this]
        split_ifs <;> simp
      · rw [if_neg h]
        simp
    unfold nsq
    simp only [key]
    split_ifs
    · rfl
    · simp
  simp only [this]
  exact nsq_proj_sum (j :: w) hw _

lemma nsq_load {n : ℕ} (w : List (Fin n)) (b : Bits) (z : Qubits n → ℂ) :
    nsq (loadX w b *ᵥ z) = nsq z := by
  unfold nsq
  have inv : Function.Involutive (fun y : Qubits n => fun a => xor (y a) (flipMask w b a)) := by
    intro y; funext a; simp
  refine Fintype.sum_equiv (Function.Involutive.toPerm _ inv) _ _ fun y => ?_
  rw [loadX_mulVec]
  rfl

lemma nsq_op {n : ℕ} (s : RoundStep n) (b : Bits) (z : Qubits n → ℂ) :
    nsq (s.op b *ᵥ z) = nsq z := by
  unfold RoundStep.op
  rw [← mulVec_mulVec, nsq_mulVec _ (circuit_unitary _), nsq_load]

/-! ### The queries in the history -/

/-- The history records the queries of the verifier. -/
structure Qs {n : ℕ} (query : ℕ → List Bits → Bits) (st : RunState n) : Prop where
  len : st.answers.length = st.hist.length
  q : st.hist.map Prod.fst
    = (List.range st.hist.length).map fun l => query l (st.answers.take l)

lemma Qs_step (A : Strategy) (query : ℕ → List Bits → Bits) (u : Bits) (st : RunState A.n)
    (c : Bits) (h : Qs query st) : Qs query (A.runStep query u st c) := by
  constructor
  · simp [Strategy.runStep, h.len]
  · simp only [Strategy.runStep, List.map_append, List.map_cons, List.map_nil, List.length_append,
      List.length_singleton, List.range_succ]
    congr 1
    · rw [h.q]
      refine List.map_congr_left fun l hl' => ?_
      rw [List.take_append_of_le_length (by rw [h.len]; exact (List.mem_range.1 hl').le)]
    · rw [List.take_append_of_le_length (by rw [h.len]), List.take_of_length_le (le_of_eq h.len)]

lemma Qs_transcript {n : ℕ} (query : ℕ → List Bits → Bits) (st : RunState n) (h : Qs query st)
    (m : ℕ) (hm : st.answers.length = m) :
    transcriptOf st
      = (List.range m).map fun i => (query i (st.answers.take i), st.answers.getD i []) := by
  unfold transcriptOf
  have e : st.hist.length = m := h.len.symm.trans hm
  rw [h.q, e]
  refine List.ext_getElem (by simp [hm]) fun k h1 h2 => ?_
  have hk : k < st.answers.length := by rw [hm]; simpa using h2
  simp only [List.getElem_zip, List.getElem_map, List.getElem_range]
  rw [List.getD_eq_getElem _ _ hk]

/-! ### The lower bound -/

variable (rq : Qubits (x.V.coins x.lam)) (u : Bits) (hu : u.length = x.N * nrv)

/-- The final payoff of the run. -/
noncomputable def Fin_ (st : RunState (Aof N hS hl).n) : ℝ :=
  if x.V.verdict x.lam (toBits rq) (transcriptOf st) = true then ‖st.ket‖ ^ 2 else 0

noncomputable abbrev RR : List ℕ → RunState (Aof N hS hl).n → ℝ :=
  Rsum (nextSt N hS hl rq u) (Fin_ N hS hl rq)

lemma RR_nonneg (L : List ℕ) : ∀ st, 0 ≤ RR N hS hl rq u L st := by
  induction L with
  | nil =>
    intro st
    simp only [RR, Rsum, Fin_]
    split_ifs
    · exact sq_nonneg _
    · exact le_rfl
  | cons a L ih =>
    intro st
    exact Finset.sum_nonneg fun o _ => ih _

lemma glob_inj {K L : ℕ} : Function.Injective (glob (K := K) (L := L)) := by
  intro o o' h
  funext k
  have := congrArg (coordCoins L k) h
  rw [chunk_glob, chunk_glob] at this
  exact List.ofFn_injective this

/-- Restricting the sum over measured strings to concatenations of the copies' strings. -/
lemma sum_glob (K L M : ℕ) (h : M = K * L) (G : Bits → ℝ) (hG : ∀ c, 0 ≤ G c) :
    ∑ o : Fin K → Qubits L, G (glob o) ≤ ∑ c : Qubits M, G (toBits c) := by
  set e : (Fin K → Qubits L) → Qubits M := fun o j => (glob o).getD j false with he
  have te : ∀ o, toBits (e o) = glob o := by
    intro o
    refine List.ext_getElem (by rw [length_glob]; simp [toBits, h]) fun k h1 h2 => ?_
    simp only [he, toBits, List.getElem_ofFn]
    exact List.getD_eq_getElem _ _ h2
  have inj : Function.Injective e := fun o o' hh =>
    glob_inj (by rw [← te, ← te, hh])
  refine le_trans (le_of_eq ?_) (Finset.sum_le_univ_sum_of_nonneg
    (s := Finset.univ.image e) (fun c => hG (toBits c)))
  rw [Finset.sum_image (fun p _ p' _ hh => inj hh)]
  simp only [te]

lemma drop_outLen (rnd : Fin x.m) :
    (List.ofFn fun j : Fin x.m => (Aof N hS hl).outLen j).drop rnd
      = (Aof N hS hl).outLen rnd
        :: (List.ofFn fun j : Fin x.m => (Aof N hS hl).outLen j).drop (rnd + 1) := by
  rw [List.drop_eq_getElem_cons (by simp)]
  simp

lemma RR_cons (rnd : Fin x.m) (st : RunState (Aof N hS hl).n) :
    ∑ o : Fin x.N → Qubits (lenW x rnd), RR N hS hl rq u
        ((List.ofFn fun j : Fin x.m => (Aof N hS hl).outLen j).drop (rnd + 1))
        (nextSt N hS hl rq u st (glob o))
      ≤ RR N hS hl rq u ((List.ofFn fun j : Fin x.m => (Aof N hS hl).outLen j).drop rnd) st := by
  rw [drop_outLen N hS hl rnd]
  exact sum_glob x.N (lenW x rnd) _ (outLen_A N hS hl rnd) (fun c => RR N hS hl rq u _
    (nextSt N hS hl rq u st c)) (fun c => RR_nonneg N hS hl rq u _ _)

/-- The value after round `rnd` of the selected copy's outcome. -/
noncomputable def Rc (ui : Bits) (f : ℕ) (rnd : Fin x.m) (os : List Bits)
    (v' : Qubits (n1 x S nrv) → ℂ) (o : Bits) : ℝ :=
  if h : (rnd : ℕ) + 1 < x.m then T2 N hS hl rq ui f ⟨(rnd : ℕ) + 1, h⟩ (os ++ [o]) v'
  else Pay rq (os ++ [o]) * nsq v'

lemma leaf_val (st : RunState (Aof N hS hl).n) (os : List Bits) (i : Fin x.N)
    (v : Fin x.N → Qubits (n1 x S nrv) → ℂ) (G : Good N hS hl u st os i v)
    (Q : Qs (x.V.query x.lam (toBits rq)) st) (hos : os.length = x.m) :
    Fin_ N hS hl rq st = Pay rq os * ∏ k, nsq (v k) := by
  have hlen : (ansH x os).length = x.m := by simp [ansH, hos]
  unfold Fin_ Pay
  rw [Qs_transcript _ st Q x.m (by rw [G.q]; exact hlen), G.q]
  have hk : ‖st.ket‖ ^ 2 = ∏ k, nsq (v k) := by
    have e : st.ket = WithLp.toLp 2 (tens v) := by
      refine WithLp.ofLp_injective 2 ?_
      exact G.ket
    rw [e]
    refine (norm_tens v).trans (Finset.prod_congr rfl fun k _ => ?_)
    rw [nsq_eq_norm]
  rw [hk]
  split_ifs <;> simp

include hu in
lemma RR_ge (f : ℕ) : ∀ (rnd : Fin x.m), (rnd : ℕ) + f = x.m → (rnd : ℕ) ≠ 0 →
    ∀ (os : List Bits), os.length = rnd → ∀ (i : Fin x.N) (st : RunState (Aof N hS hl).n)
      (v : Fin x.N → Qubits (n1 x S nrv) → ℂ), Good N hS hl u st os i v →
      Qs (x.V.query x.lam (toBits rq)) st →
      (∏ k ∈ Finset.univ.erase i, nsq (v k))
          * T2 N hS hl rq (coordCoins nrv i u) f rnd os (v i)
        ≤ RR N hS hl rq u ((List.ofFn fun j : Fin x.m => (Aof N hS hl).outLen j).drop rnd) st := by
  induction f with
  | zero =>
    intro rnd hf
    have := rnd.2
    omega
  | succ f ih =>
    intro rnd hf h0 os hos i st v G Q
    refine le_trans ?_ (RR_cons N hS hl rq u rnd st)
    set W : Fin x.N → Qubits (n1 x S nrv) → ℂ := fun k =>
      (step1 N hS hl rnd).op (msgS rnd (coordCoins nrv k u) (qH rq os) (skH x os)) *ᵥ v k with hW
    set h : Fin x.N → Qubits (lenW x rnd) → ℝ := fun k c =>
      if k = i then Rc N hS hl rq (coordCoins nrv i u) f rnd os
          (outcomeProj (outW1 x S nrv rnd) (toBits c) *ᵥ W i) (toBits c)
      else nsq (outcomeProj (outW1 x S nrv rnd) (toBits c) *ᵥ W k) with hh
    have step : ∀ o : Fin x.N → Qubits (lenW x rnd), ∏ k, h k (o k)
        ≤ RR N hS hl rq u ((List.ofFn fun j : Fin x.m => (Aof N hS hl).outLen j).drop (rnd + 1))
          (nextSt N hS hl rq u st (glob o)) := by
      intro o
      have G' := good_next N hS hl rq u rnd os hos i st v hu G o (fun e => absurd e h0)
      have Q' : Qs (x.V.query x.lam (toBits rq)) (nextSt N hS hl rq u st (glob o)) :=
        Qs_step _ _ _ _ _ Q
      have hv : vnext N hS hl rq u rnd os v o
          = fun k => outcomeProj (outW1 x S nrv rnd) (toBits (o k)) *ᵥ W k := rfl
      rw [hv] at G'
      have e : ∏ k, h k (o k) = (∏ k ∈ Finset.univ.erase i,
            nsq (outcomeProj (outW1 x S nrv rnd) (toBits (o k)) *ᵥ W k))
          * Rc N hS hl rq (coordCoins nrv i u) f rnd os
            (outcomeProj (outW1 x S nrv rnd) (toBits (o i)) *ᵥ W i) (toBits (o i)) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), mul_comm]
        congr 1
        · refine Finset.prod_congr rfl fun k hk => ?_
          simp only [hh, if_neg (Finset.mem_erase.1 hk).1]
        · simp only [hh, if_true]
      rw [e]
      unfold Rc
      split_ifs with hn
      · exact ih ⟨(rnd : ℕ) + 1, hn⟩ (by simp; omega) (Nat.succ_ne_zero _) _ (by simp [hos]) i _ _
          G' Q'
      · have hm : (rnd : ℕ) + 1 = x.m := by have := rnd.2; omega
        have : (List.ofFn fun j : Fin x.m => (Aof N hS hl).outLen j).drop (rnd + 1) = [] :=
          List.drop_eq_nil_of_le (by simp [hm])
        rw [this]
        simp only [RR, Rsum]
        rw [leaf_val N hS hl rq u _ _ i _ G' Q' (by simp [hos, hm]),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        exact le_of_eq (by ring)
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun o _ => step o)
    rw [← Fintype.prod_sum h, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), mul_comm]
    congr 1
    · rw [T2]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [if_pos (fun e => absurd e h0)]
      simp only [hh, if_true]
      rfl
    · refine Finset.prod_congr rfl fun k hk => ?_
      simp only [hh, if_neg (Finset.mem_erase.1 hk).1]
      rw [nsq_proj_sum _ (length_outW1 _)]
      exact (nsq_op _ _ _).symm

/-- The coins of a copy, from its part of the tape. -/
def rvB (nrv : ℕ) {x : RedCtx} {S : ℕ} (N : Nets x S nrv) (b : Bits) : x.RVer :=
  N.rvOf fun k => b.getD k false

/-- The factor of copy `k` when copy `i` is the first one whose first test accepts. -/
noncomputable def hfac (r0 : Fin x.m) (i k : Fin x.N) (b : Bits) : ℝ :=
  if (k : ℕ) < i then wFail x r0 (rvB nrv N b)
  else if k = i then wSucc x (Vp rq) r0 rq (rvB nrv N b) else 1

/-- The initial run state. -/
noncomputable def st0 : RunState (Aof N hS hl).n := ⟨(Aof N hS hl).init, [], []⟩

lemma good0 (i : Fin x.N) : Good N hS hl u (st0 N hS hl) [] i (fun _ => init1 x S nrv) :=
  { ket := rfl
    len := rfl
    q := rfl
    items := fun _ => ⟨[], rfl, rfl, fun l h => absurd h (Nat.not_lt_zero l)⟩
    sel := fun h => absurd rfl h }

lemma Qs0 : Qs (x.V.query x.lam (toBits rq)) (st0 N hS hl) := ⟨rfl, rfl⟩

lemma outW1_head (l : Fin x.m) : ∃ w, outW1 x S nrv l = iw x S nrv (.inr (aF l 0)) :: w := by
  refine ⟨?_, ?_⟩
  swap
  · unfold outW1 outE
    rw [List.append_assoc]
    rfl

include hu in
set_option maxHeartbeats 1000000 in
lemma first_ge (r0 : Fin x.m) (h0 : (r0 : ℕ) = 0) :
    ∑ i : Fin x.N, ∏ k : Fin x.N, hfac N rq r0 i k (coordCoins nrv k u)
      ≤ RR N hS hl rq u (List.ofFn fun j : Fin x.m => (Aof N hS hl).outLen j)
        (st0 N hS hl) := by
  have hd := RR_cons N hS hl rq u r0 (st0 N hS hl)
  have e0 : (List.ofFn fun j : Fin x.m => (Aof N hS hl).outLen j).drop (r0 : ℕ)
      = List.ofFn fun j : Fin x.m => (Aof N hS hl).outLen j := by rw [h0, List.drop_zero]
  rw [e0] at hd
  refine le_trans ?_ hd
  set Good1 : Fin x.N → (Fin x.N → Qubits (lenW x r0)) → Prop := fun i o =>
    (∀ k : Fin x.N, k < i → (toBits (o k)).headD false = false)
      ∧ (toBits (o i)).headD false = true with hG1
  set Val : (Fin x.N → Qubits (lenW x r0)) → ℝ := fun o => RR N hS hl rq u
    ((List.ofFn fun j : Fin x.m => (Aof N hS hl).outLen j).drop (r0 + 1))
    (nextSt N hS hl rq u (st0 N hS hl) (glob o)) with hVal
  have disj : ∀ o, ∑ i : Fin x.N, (if Good1 i o then Val o else 0) ≤ Val o := by
    intro o
    have nn : 0 ≤ Val o := RR_nonneg N hS hl rq u _ _
    by_cases h : ∃ i, Good1 i o
    · obtain ⟨i, hi⟩ := h
      rw [Finset.sum_eq_single i]
      · rw [if_pos hi]
      · intro j _ hj
        rw [if_neg]
        intro hj'
        rcases lt_or_gt_of_ne hj with h | h
        · have := hi.1 j h
          rw [hj'.2] at this
          exact Bool.noConfusion this
        · have := hj'.1 i h
          rw [hi.2] at this
          exact Bool.noConfusion this
      · simp
    · push Not at h
      rw [Finset.sum_eq_zero (fun i _ => if_neg (h i))]
      exact nn
  refine le_trans ?_ (Finset.sum_le_sum fun o _ => disj o)
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ => ?_
  set ui : Fin x.N → Bits := fun k => coordCoins nrv k u with hui
  have hlen : ∀ k, (ui k).length = nrv := fun k =>
    TightPQRepetition.Main.Dev.L35.length_chunk x.N nrv u hu k k.2
  set W : Fin x.N → Qubits (n1 x S nrv) → ℂ := fun k =>
    (step1 N hS hl r0).op (msgS r0 (ui k) (qH rq []) (skH x [])) *ᵥ init1 x S nrv with hW
  set P : Fin x.N → Qubits (lenW x r0) → Qubits (n1 x S nrv) → ℂ := fun k c =>
    outcomeProj (outW1 x S nrv r0) (toBits c) *ᵥ W k with hP
  set h : Fin x.N → Qubits (lenW x r0) → ℝ := fun k c =>
    if (k : ℕ) < i then (if (toBits c).headD false = false then nsq (P k c) else 0)
    else if k = i then (if (toBits c).headD false = true then
      Rc N hS hl rq (ui i) (x.m - 1) r0 [] (P i c) (toBits c) else 0)
    else nsq (P k c) with hh
  have hq : (qH (x := x) rq []).length = x.V.qLen x.lam r0 := by
    unfold qH
    have := q_len rq hS (x := x) 0 (ansH x [])
    rw [h0]
    exact this
  have step : ∀ o : Fin x.N → Qubits (lenW x r0), ∏ k, h k (o k)
      ≤ if Good1 i o then Val o else 0 := by
    intro o
    split_ifs with hg
    swap
    · refine le_of_eq ?_
      simp only [hG1, not_and_or, not_forall] at hg
      rcases hg with ⟨k, hk, hbad⟩ | hbad
      · refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
        have : (k : ℕ) < i := hk
        simp only [hh, if_pos this, if_neg hbad]
      · refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        simp only [hh, if_neg (lt_irrefl (i : ℕ)), if_true, if_neg hbad]
    have G' := good_next N hS hl rq u r0 [] h0.symm i (st0 N hS hl) (fun _ => init1 x S nrv) hu
      (good0 N hS hl u i) o (fun _ => hg)
    have Q' : Qs (x.V.query x.lam (toBits rq)) (nextSt N hS hl rq u (st0 N hS hl) (glob o)) :=
      Qs_step _ _ _ _ _ (Qs0 N hS hl rq)
    have hv : vnext N hS hl rq u r0 [] (fun _ => init1 x S nrv) o = fun k => P k (o k) := rfl
    rw [hv, List.nil_append] at G'
    have le1 : ∏ k, h k (o k) ≤ (∏ k ∈ Finset.univ.erase i, nsq (P k (o k)))
        * Rc N hS hl rq (ui i) (x.m - 1) r0 [] (P i (o i)) (toBits (o i)) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), mul_comm]
      have ei : h i (o i) = Rc N hS hl rq (ui i) (x.m - 1) r0 [] (P i (o i)) (toBits (o i)) := by
        simp only [hh, if_neg (lt_irrefl (i : ℕ)), if_true, if_pos hg.2]
      have ek : ∀ k ∈ Finset.univ.erase i, h k (o k) = nsq (P k (o k)) := by
        intro k hk
        have ne := (Finset.mem_erase.1 hk).1
        by_cases hki : (k : ℕ) < i
        · simp only [hh, if_pos hki, if_pos (hg.1 k hki)]
        · simp only [hh, if_neg hki, if_neg ne]
      rw [ei, Finset.prod_congr rfl ek]
    refine le1.trans ?_
    unfold Rc
    simp only [hVal]
    split_ifs with hn
    · have := RR_ge N hS hl rq u hu (x.m - 1) ⟨(r0 : ℕ) + 1, hn⟩ (by simp; omega)
        (Nat.succ_ne_zero _) [toBits (o i)] (by simp [h0]) i _ _ G' Q'
      rw [List.nil_append]
      exact this
    · have hm : (r0 : ℕ) + 1 = x.m := by have := r0.2; omega
      have : (List.ofFn fun j : Fin x.m => (Aof N hS hl).outLen j).drop (r0 + 1) = [] :=
        List.drop_eq_nil_of_le (by simp [hm])
      rw [this]
      simp only [RR, Rsum]
      rw [leaf_val N hS hl rq u _ _ i _ G' Q' (by simp; omega),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), List.nil_append]
      exact le_of_eq (by ring)
  refine le_trans ?_ (Finset.sum_le_sum fun o _ => step o)
  rw [← Fintype.prod_sum h]
  refine Finset.prod_le_prod ?_ ?_
  · intro k _
    unfold hfac
    split_ifs
    · exact nsq_nonneg _
    · change 0 ≤ wSucc x (Vp rq) r0 rq (N.rvOf fun j => (ui k).getD j.val false)
      rw [← first_run N hS hl rq (Vp rq) _ r0 h0 (ui k) (hlen k) rfl]
      have nnT : ∀ (f : ℕ) (rnd : Fin x.m) (A : x.Rr) (C : x.Zs) (ans : List Bits) (sk : Bits)
          (v : Qubits (n1 x S nrv) → ℂ), 0 ≤ Tc N hS hl rq (Vp rq) (ui k) f rnd A C ans sk v := by
        intro f
        induction f with
        | zero => intros; simp [Tc]
        | succ f ih =>
          intro rnd A C ans sk v
          rw [Tc]
          refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun c _ => ?_
          dsimp only
          split_ifs
          · exact ih _ _ _ _ _ _
          · refine mul_nonneg ?_ (nsq_nonneg _)
            unfold Vp
            split_ifs <;> norm_num
      exact nnT _ _ _ _ _ _ _
    · exact zero_le_one
  · intro k _
    have hzl : (zeros (x.E.skLen x.lam)).length = x.E.skLen x.lam := by simp [zeros]
    have hsk : skH x [] = zeros (x.E.skLen x.lam) := rfl
    unfold hfac
    by_cases hki : (k : ℕ) < i
    · rw [if_pos hki]
      refine le_of_eq ?_
      obtain ⟨w, hw⟩ := outW1_head (x := x) (S := S) (nrv := nrv) r0
      have e1 : ∑ c, h k c = nsq (outcomeProj [iw x S nrv (.inr (aF r0 0))] [false] *ᵥ W k) := by
        simp only [hh, if_pos hki, hP]
        rw [hw]
        exact nsq_proj_head _ w (by rw [← hw]; exact length_outW1 _) false (W k)
      rw [e1]
      simp only [hW, hsk]
      exact (fail_run N hS hl _ r0 h0 (ui k) (hlen k) rfl (qH rq []) hq).symm
    · rw [if_neg hki]
      by_cases e : k = i
      · rw [if_pos e]
        have e1 : ∑ c, h k c
            = T2 N hS hl rq (ui i) x.m r0 [] (init1 x S nrv) := by
          obtain ⟨f, hm⟩ : ∃ f, x.m = f + 1 := ⟨x.m - 1, by have := hS.rounds; omega⟩
          have hf : x.m - 1 = f := by omega
          have key : ∀ g, g = f + 1 → ∑ c, h k c
              = T2 N hS hl rq (ui i) g r0 [] (init1 x S nrv) := by
            rintro g rfl
            rw [T2]
            refine Finset.sum_congr rfl fun c _ => ?_
            simp only [hh, if_neg hki, if_pos e, hf]
            refine if_congr ⟨fun a _ => a, fun a => a h0⟩ ?_ rfl
            unfold Rc
            simp only [hP, hW, e]
          exact key _ hm
        rw [e1, e]
        change wSucc x (Vp rq) r0 rq (N.rvOf fun j => (ui i).getD j.val false) ≤ _
        rw [← first_run N hS hl rq (Vp rq) _ r0 h0 (ui i) (hlen i) rfl]
        have hAg : Agree (x := x) [] r0 (fun _ _ => false) (fun _ _ => false) :=
          ⟨h0.symm, fun l h => by omega, fun l h => by omega⟩
        exact Tc_le_T2 N hS hl rq (ui i) x.m r0 (by omega) _ _ [] _ hAg
      · rw [if_neg e]
        refine le_of_eq ?_
        simp only [hh, if_neg hki, if_neg e, hP]
        rw [nsq_proj_sum _ (length_outW1 _)]
        simp only [hW]
        rw [nsq_op, nsq_init hS]

/-! ### Averaging over the tape -/

lemma avg_rv (hbij : Function.Bijective N.rvOf) (g : x.RVer → ℝ) :
    avgCoins nrv (fun b => g (rvB nrv N b)) = avgR x g := by
  unfold avgCoins avgR
  have e : ∀ r : Qubits nrv, rvB nrv N (toBits r) = N.rvOf r := by
    intro r
    unfold rvB
    refine congrArg N.rvOf (funext fun k => ?_)
    rw [List.getD_eq_getElem _ _ (by simp [toBits])]
    simp [toBits]
  simp only [e]
  have c : Fintype.card x.RVer = 2 ^ nrv := by
    rw [← Fintype.card_of_bijective hbij]
    simp
  rw [c]
  congr 1
  · push_cast
    rfl
  · exact Fintype.sum_equiv (Equiv.ofBijective _ hbij) _ _ fun _ => rfl

lemma avgCoins_mono' (c : ℕ) (f g : Bits → ℝ) (h : ∀ b : Bits, b.length = c → f b ≤ g b) :
    avgCoins c f ≤ avgCoins c g := by
  unfold avgCoins
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => h _ (by simp [toBits])) ?_
  positivity

lemma avg_fac (hbij : Function.Bijective N.rvOf) (r0 : Fin x.m) :
    avgCoins (x.N * nrv) (fun u => ∑ i : Fin x.N, ∏ k : Fin x.N,
        hfac N rq r0 i k (coordCoins nrv k u))
      = ∑ i ∈ Finset.range x.N,
          avgR x (wFail x r0) ^ i * avgR x (wSucc x (Vp rq) r0 rq) := by
  rw [avgCoins_sum, ← Fin.sum_univ_eq_sum_range
    (fun i => avgR x (wFail x r0) ^ i * avgR x (wSucc x (Vp rq) r0 rq))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [avgCoins_prod nrv x.N (fun k b => hfac N rq r0 i k b)]
  have one : avgCoins nrv (fun _ => (1 : ℝ)) = 1 := by
    unfold avgCoins
    simp
  have each : ∀ k : Fin x.N, avgCoins nrv (fun b => hfac N rq r0 i k b)
      = if (k : ℕ) < i then avgR x (wFail x r0)
        else if k = i then avgR x (wSucc x (Vp rq) r0 rq) else 1 := by
    intro k
    unfold hfac
    split_ifs
    · exact avg_rv N hbij _
    · exact avg_rv N hbij _
    · exact one
  simp only [each]
  have split : ∀ k : Fin x.N, (if (k : ℕ) < i then avgR x (wFail x r0)
        else if k = i then avgR x (wSucc x (Vp rq) r0 rq) else 1)
      = (if k < i then avgR x (wFail x r0) else 1)
        * (if k = i then avgR x (wSucc x (Vp rq) r0 rq) else 1) := by
    intro k
    by_cases h1 : (k : ℕ) < i
    · have h2 : k < i := h1
      rw [if_pos h1, if_pos h2, if_neg (ne_of_lt h2), mul_one]
    · have h2 : ¬ k < i := h1
      rw [if_neg h1, if_neg h2, one_mul]
  simp only [split]
  rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ i, if_pos (Finset.mem_univ i)]
  congr 1
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  congr 1
  have : (Finset.univ.filter fun k : Fin x.N => k < i) = Finset.Iio i := by
    ext k
    simp
  rw [this, Fin.card_Iio]

/-! ### The theorem for one security parameter -/

include N hS hl in
lemma accept_ge (hbij : Function.Bijective N.rvOf) (r0 : Fin x.m) (h0 : (r0 : ℕ) = 0)
    (V : x.Out → ℝ)
    (hV : ∀ (rq : Qubits (x.V.coins x.lam)) (rv : x.RVer) (A : x.Rr) (E : x.Ee) (C : x.Zs),
      V (rq, rv, A, E, C) = Vp rq A C) :
    ∑ o : x.Out, x.hybrid .h0 r0 (some o) * V o ≤ (Aof N hS hl).acceptProb x.V x.lam := by
  have lhs : ∑ o : x.Out, x.hybrid .h0 r0 (some o) * V o
      = ((2 : ℝ) ^ x.V.coins x.lam)⁻¹ * ∑ rq : Qubits (x.V.coins x.lam),
          ∑ i ∈ Finset.range x.N,
            avgR x (wFail x r0) ^ i * avgR x (wSucc x (Vp rq) r0 rq) := by
    show succL x V (x.hybrid .h0 r0) = _
    unfold RedCtx.hybrid
    rw [succL_smul, succL_sum]
    refine congrArg _ (Finset.sum_congr rfl fun rq _ => ?_)
    exact attempts_succL x V (Vp rq) r0 rq (hV rq) x.N
  rw [lhs, accept_eq_sum]
  unfold avgCoins
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun rq _ => ?_) (by positivity)
  change _ ≤ avgCoins (x.N * nrv) (fun u => ∑ f : (Aof N hS hl).Outcomes x.m,
    if x.V.verdict x.lam (toBits rq) (transcriptOf
        ((Aof N hS hl).run (x.V.query x.lam (toBits rq)) u ((Aof N hS hl).outcomeList f))) = true
    then ‖((Aof N hS hl).run (x.V.query x.lam (toBits rq)) u
        ((Aof N hS hl).outcomeList f)).ket‖ ^ 2 else 0)
  rw [← avg_fac N rq hbij r0]
  refine avgCoins_mono' _ _ _ fun u hu => ?_
  refine (first_ge N hS hl rq u hu r0 h0).trans (le_of_eq ?_)
  exact (sum_peel (nextSt N hS hl rq u) (Fin_ N hS hl rq) x.m
    (fun j => (Aof N hS hl).outLen j) (st0 N hS hl)).symm

end TightPQRepetition.Main.Dev.T51Q
end

section
set_option autoImplicit false

/-! Lemma 5.4: assembly. -/

namespace TightPQRepetition.Main.Dev.L54

open QAlgorithms Matrix TightPQRepetition.Main TightPQRepetition.Main.Dev.Circ
  TightPQRepetition.Main.Dev.Rev TightPQRepetition.Main.Dev.Prob
  TightPQRepetition.Main.Dev.L56
open scoped ComplexConjugate Classical ComplexOrder

/-! ### The encrypted state is the state of the sampler -/

section Sampler

variable (x : RedCtx)

variable {c0 : ℝ} (h : x.Standing c0) (hd : ℕ → Bits)
  (hhd : (hd x.lam).length = x.V.qLen x.lam 0)

end Sampler

/-! ### The oracle circuit of one attempt -/

section Orac

variable (x : RedCtx) (S : ℕ) (rv : x.RVer) (N : Nets x S rv)

/-! ### The distinguisher for the first test -/

end Orac

end TightPQRepetition.Main.Dev.L54
end

section
set_option autoImplicit false

/-! Lemma 5.4: the families and the conclusion. -/

namespace TightPQRepetition.Main.Dev.L54

open QAlgorithms Matrix TightPQRepetition.Main TightPQRepetition.Main.Dev.Circ
  TightPQRepetition.Main.Dev.Rev TightPQRepetition.Main.Dev.Prob
  TightPQRepetition.Main.Dev.L56 TightPQRepetition.Main.Dev.L37
open scoped ComplexConjugate Classical ComplexOrder

/-! ### Elementary facts -/

lemma prog_length (p : RotationProgram) : p.length = p.callsA + p.callsB + p.gates := by
  unfold RotationProgram.callsA RotationProgram.callsB RotationProgram.gates
  induction p with
  | nil => rfl
  | cons i p ih =>
    cases i <;> simp [List.countP_cons] <;> omega

/-! ### Changing the sampler of the indistinguishability -/

section Indist

variable (E : EncScheme) (V : Verifier) (hE : E.IsEfficient) (hV : V.IsEfficient)

end Indist

/-! ### The main statement -/

lemma queryF_eq (x : RedCtx) (rv : x.RVer) (l : ℕ) (e : Bits) (w : x.Wq) :
    queryF x.E x.V (fun _ => x.B) (fun _ => x.k') x.lam rv l e (toBits w)
      = x.fullQuery rv e l w := by
  unfold queryF RedCtx.fullQuery
  congr 2
  refine congrArg List.ofFn (funext fun i => ?_)
  unfold imF RedCtx.internalMsg
  simp only [zAt_eq]
  rfl

end TightPQRepetition.Main.Dev.L54

namespace TightPQRepetition.Main

open QAlgorithms Matrix TightPQRepetition.Main.Dev.Circ TightPQRepetition.Main.Dev.L56
  TightPQRepetition.Main.Dev.L54
open scoped ComplexConjugate Classical ComplexOrder

end TightPQRepetition.Main

end

section
set_option autoImplicit false

/-! Algorithm 1: polynomial-size netlists for the joint query, the acceptance test and the message
registers, with the coins of the internal verifiers as inputs. -/

namespace TightPQRepetition.Main.Dev.T51N2

open QAlgorithms TightPQRepetition.Main TightPQRepetition.Main.Dev.Circ
  TightPQRepetition.Main.Dev.L37 TightPQRepetition.Main.PreImpl TightPQRepetition.Main.Dev.L54

/-- The coins of the internal verifiers read from one string. -/
def rvS (c k : ℕ) (s : Bits) : Fin k → Qubits c := fun i => ofBits c (coordCoins c i s)

lemma toBits_ofBits' (c : ℕ) (b : Bits) (h : b.length = c) : toBits (ofBits c b) = b := by
  refine List.ext_getElem (by simp [toBits, h]) fun k h1 h2 => ?_
  simp only [toBits, ofBits, List.getElem_ofFn]
  exact List.getD_eq_getElem _ _ h2

lemma toBits_rvS (c k : ℕ) (s : Bits) (h : s.length = k * c) (i : Fin k) :
    toBits (rvS c k s i) = coordCoins c i s :=
  toBits_ofBits' c _ (TightPQRepetition.Main.Dev.L35.length_chunk k c s h i i.2)

lemma zz_append (B : Strategy) (w r : Bits) (h : w.length = B.n) (a : ℕ) :
    zz B (w ++ r) a = zz B w a := by
  unfold zz
  refine List.map_congr_left fun j _ => ?_
  exact List.getD_append _ _ _ _ (by rw [h]; exact j.2)

variable (E : EncScheme) (V : Verifier) (hE : E.IsEfficient) (hV : V.IsEfficient)
variable (B : ℕ → Strategy) (k' t' : ℕ → ℕ)

lemma imF_append (lam : ℕ) (rc : Bits) (i l : ℕ) (w r : Bits) (h : w.length = (B lam).n) :
    imF E V B lam rc i l (w ++ r) = imF E V B lam rc i l w := by
  unfold imF
  simp only [zz_append (B lam) w r h]

/-- Length of the coins of the internal verifiers. -/
def nR (lam : ℕ) : ℕ := (k' lam - 1) * (hatV E V).coins lam

include hE hV in
lemma pb_nR (hk : PolyBound k') {I : Type} {z lam : I → ℕ} (hlam : PB z lam) :
    PB z (fun i => nR E V k' (lam i)) :=
  PB.mul (PB.le (pb_k hk hlam) fun _ => Nat.sub_le _ _) (pb_hcoins E V hE hV hlam)

include hE hV in
/-- The netlist of the joint query. -/
lemma query_net' (hB : PolyBound fun lam => (B lam).size) (hk : PolyBound k') :
    ∃ T : ℕ → ℕ, PolyBound T ∧ ∀ (lam : ℕ) (l : Fin (V.rounds lam)),
      ∃ G : (ℕ → Bool) → List Bool, Net G (T lam) ∧
        ∀ y : Bits, y.length = eL E V lam l + (B lam).n + nR E V k' lam →
          G (inp y) = List.ofFn fun p : Fin ((B lam).stepAt l).inW.length =>
            (queryF E V B k' lam
              (rvS ((hatV E V).coins lam) (k' lam - 1) (y.drop (eL E V lam l + (B lam).n))) l
              (y.take (eL E V lam l)) (y.drop (eL E V lam l))).getD p false := by
  let I := Σ lam : ℕ, Fin (V.rounds lam)
  let z : I → ℕ := fun i => i.1
  let lam : I → ℕ := fun i => i.1
  let l : I → ℕ := fun i => i.2.val
  let n : I → ℕ := fun i => eL E V i.1 i.2 + (B i.1).n + nR E V k' i.1
  have hlam : PB z lam := PB.self z
  have hm : PB z (fun i => V.rounds (lam i)) := pb_rounds V hV hlam
  have hl : PB z l := PB.le hm fun i => le_of_lt i.2.2
  have hsize : PB z (fun i => (B (lam i)).size) := PB.polyBound hB hlam fun _ => le_rfl
  have hel : PB z (fun i => eL E V (lam i) (l i)) := pb_eL E V hE hV hlam hl
  have hn : PB z n := PB.add (PB.add hel (PB.le hsize fun i => n_le_size _))
    (pb_nR E V hE hV k' hk hlam)
  let D : I → Dom := fun i => Dom.str (n i)
  have hnD : PB z (fun i => (D i).n) := hn
  have hin : PS D z (fun _ a => a.1) := PS.input hn
  have heS : PS D z (fun i a => a.1.take (eL E V (lam i) (l i))) :=
    PS.take hin (fun i => eL E V (lam i) (l i))
  have hwS : PS D z (fun i a => a.1.drop (eL E V (lam i) (l i))) :=
    PS.drop hin (fun i => eL E V (lam i) (l i))
  have hrS : PS D z (fun i a => a.1.drop (eL E V (lam i) (l i) + (B (lam i)).n)) :=
    PS.drop hin (fun i => eL E V (lam i) (l i) + (B (lam i)).n)
  have hk1 : PB z (fun i => k' (lam i) - 1) :=
    PB.le (pb_k hk hlam) fun i => Nat.sub_le _ _
  -- the internal messages
  have hr : PS (fun y : Σ i, Fin (k' (lam i) - 1) => D y.1) (fun y => z y.1)
      (fun y a => coordCoins ((hatV E V).coins (lam y.1)) y.2.val
        (a.1.drop (eL E V (lam y.1) (l y.1) + (B (lam y.1)).n))) :=
    PS.take (PS.drop (PS.sg (T := fun i => k' (lam i) - 1) hrS)
      (fun y => y.2.val * (hatV E V).coins (lam y.1))) (fun y => (hatV E V).coins (lam y.1))
  have him := imF_PS E V hE hV B (D := fun y : Σ i, Fin (k' (lam i) - 1) => D y.1)
    (z := fun y => z y.1) (pb_sg hnD) (lam := fun y => lam y.1) (i := fun y => y.2.val)
    (l := fun y => l y.1) (pb_sg hlam) (pb_idx hk1) (pb_sg hl) (pb_sg hsize)
    (rS := fun y a => coordCoins ((hatV E V).coins (lam y.1)) y.2.val
        (a.1.drop (eL E V (lam y.1) (l y.1) + (B (lam y.1)).n)))
    (wS := fun y a => a.1.drop (eL E V (lam y.1) (l y.1)))
    hr (PS.sg (T := fun i => k' (lam i) - 1) hwS)
  have hc := PS.concat hnD hk1 (f := fun i j a => TightPQRepetition.Main.packOne
    (imF E V B (lam i) (coordCoins ((hatV E V).coins (lam i)) j
      (a.1.drop (eL E V (lam i) (l i) + (B (lam i)).n))) j (l i)
      (a.1.drop (eL E V (lam i) (l i))))) (PS.packOne him)
  have hq : PS D z (fun i a => queryF E V B k' i.1
      (rvS ((hatV E V).coins i.1) (k' i.1 - 1) (a.1.drop (eL E V i.1 i.2 + (B i.1).n))) i.2
      (a.1.take (eL E V (lam i) (l i))) (a.1.drop (eL E V (lam i) (l i)))) := by
    refine (PS.append (PS.packOne heS) hc).congr fun i a => ?_
    unfold queryF
    set s := a.1.drop (eL E V i.1 i.2 + (B i.1).n) with hs
    have hsl : s.length = (k' i.1 - 1) * (hatV E V).coins i.1 := by
      have ha : a.1.length = n i := a.2
      rw [hs, List.length_drop, ha]
      show n i - _ = nR E V k' i.1
      simp only [n]
      omega
    have : (List.ofFn fun j : Fin (k' i.1 - 1) => imF E V B i.1
          (toBits (rvS ((hatV E V).coins i.1) (k' i.1 - 1) s j)) j i.2
          (a.1.drop (eL E V (lam i) (l i))))
        = (List.range (k' i.1 - 1)).map fun j => imF E V B (lam i)
          (coordCoins ((hatV E V).coins (lam i)) j s) j (l i)
          (a.1.drop (eL E V (lam i) (l i))) := by
      refine List.ext_getElem (by simp) fun j h1 h2 => ?_
      have hj : j < k' i.1 - 1 := by simpa using h1
      simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
      rw [toBits_rvS _ _ _ hsl]
    rw [this, pack_cons, pack_map_range]
  obtain ⟨Mb, s, _, hs, kq⟩ := hq
  have hM : PB z (fun i => ((B i.1).stepAt i.2).inW.length) :=
    PB.le hsize fun i => by
      show ((B i.1).stepAt i.2).inW.length ≤ (B i.1).size
      have := step_sizes (B i.1) i.2
      omega
  obtain ⟨T, hT, hTb⟩ := PB.uniform (PB.mul hM hs)
  refine ⟨T, hT, fun lam0 l0 => ?_⟩
  let i : I := ⟨lam0, l0⟩
  obtain ⟨F, hF, hFv⟩ := net_joint (D := D i) ((B lam0).stepAt l0).inW.length
    (fun p a => (queryF E V B k' lam0
      (rvS ((hatV E V).coins lam0) (k' lam0 - 1) (a.1.drop (eL E V lam0 l0 + (B lam0).n))) l0
      (a.1.take (eL E V lam0 l0))
      (a.1.drop (eL E V lam0 l0))).getD p false) (s i) (fun p _ => ((kq i).2 p).2)
  exact ⟨F, hF.mono (hTb i), fun y hy => hFv ⟨y, hy⟩⟩

include hE hV in
/-- The netlist of the acceptance test of the other coordinates. -/
lemma acc_net' (hB : PolyBound fun lam => (B lam).size) (hk : PolyBound k') :
    ∃ T : ℕ → ℕ, PolyBound T ∧ ∀ (lam : ℕ),
      ∃ G : (ℕ → Bool) → List Bool, Net G (T lam) ∧
        ∀ y : Bits, y.length = (B lam).n + nR E V k' lam → G (inp y)
          = [accF E V B k' t' lam
              (rvS ((hatV E V).coins lam) (k' lam - 1) (y.drop (B lam).n)) y] := by
  let I := ℕ
  let z : I → ℕ := fun i => i
  let lam : I → ℕ := fun i => i
  let n : I → ℕ := fun i => (B i).n + nR E V k' i
  have hlam : PB z lam := PB.self z
  have hm : PB z (fun i => V.rounds (lam i)) := pb_rounds V hV hlam
  have hsize : PB z (fun i => (B (lam i)).size) := PB.polyBound hB hlam fun _ => le_rfl
  have hn : PB z n := PB.add (PB.le hsize fun i => n_le_size _) (pb_nR E V hE hV k' hk hlam)
  let D : I → Dom := fun i => Dom.str (n i)
  have hnD : PB z (fun i => (D i).n) := hn
  have hin : PS D z (fun _ a => a.1) := PS.input hn
  have hrS : PS D z (fun i a => a.1.drop (B (lam i)).n) :=
    PS.drop hin (fun i => (B (lam i)).n)
  have hk1 : PB z (fun i => k' (lam i) - 1) :=
    PB.le (pb_k hk hlam) fun i => Nat.sub_le _ _
  have hW : PB z (fun i => (hatV E V).coins (lam i)) := pb_hcoins E V hE hV hlam
  let J := Σ i : I, Fin (k' (lam i) - 1)
  let DJ : J → Dom := fun y => D y.1
  let zJ : J → ℕ := fun y => z y.1
  have hnJ : PB zJ (fun y => (DJ y).n) := pb_sg hnD
  have hj : PB zJ (fun y => y.2.val + 1) := PB.add (pb_idx hk1) (PB.const _ 1)
  let ix : J → PreIndex := fun y => ⟨y.1, 0, 0, 0⟩
  let rc : (y : J) → (DJ y).α → Bits := fun y a =>
    coordCoins ((hatV E V).coins y.1) y.2.val (a.1.drop (B y.1).n)
  let rr : (y : J) → (DJ y).α → Bits := fun y a =>
    zeros ((y.2.val + 1) * (hatV E V).coins y.1) ++ rc y a
  have hr : PS DJ zJ rr := by
    refine PS.append ?_ (PS.take (PS.drop (PS.sg (T := fun i => k' (lam i) - 1) hrS)
      (fun y => y.2.val * (hatV E V).coins y.1)) (fun y => (hatV E V).coins y.1))
    refine PS.const _ (M := fun y => (y.2.val + 1) * (hatV E V).coins y.1)
      (PB.mul hj (pb_sg (T := fun i => k' (lam i) - 1) hW)) fun y => ?_
    simp [zeros]
  have rc_len : ∀ (y : J) (a : (DJ y).α), (rc y a).length = (hatV E V).coins y.1 := by
    intro y a
    have ha : a.1.length = n y.1 := a.2
    refine TightPQRepetition.Main.Dev.L35.length_chunk (k' y.1 - 1) _ _ ?_ _ y.2.2
    rw [List.length_drop, ha]
    show n y.1 - _ = nR E V k' y.1
    simp only [n]
    omega
  -- the answers
  have hmJ : PB zJ (fun y => V.rounds y.1) := pb_sg (T := fun i => k' (lam i) - 1) hm
  let K := Σ y : J, Fin (V.rounds y.1)
  have hnK : PB (fun x : K => zJ x.1) (fun x => (DJ x.1).n) := pb_sg hnJ
  have hout : PB (fun x : K => zJ x.1) (fun x => ((B x.1.1).stepAt x.2.val).outW.length) := by
    refine PB.le (pb_sg (T := fun y : J => V.rounds y.1)
      (pb_sg (T := fun i => k' (lam i) - 1) hsize)) fun x => ?_
    show _ ≤ (B x.1.1).size
    have := step_sizes (B x.1.1) x.2.val
    omega
  have hz := zz_PS B (D := fun x : K => DJ x.1) (z := fun x => zJ x.1) hnK
    (lam := fun x => x.1.1) (a := fun x => x.2.val) hout (wS := fun _ a => a.1)
    (PS.sg (T := fun y : J => V.rounds y.1) (PS.sg (T := fun i => k' (lam i) - 1) hin))
  have hA := PS.concat hnJ hmJ (f := fun y l a => TightPQRepetition.Main.packOne
    (zz (B y.1) a.1 l)) (PS.packOne hz)
  have hacc := accJ_PS E V hE hV (D := DJ) (z := zJ) hnJ ix
    (pb_sg (T := fun i => k' (lam i) - 1) hlam) (j := fun y => y.2.val + 1) hj hr hA
  -- the value of `accJ`
  have val : ∀ (y : J) (a : (DJ y).α),
      accJ E V (ix y) (y.2.val + 1) (rr y a)
        ((List.range (V.rounds y.1)).flatMap fun l => TightPQRepetition.Main.packOne
          (zz (B y.1) a.1 l))
      = (hatV E V).verdict y.1 (rc y a)
          ((List.range (V.rounds y.1)).map fun l =>
            (imF E V B y.1 (rc y a) y.2 l a.1,
              coordMsg (y.2.val + 1) (zz (B y.1) a.1 l))) := by
    intro y a
    have hc : coordCoins (wI E V (ix y)) (y.2.val + 1) (rr y a) = rc y a := by
      have hw : wI E V (ix y) = (hatV E V).coins y.1 := rfl
      unfold coordCoins
      rw [hw]
      simp only [rr]
      rw [List.drop_left' (by simp [zeros]), List.take_of_length_le (le_of_eq (rc_len y a))]
    unfold accJ
    rw [hc]
    have vs : ∀ τ τ' : List (Bits × Bits), τ.map Prod.snd = τ'.map Prod.snd →
        (hatV E V).verdict y.1 (rc y a) τ = (hatV E V).verdict y.1 (rc y a) τ' := by
      intro τ τ' h
      have hlen : τ.length = τ'.length := by simpa using congrArg List.length h
      simp only [hatV, h, hlen]
    refine vs _ _ ?_
    unfold tauOf
    rw [List.map_map, List.map_map]
    refine List.map_congr_left fun l hl => ?_
    have hl' := List.mem_range.1 hl
    show coordMsg (y.2.val + 1) _ = coordMsg (y.2.val + 1) (zz (B y.1) a.1 l)
    rw [← pack_map_range, unpack_pack]
    simp [ix, hl']
  -- counting
  let rci : (i : I) → ℕ → (D i).α → Bits := fun i j a =>
    coordCoins ((hatV E V).coins i) j (a.1.drop (B i).n)
  let p : (i : I) → ℕ → (D i).α → Bool := fun i j a =>
    (hatV E V).verdict i (rci i j a)
      ((List.range (V.rounds i)).map fun l =>
        (imF E V B i (rci i j a) j l a.1, coordMsg (j + 1) (zz (B i) a.1 l)))
  have hp : PBl DJ zJ (fun y a => p y.1 y.2.val a) := by
    refine hacc.congr fun y a => ?_
    exact (val y a).symm
  have hcnt := count_PS (D := D) (z := z) hnD hk1 p hp
  have hlen := PS.isLen hcnt (fun i => t' (lam i) - 1)
  have hfin : PBl D z (fun i a => accF E V B k' t' i
      (rvS ((hatV E V).coins i) (k' i - 1) (a.1.drop (B i).n)) a.1) := by
    refine (PBl.and (PBl.const (D := D) (z := z) (fun i => decide (0 < t' i))) hlen).congr
      fun i a => ?_
    have hsl : (a.1.drop (B i).n).length = (k' i - 1) * (hatV E V).coins i := by
      have ha : a.1.length = n i := a.2
      rw [List.length_drop, ha]
      show n i - _ = nR E V k' i
      simp only [n]
      omega
    have hc : countF E V B k' i (rvS ((hatV E V).coins i) (k' i - 1) (a.1.drop (B i).n)) a.1
        = (List.range (k' i - 1)).countP (fun j => p i j a) := by
      unfold countF
      rw [show List.range (k' i - 1) = (List.finRange (k' i - 1)).map Fin.val from
        List.map_coe_finRange_eq_range.symm, List.countP_map]
      refine List.countP_congr fun j _ => ?_
      simp only [Function.comp, p, rci, toBits_rvS _ _ _ hsl]
    unfold accF
    rw [hc, List.length_replicate]
    change decide _ = (decide (0 < t' i) &&
      decide ((List.range (k' i - 1)).countP (fun j => p i j a) = t' i - 1))
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    omega
  obtain ⟨s, hs, kk⟩ := hfin
  obtain ⟨T, hT, hTb⟩ := PB.uniform hs
  refine ⟨T, hT, fun lam0 => ?_⟩
  obtain ⟨F, hF, hFv⟩ := kk lam0
  exact ⟨F, hF.mono (hTb lam0), fun y hy => hFv ⟨y, hy⟩⟩

/-! ### The message registers -/

include hE in
lemma pb_skLen {I : Type} {z lam : I → ℕ} (hlam : PB z lam) : PB z (fun i => E.skLen (lam i)) :=
  PB.polyBound hE.2.1 hlam fun _ => le_rfl

lemma blockLen_le_chain (lam l : ℕ) (h : l < V.rounds lam) :
    blockLen E V lam l ≤ chainCoins E V lam := by
  have e : blocksBefore E V lam (l + 1) = blocksBefore E V lam l + blockLen E V lam l := by
    unfold blocksBefore
    rw [List.range_succ, List.map_append, List.sum_append]
    simp
  have mono : ∀ a b, a ≤ b → blocksBefore E V lam a ≤ blocksBefore E V lam b := by
    intro a b hab
    induction hab with
    | refl => exact le_rfl
    | step _ ih =>
      refine ih.trans ?_
      unfold blocksBefore
      rw [List.range_succ, List.map_append, List.sum_append]
      exact Nat.le_add_right _ _
  have := mono (l + 1) (V.rounds lam) h
  unfold chainCoins
  omega

/-- The key of a block. -/
def skB (lam : ℕ) (b : Bits) : Bits := (E.gen lam (genPart E lam b)).2

/-- The message that `E_l` holds, from the previous key, the plaintext of round `rnd`, and the
coins of rounds `l` and `l - 1`. -/
def msgR (lam rnd l : ℕ) (d : Bool) (pr h Ra Rb : Bits) : Bits :=
  hatMessage E V lam l Ra
    (if l = rnd then (if d then zeros (V.qLen lam rnd) else h) else zeros (V.qLen lam l))
    (if l = rnd then pr else skB E lam Rb)

include hE hV in
/-- The netlist of the message registers. -/
lemma msg_net :
    ∃ T : ℕ → ℕ, PolyBound T ∧ ∀ (lam : ℕ) (rnd l : Fin (V.rounds lam)) (d : Bool) (q3 : ℕ),
      q3 ≤ chainCoins E V lam →
      ∃ G : (ℕ → Bool) → List Bool, Net G (T lam) ∧
        ∀ y : Bits, y.length = E.skLen lam + V.qLen lam rnd + blockLen E V lam l + q3 →
          G (inp y) = List.ofFn fun p : Fin (eL E V lam l) =>
            (msgR E V lam rnd l d (y.take (E.skLen lam))
              ((y.drop (E.skLen lam)).take (V.qLen lam rnd))
              ((y.drop (E.skLen lam + V.qLen lam rnd)).take (blockLen E V lam l))
              (y.drop (E.skLen lam + V.qLen lam rnd + blockLen E V lam l))).getD p false := by
  let I := Σ lam : ℕ, (Fin (V.rounds lam) × Fin (V.rounds lam) × Bool ×
    {q3 : ℕ // q3 ≤ chainCoins E V lam})
  let z : I → ℕ := fun i => i.1
  let lam : I → ℕ := fun i => i.1
  let rnd : I → ℕ := fun i => i.2.1.val
  let l : I → ℕ := fun i => i.2.2.1.val
  let d : I → Bool := fun i => i.2.2.2.1
  let q3 : I → ℕ := fun i => i.2.2.2.2.1
  let n : I → ℕ := fun i => E.skLen (lam i) + V.qLen (lam i) (rnd i)
    + blockLen E V (lam i) (l i) + q3 i
  have hlam : PB z lam := PB.self z
  have hm : PB z (fun i => V.rounds (lam i)) := pb_rounds V hV hlam
  have hrnd : PB z rnd := PB.le hm fun i => le_of_lt i.2.1.2
  have hl : PB z l := PB.le hm fun i => le_of_lt i.2.2.1.2
  have hsk := pb_skLen E hE hlam
  obtain ⟨sq, hsq, hq⟩ := qLen_bound V hV
  have hql : ∀ j : I → ℕ, PB z j → PB z (fun i => V.qLen (lam i) (j i)) := fun j hj =>
    PB.polyBound hsq (PB.add hlam hj) fun i => hq _ _
  have hch := pb_chain E V hV hE hlam
  have hbl : PB z (fun i => blockLen E V (lam i) (l i)) :=
    PB.le hch fun i => blockLen_le_chain E V _ _ i.2.2.1.2
  have hq3 : PB z q3 := PB.le hch fun i => i.2.2.2.2.2
  have hn : PB z n := PB.add (PB.add (PB.add hsk (hql rnd hrnd)) hbl) hq3
  let D : I → Dom := fun i => Dom.str (n i)
  have hnD : PB z (fun i => (D i).n) := hn
  have hin : PS D z (fun _ a => a.1) := PS.input hn
  have hpr : PS D z (fun i a => a.1.take (E.skLen (lam i))) :=
    PS.take hin (fun i => E.skLen (lam i))
  have hh : PS D z (fun i a => (a.1.drop (E.skLen (lam i))).take (V.qLen (lam i) (rnd i))) :=
    PS.take (PS.drop hin (fun i => E.skLen (lam i))) (fun i => V.qLen (lam i) (rnd i))
  have hRa : PS D z (fun i a => (a.1.drop (E.skLen (lam i) + V.qLen (lam i) (rnd i))).take
      (blockLen E V (lam i) (l i))) :=
    PS.take (PS.drop hin (fun i => E.skLen (lam i) + V.qLen (lam i) (rnd i)))
      (fun i => blockLen E V (lam i) (l i))
  have hRb : PS D z (fun i a => a.1.drop (E.skLen (lam i) + V.qLen (lam i) (rnd i)
      + blockLen E V (lam i) (l i))) :=
    PS.drop hin (fun i => E.skLen (lam i) + V.qLen (lam i) (rnd i) + blockLen E V (lam i) (l i))
  have hgen : ∀ (f : ∀ i, (D i).α → Bits), PS D z f → ∀ k : ℕ,
      PS D z (fun i a => (unpack (pack [(E.gen (lam i) (genPart E (lam i) (f i a))).1,
        (E.gen (lam i) (genPart E (lam i) (f i a))).2])).getD k []) := fun f hf k =>
    PS.item hnD (gen_PS E hE hlam (PS.take hf (fun i => E.genCoins (lam i))))
      (k := fun _ => k) (PB.const _ k)
  have hpk := (hgen _ hRa 0).congr
    (g := fun i (a : (D i).α) => (E.gen (lam i) (genPart E (lam i)
      ((a.1.drop (E.skLen (lam i) + V.qLen (lam i) (rnd i))).take
        (blockLen E V (lam i) (l i))))).1) fun i a => by rw [unpack_pack]; rfl
  have hskb := (hgen _ hRb 1).congr
    (g := fun i (a : (D i).α) => skB E (lam i) (a.1.drop (E.skLen (lam i) + V.qLen (lam i) (rnd i)
      + blockLen E V (lam i) (l i)))) fun i a => by rw [unpack_pack]; rfl
  have hzr : ∀ j : I → ℕ, PB z j → PS D z (fun i _ => zeros (V.qLen (lam i) (j i))) :=
    fun j hj => PS.const _ (M := fun i => V.qLen (lam i) (j i)) (hql j hj) fun i => by
      simp [zeros]
  have hP := PS.ite (PBl.const (D := D) (z := z) (fun i => decide (l i = rnd i)))
    (PS.ite (PBl.const (D := D) (z := z) (fun i => d i)) (hzr rnd hrnd) hh) (hzr l hl)
  have hSK := PS.ite (PBl.const (D := D) (z := z) (fun i => decide (l i = rnd i))) hpr hskb
  have hencP := PS.take (PS.drop hRa (fun i => E.genCoins (lam i)))
    (fun i => E.encCoins (lam i) (V.qLen (lam i) (l i)))
  have hskP := PS.drop hRa (fun i => E.genCoins (lam i) + E.encCoins (lam i) (V.qLen (lam i) (l i)))
  have h3 := PS.ite (PBl.const (D := D) (z := z) (fun i => decide (l i = 0))) PS.nil
    (enc_PS E hE hlam hpk hSK hskP)
  have all := PS.append (PS.append (PS.packOne hpk)
    (PS.packOne (enc_PS E hE hlam hpk hP hencP))) (PS.packOne h3)
  have hmsg : PS D z (fun i a => msgR E V (lam i) (rnd i) (l i) (d i)
      (a.1.take (E.skLen (lam i)))
      ((a.1.drop (E.skLen (lam i))).take (V.qLen (lam i) (rnd i)))
      ((a.1.drop (E.skLen (lam i) + V.qLen (lam i) (rnd i))).take (blockLen E V (lam i) (l i)))
      (a.1.drop (E.skLen (lam i) + V.qLen (lam i) (rnd i) + blockLen E V (lam i) (l i)))) := by
    refine all.congr fun i a => ?_
    unfold msgR hatMessage encPart skEncPart
    simp only [pack, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc,
      decide_eq_true_eq]
  obtain ⟨Mb, s, _, hs, kq⟩ := hmsg
  have hM : PB z (fun i => eL E V (lam i) (l i)) := pb_eL E V hE hV hlam hl
  obtain ⟨T, hT, hTb⟩ := PB.uniform (PB.mul hM hs)
  refine ⟨T, hT, fun lam0 rnd0 l0 d0 q30 hq30 => ?_⟩
  let i : I := ⟨lam0, rnd0, l0, d0, ⟨q30, hq30⟩⟩
  obtain ⟨F, hF, hFv⟩ := net_joint (D := D i) (eL E V lam0 l0)
    (fun p a => (msgR E V lam0 rnd0 l0 d0 (a.1.take (E.skLen lam0))
      ((a.1.drop (E.skLen lam0)).take (V.qLen lam0 rnd0))
      ((a.1.drop (E.skLen lam0 + V.qLen lam0 rnd0)).take (blockLen E V lam0 l0))
      (a.1.drop (E.skLen lam0 + V.qLen lam0 rnd0 + blockLen E V lam0 l0))).getD p false) (s i)
    (fun p _ => ((kq i).2 p).2)
  exact ⟨F, hF.mono (hTb i), fun y hy => hFv ⟨y, hy⟩⟩

end TightPQRepetition.Main.Dev.T51N2
end

section
set_option autoImplicit false

/-! The three statements to which Theorem 5.1 is reduced in `T51.lean`. Each uses published
definitions only.

Warning on the published `IsHybridFamily`: it asks both `IsQPT B` (whose controllers have
bounded output) and `Standing.normal` (`toCore j v = (unpack v).getLastD []` for every `v`), which
contradict each other (`T51.isHybridFamily_false`). So the hypothesis on `B` here is: valid,
polynomial size, and `Standing` at every `lam`. -/

namespace TightPQRepetition.Main.Dev.T51

open QAlgorithms TightPQRepetition.Main

end TightPQRepetition.Main.Dev.T51
end

section
set_option autoImplicit false

/-! Lemma 5.4 with the hypothesis on `B` it actually uses: valid, polynomial size, normal form.
(The published form asks `IsHybridFamily`, which is contradictory.) The proof is that of
`L54Main`, with only the header changed. -/

namespace TightPQRepetition.Main.Dev.T51

open QAlgorithms Matrix TightPQRepetition.Main TightPQRepetition.Main.Dev.Circ
  TightPQRepetition.Main.Dev.L56 TightPQRepetition.Main.Dev.L54
open scoped ComplexConjugate Classical ComplexOrder

end TightPQRepetition.Main.Dev.T51
end

section
set_option autoImplicit false

namespace TightPQRepetition.Main.Dev.L58

open QAlgorithms TightPQRepetition.Main

/-! ### Binomial tails -/

/-! ### Event probabilities -/

/-! ### The hit-and-miss sampler -/

end TightPQRepetition.Main.Dev.L58

namespace TightPQRepetition.Main

open TightPQRepetition.Main.Dev.L58 QAlgorithms

end TightPQRepetition.Main

end

section
set_option autoImplicit false

/-! Theorem 5.1, reduced to the three statements of `T51Gaps.lean`. -/

namespace TightPQRepetition.Main.Dev.T51

open QAlgorithms Matrix TightPQRepetition.Main TightPQRepetition.Main.RedCtx
  TightPQRepetition.Main.Dev.L56 TightPQRepetition.Main.Dev.L54 TightPQRepetition.Main.Dev.L58
  TightPQRepetition.Main.Dev.Prob
open scoped ComplexConjugate ComplexOrder

/-! ### The published `IsHybridFamily` is contradictory -/

/-! ### The success probability read off a hybrid law -/

/-! ### Lemma 5.6 as a bound on the sum -/

/-! ### Verifiers that agree at one security parameter -/

/-! ### No rounds -/

/-! ### Assembly -/

lemma N_poly (E : EncScheme) (V : Verifier) (B : ℕ → Strategy) (k k' t' : ℕ → ℕ) (ν : ℕ → ℝ)
    (prog : ℝ → ℝ → RotationProgram) (hk : PolyBound k) (hν : InversePoly ν) :
    ∃ P : Polynomial ℕ, ∀ lam, (redCtx E V B k k' t' ν prog lam).N ≤ P.eval lam := by
  obtain ⟨hνpos, q, ⟨Q, hQ⟩, hqpos, hqν⟩ := hν
  obtain ⟨K, hK⟩ := hk
  refine ⟨20 * K * Polynomial.X * Q + 1, fun lam => ?_⟩
  show ⌈20 * (k lam : ℝ) * lam / ν lam⌉₊ ≤ _
  refine Nat.ceil_le.2 ?_
  have h1 : 20 * (k lam : ℝ) * lam / ν lam ≤ 20 * (k lam : ℝ) * lam * q lam := by
    have hq : (0 : ℝ) < q lam := by exact_mod_cast hqpos lam
    have h2 := hqν lam
    rw [div_le_iff₀ hq] at h2
    rw [div_le_iff₀ (hνpos lam)]
    have h3 : 0 ≤ 20 * (k lam : ℝ) * lam := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h2 h3]
  refine h1.trans ?_
  have h4 : 20 * k lam * lam * q lam
      ≤ (20 * K * Polynomial.X * Q + 1 : Polynomial ℕ).eval lam := by
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_ofNat]
    refine le_trans ?_ (Nat.le_succ _)
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl (hK lam)) le_rfl) (hQ lam)
  exact_mod_cast h4

end TightPQRepetition.Main.Dev.T51

namespace TightPQRepetition.Main

end TightPQRepetition.Main
end

section
set_option autoImplicit false

namespace TightPQRepetition.Main.Dev.Unwrap

open QAlgorithms TightPQRepetition.Main TightPQRepetition.Main.Dev.Circ

/-! ### `pack` / `unpack` -/

/-! ### The re-wrapping transducer

State: (the current item is a verifier message, the next bit is data). -/

/-! ### The first-item transducer -/

/-! ### The unwrapped strategy -/

end TightPQRepetition.Main.Dev.Unwrap
end

section
set_option autoImplicit false

instance : Nonempty TightPQRepetition.Main.PreOutput := ⟨⟨[], 0, fun _ => []⟩⟩

namespace TightPQRepetition.Main.Dev.Cor53

open QAlgorithms TightPQRepetition.Main Polynomial

lemma unpackAux_length (x cur : Bits) : ∀ y ∈ unpackAux x cur, y.length ≤ x.length + cur.length := by
  fun_induction unpackAux x cur with
  | case1 => simp
  | case2 rest cur ih =>
    intro y hy
    rcases List.mem_cons.1 hy with rfl | h
    · simp
    · have := ih y h; simp at this ⊢; omega
  | case3 b rest cur ih =>
    intro y hy
    have := ih y hy; simp at this ⊢; omega
  | case4 => simp

lemma coordMsg_length (i : ℕ) (x : Bits) : (coordMsg i x).length ≤ x.length := by
  unfold coordMsg
  rw [List.getD_eq_getElem?_getD]
  rcases h : (unpack x)[i]? with _ | y
  · simp
  · have := unpackAux_length x [] y (List.mem_of_getElem? h)
    simpa using this

end TightPQRepetition.Main.Dev.Cor53

namespace TightPQRepetition.Main

end TightPQRepetition.Main
end

section
set_option autoImplicit false

/-! Algorithm 1 realised as a QPT prover. -/

namespace TightPQRepetition.Main.Dev.T51Q

open QAlgorithms Matrix TightPQRepetition.Main TightPQRepetition.Main.Dev.Circ
  TightPQRepetition.Main.Dev.L37 TightPQRepetition.Main.Dev.T51N2
  TightPQRepetition.Main.PreImpl
open TightPQRepetition.Main.Dev.L54 (PB.uniform PB.polyBound_of pb_eL pb_hcoins pb_k n_le_size
  step_sizes eL)

/-! ### Boolean circuits for the controller -/

section Ctrl

variable {I : Type} {D : I → Dom} {z : I → ℕ}

lemma flatMap_single {L : ℕ} (s : ℕ) (hs : s < L) (f : ℕ → Bits) (c : ℕ → Bool)
    (hc : ∀ t < L, (c t = true ↔ t = s)) :
    (List.range L).flatMap (fun t => if c t then f t else []) = f s := by
  induction L with
  | zero => omega
  | succ L ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    by_cases h : s = L
    · have z0 : (List.range L).flatMap (fun t => if c t then f t else []) = [] := by
        rw [List.flatMap_eq_nil_iff]
        intro t ht
        have ht' := List.mem_range.1 ht
        rw [if_neg]
        intro hct
        have := (hc t (by omega)).1 hct
        omega
      rw [z0, List.nil_append, if_pos ((hc L (by omega)).2 h.symm), h]
    · have : s < L := by omega
      rw [ih this (fun t ht => hc t (by omega)), if_neg, List.append_nil]
      intro hct
      exact h ((hc L (by omega)).1 hct).symm

lemma findIdx_range (N : ℕ) (p : ℕ → Bool) :
    (List.range N).findIdx p ≤ N ∧ ∀ t < N + 1,
      (((decide (t = N) || p t) && decide ((List.range t).countP p = 0)) = true
        ↔ t = (List.range N).findIdx p) := by
  set s := (List.range N).findIdx p with hs
  have hsN : s ≤ N := by
    have := List.findIdx_le_length (p := p) (xs := List.range N)
    simpa using this
  have before : ∀ t < s, p t = false := by
    intro t ht
    have htl : t < (List.range N).length := by simp; omega
    have := List.not_of_lt_findIdx (p := p) (xs := List.range N) ht
    simpa using this
  have at_s : s < N → p s = true := by
    intro h
    have hl : s < (List.range N).length := by simpa using h
    have := List.findIdx_getElem (p := p) (xs := List.range N) (w := hs ▸ hl)
    simpa [← hs] using this
  have cnt : ∀ t, ((List.range t).countP p = 0 ↔ ∀ u < t, p u = false) := by
    intro t
    rw [List.countP_eq_zero]
    simp
  refine ⟨hsN, fun t ht => ?_⟩
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, cnt]
  constructor
  · rintro ⟨h1, h2⟩
    rcases lt_trichotomy t s with h | h | h
    · rcases h1 with h1 | h1
      · omega
      · rw [before t h] at h1
        exact Bool.noConfusion h1
    · exact h
    · have : p s = true := at_s (by omega)
      rw [h2 s h] at this
      exact Bool.noConfusion this
  · intro h
    subst h
    refine ⟨?_, before⟩
    by_cases h : s = N
    · exact Or.inl h
    · exact Or.inr (at_s (by omega))

/-- The block of the first copy whose first bit is set. -/
lemma selBlk_PS (hn : PB z (fun i => (D i).n)) {N : I → ℕ} (hN : PB z N)
    {item0 itemr : ∀ i, (D i).α → Bits} (h0 : PS D z item0) (hr : PS D z itemr)
    (L0 Lr : I → ℕ) :
    PS D z (fun i a => coordCoins (Lr i)
      ((List.range (N i)).findIdx fun t => (coordCoins (L0 i) t (item0 i a)).headD false)
      (itemr i a)) := by
  have hN1 : PB z (fun i => N i + 1) := PB.add hN (PB.const z 1)
  let J := Σ i : I, Fin (N i + 1)
  let DJ : J → Dom := fun y => D y.1
  let zJ : J → ℕ := fun y => z y.1
  have hnJ : PB zJ (fun y => (DJ y).n) := pb_sg hn
  have hbit : ∀ {T : Type} (g : T → I) (t : T → ℕ),
      PBl (fun y => D (g y)) (fun y => z (g y))
        (fun y a => (coordCoins (L0 (g y)) (t y) (item0 (g y) a)).headD false) := by
    intro T g t
    have := PS.bit (PS.take (PS.drop (PS.reindex h0 g) (fun y => t y * L0 (g y)))
      (fun y => L0 (g y))) (fun _ => 0)
    refine this.congr fun y a => ?_
    unfold coordCoins
    exact List.headD_eq_head?_getD ..  |>.trans (by rw [List.head?_eq_getElem?]; rfl)
  have ht : PB zJ (fun y => y.2.val) := pb_idx hN1
  have hcount : PS DJ zJ (fun y a => List.replicate ((List.range y.2.val).countP
      (fun u => (coordCoins (L0 y.1) u (item0 y.1 a)).headD false)) true) :=
    count_PS (D := DJ) (z := zJ) hnJ ht
      (fun y u a => (coordCoins (L0 y.1) u (item0 y.1 a)).headD false)
      (hbit (T := Σ y : J, Fin y.2.val) (fun w => w.1.1) (fun w => w.2.val))
  have hzero := PS.isLen hcount (fun _ => 0)
  have hcond := PBl.and (PBl.or (PBl.const (D := DJ) (z := zJ)
    (fun y => decide (y.2.val = N y.1))) (hbit (T := J) (fun y => y.1) (fun y => y.2.val))) hzero
  have hch : PS DJ zJ (fun y a => coordCoins (Lr y.1) y.2.val (itemr y.1 a)) :=
    PS.take (PS.drop (PS.reindex hr (fun y : J => y.1)) (fun y => y.2.val * Lr y.1))
      (fun y => Lr y.1)
  have hf := PS.ite hcond hch PS.nil
  have := PS.concat hn hN1 (f := fun i t a =>
    if ((decide (t = N i) || (coordCoins (L0 i) t (item0 i a)).headD false)
        && decide ((List.range t).countP
          (fun u => (coordCoins (L0 i) u (item0 i a)).headD false) = 0))
    then coordCoins (Lr i) t (itemr i a) else [])
    (hf.congr fun y a => by simp only [List.length_replicate])
  refine this.congr fun i a => ?_
  obtain ⟨hle, hc⟩ := findIdx_range (N i) (fun t => (coordCoins (L0 i) t (item0 i a)).headD false)
  exact (flatMap_single _ (Nat.lt_succ_of_le hle) (fun t => coordCoins (Lr i) t (itemr i a)) _
    hc).symm

end Ctrl

/-! ### The setting -/

section Fam

variable (E : EncScheme) (hE : E.IsEfficient) (V : Verifier) (hV : V.IsEfficient)
  (B : ℕ → Strategy) (hBval : ∀ lam, (B lam).Valid)
  (hBsize : PolyBound fun lam => (B lam).size) (k k' t' : ℕ → ℕ) (hk : PolyBound k)
  (hk' : PolyBound k') (ht' : PolyBound t') (ν : ℕ → ℝ) (hν : InversePoly ν)
  (prog : ℝ → ℝ → RotationProgram) (c : ℝ)
  (hS : ∀ lam, (redCtx E V B k k' t' ν prog lam).Standing c)

local notation "X" => redCtx E V B k k' t' ν prog

/-! #### The netlists -/

include hE hV hBsize hk' in
lemma nets_exist : ∃ tt : ℕ → ℕ, PB (fun n => n) tt ∧ ∀ lam,
    ∃ N : Nets (X lam) (4 * tt lam + 3) (nR E V k' lam), N.t = tt lam
      ∧ Function.Bijective N.rvOf := by
  obtain ⟨Tq, hTq, kq⟩ := query_net' E V hE hV B k' hBsize hk'
  obtain ⟨Ta, hTa, ka⟩ := acc_net' E V hE hV B k' t' hBsize hk'
  obtain ⟨Tm, hTm, km⟩ := msg_net E V hE hV
  obtain ⟨Pe, hPe⟩ := hatQuery_len E V hE hV
  let z : ℕ → ℕ := fun n => n
  have hlam : PB z (fun n => n) := PB.self z
  have hm : PB z (fun lam => V.rounds lam) := pb_rounds V hV hlam
  have hch : PB z (fun lam => chainCoins E V lam) := pb_chain E V hV hE hlam
  have hsize : PB z (fun lam => (B lam).size) := PB.polyBound hBsize hlam fun _ => le_rfl
  have heb : PB z (fun lam => Pe.eval (lam + V.rounds lam)) :=
    PB.polyBound (polyBound_eval Pe) (PB.add hlam hm) fun _ => le_rfl
  set card : ℕ → ℕ := fun lam => Fintype.card (RI (X lam) ⊕ EI (X lam)) with hcard
  have hrl : ∀ lam (l : Fin (X lam).m), (X lam).rLen l ≤ chainCoins E V lam := fun lam l =>
    blockLen_le_chain E V lam l l.2
  have hel : ∀ lam (l : Fin (X lam).m), (X lam).eLen l ≤ Pe.eval (lam + V.rounds lam) := by
    intro lam l
    have e : (X lam).eLen l = ((hatV E V).query lam [] l []).length :=
      (L54.query_length E V hE hV lam l [] []).symm
    rw [e]
    refine (hPe _ _ _ _).trans (eval_mono Pe ?_)
    have := l.2
    show lam + (l : ℕ) ≤ lam + V.rounds lam
    exact Nat.add_le_add_left (le_of_lt this) _
  have hcardle : ∀ lam, card lam
      ≤ V.rounds lam * chainCoins E V lam + V.rounds lam * Pe.eval (lam + V.rounds lam) := by
    intro lam
    simp only [hcard, Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin]
    refine Nat.add_le_add ?_ ?_
    · refine (Finset.sum_le_sum fun l _ => hrl lam l).trans (le_of_eq ?_)
      simp
      exact Or.inl rfl
    · refine (Finset.sum_le_sum fun l _ => hel lam l).trans (le_of_eq ?_)
      simp
      exact Or.inl rfl
  have hcardPB : PB z card := PB.le (PB.add (PB.mul hm hch) (PB.mul hm heb)) hcardle
  set tt : ℕ → ℕ := fun lam => Tq lam + Ta lam + Tm lam + (B lam).size + card lam with htt
  have httPB : PB z tt := by
    refine PB.add (PB.add (PB.add (PB.add ?_ ?_) ?_) hsize) hcardPB
    · exact PB.polyBound hTq hlam fun _ => le_rfl
    · exact PB.polyBound hTa hlam fun _ => le_rfl
    · exact PB.polyBound hTm hlam fun _ => le_rfl
  refine ⟨tt, httPB, fun lam => ?_⟩
  have h1 : Tq lam ≤ tt lam := by simp only [htt]; omega
  have h2 : Ta lam ≤ tt lam := by simp only [htt]; omega
  have h3 : Tm lam ≤ tt lam := by simp only [htt]; omega
  have h4 : (B lam).size ≤ tt lam := by simp only [htt]; omega
  have h5 : card lam ≤ tt lam := by simp only [htt]; omega
  set cc := (hatV E V).coins lam with hcc
  set rvOf : (Fin (nR E V k' lam) → Bool) → (X lam).RVer :=
    fun r => rvS cc (k' lam - 1) (List.ofFn r) with hrvOf
  have lenR : ∀ r : Fin (nR E V k' lam) → Bool, (List.ofFn r).length = (k' lam - 1) * cc := by
    intro r
    rw [List.length_ofFn]
    rfl
  have bij : Function.Bijective rvOf := by
    refine (Fintype.bijective_iff_injective_and_card rvOf).2 ⟨fun r r' h => ?_, ?_⟩
    · have key : List.ofFn r = List.ofFn r' := by
        rw [TightPQRepetition.Main.Dev.L35.chunks_concat _ _ _ (lenR r),
          TightPQRepetition.Main.Dev.L35.chunks_concat _ _ _ (lenR r')]
        refine List.flatMap_congr fun i hi => ?_
        have hi' := List.mem_range.1 hi
        have := congrArg toBits (congrFun h ⟨i, hi'⟩)
        exact (toBits_rvS _ _ _ (lenR r) ⟨i, hi'⟩).symm.trans
          (this.trans (toBits_rvS _ _ _ (lenR r') ⟨i, hi'⟩))
      exact List.ofFn_injective key
    · show _ = Fintype.card (Fin (k' lam - 1) → Qubits cc)
      simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      rw [← pow_mul]
      congr 1
      show (k' lam - 1) * cc = cc * (k' lam - 1)
      exact Nat.mul_comm _ _
  choose Gq netq valq using fun l : Fin (X lam).m => kq lam l
  obtain ⟨Ga, neta, vala⟩ := ka lam
  have hpl : ∀ l : Fin (X lam).m, pl (X lam) l ≤ chainCoins E V lam := by
    intro l
    unfold pl
    split_ifs
    · exact Nat.zero_le _
    · have := l.2
      exact blockLen_le_chain E V lam _ (show l.val - 1 < V.rounds lam from
        lt_of_le_of_lt (Nat.sub_le _ _) this)
  choose Gm netm valm using fun (rnd l : Fin (X lam).m) (d : Bool) =>
    km lam rnd l d (pl (X lam) l) (hpl l)
  refine ⟨{
    t := tt lam
    ht := by omega
    hn := (n_le_size (B lam)).trans h4
    hbank := h5
    hze := fun N hN => by
      have : N ≤ tt lam := hN.trans h5
      omega
    rvOf := rvOf
    Gq := Gq
    netq := fun l => (netq l).mono h1
    valq := ?_
    Ga := Ga
    neta := neta.mono h2
    vala := ?_
    Gm := Gm
    netm := fun rnd l d => (netm rnd l d).mono h3
    valm := ?_ }, rfl, bij⟩
  · intro l e w r p hp
    have le : (List.ofFn e).length = eL E V lam l := by
      rw [List.length_ofFn]
      rfl
    have lw : (List.ofFn w).length = (B lam).n := by
      rw [List.length_ofFn]
      rfl
    set y := List.ofFn e ++ List.ofFn w ++ List.ofFn r with hy
    have ly : y.length = eL E V lam l + (B lam).n + nR E V k' lam := by
      rw [hy, List.length_append, List.length_append, le, lw, List.length_ofFn]
    have e1 : y.take (eL E V lam l) = List.ofFn e := by
      rw [hy, List.append_assoc, List.take_left' le]
    have e2 : y.drop (eL E V lam l) = List.ofFn w ++ List.ofFn r := by
      rw [hy, List.append_assoc, List.drop_left' le]
    have e3 : y.drop (eL E V lam l + (B lam).n) = List.ofFn r := by
      rw [hy, List.drop_left' (by rw [List.length_append, le, lw])]
    rw [valq l y ly, e1, e2, e3]
    rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact hp), List.getElem_ofFn]
    have eq : L54.queryF E V B k' lam (rvOf r) l (List.ofFn e) (List.ofFn w ++ List.ofFn r)
        = (X lam).fullQuery (rvOf r) (List.ofFn e) l w := by
      refine Eq.trans ?_ (L54.queryF_eq (X lam) (rvOf r) l (List.ofFn e) w)
      show _ = L54.queryF E V (fun _ => B lam) (fun _ => k' lam) lam (rvOf r) l (List.ofFn e)
        (List.ofFn w)
      unfold L54.queryF
      congr 2
      refine congrArg List.ofFn (funext fun i => ?_)
      exact imF_append E V B lam _ _ _ _ _ lw
    exact congrArg (fun s : Bits => s.getD p false) eq
  · intro w r
    have lw : (List.ofFn w).length = (B lam).n := by
      rw [List.length_ofFn]
      rfl
    set y := List.ofFn w ++ List.ofFn r with hy
    have ly : y.length = (B lam).n + nR E V k' lam := by
      rw [hy, List.length_append, lw, List.length_ofFn]
    have e3 : y.drop (B lam).n = List.ofFn r := by rw [hy, List.drop_left' lw]
    rw [vala y ly, e3]
    show L54.accF E V B k' t' lam (rvOf r) y = L54.test (X lam) (rvOf r) w
    have cnt : L54.countF E V B k' lam (rvOf r) y = (X lam).otherAccepts (rvOf r) w := by
      unfold L54.countF RedCtx.otherAccepts
      refine List.countP_congr fun i _ => ?_
      have e3 : (X lam).internalTranscript (rvOf r) i w
          = (List.range (V.rounds lam)).map fun l =>
            (L54.imF E V B lam (toBits (rvOf r i)) i l y,
              coordMsg (i.val + 1) (L54.zz (B lam) y l)) := by
        unfold RedCtx.internalTranscript
        refine List.map_congr_left fun l _ => ?_
        have ez : L54.zz (B lam) y l = (X lam).zAt w l := by
          rw [hy, zz_append (B lam) _ _ lw]
          exact (L54.zAt_eq (X lam) w l).symm
        have ei : L54.imF E V B lam (toBits (rvOf r i)) i l y
            = (X lam).internalMsg (rvOf r) i l w := by
          unfold L54.imF RedCtx.internalMsg
          rw [hy]
          simp only [zz_append (B lam) _ _ lw]
          have : ∀ a, L54.zz (B lam) (List.ofFn w) a = (X lam).zAt w a := fun a =>
            (L54.zAt_eq (X lam) w a).symm
          simp only [this]
          rfl
        rw [ez, ei]
      rw [e3]
      rfl
    unfold L54.accF L54.test
    rw [cnt]
    rfl
  · intro rnd l d hrl' pr h Ra Rb j
    have l1 : (List.ofFn pr).length = E.skLen lam := by
      rw [List.length_ofFn]
      rfl
    have l2 : (List.ofFn h).length = V.qLen lam rnd := by
      rw [List.length_ofFn]
      rfl
    have l3 : (List.ofFn Ra).length = blockLen E V lam l := by
      rw [List.length_ofFn]
      rfl
    have l4 : (List.ofFn Rb).length = pl (X lam) l := by rw [List.length_ofFn]
    set y := List.ofFn pr ++ List.ofFn h ++ List.ofFn Ra ++ List.ofFn Rb with hy
    have ly : y.length = E.skLen lam + V.qLen lam rnd + blockLen E V lam l + pl (X lam) l := by
      rw [hy, List.length_append, List.length_append, List.length_append, l1, l2, l3, l4]
    have e1 : y.take (E.skLen lam) = List.ofFn pr := by
      rw [hy, List.append_assoc, List.append_assoc, List.take_left' l1]
    have e2 : (y.drop (E.skLen lam)).take (V.qLen lam rnd) = List.ofFn h := by
      rw [hy, List.append_assoc, List.append_assoc, List.drop_left' l1, List.take_left' l2]
    have e3 : (y.drop (E.skLen lam + V.qLen lam rnd)).take (blockLen E V lam l)
        = List.ofFn Ra := by
      rw [hy, List.append_assoc (List.ofFn pr ++ List.ofFn h),
        List.drop_left' (by rw [List.length_append, l1, l2]), List.take_left' l3]
    have e4 : y.drop (E.skLen lam + V.qLen lam rnd + blockLen E V lam l) = List.ofFn Rb := by
      rw [hy, List.drop_left' (by rw [List.length_append, List.length_append, l1, l2, l3])]
    rw [valm rnd l d y ly, e1, e2, e3, e4]
    rw [List.getD_eq_getElem (List.ofFn _) _ (by rw [List.length_ofFn]; exact j.2),
      List.getElem_ofFn]
    refine congrArg (fun s : Bits => s.getD j false) ?_
    show msgR E V lam rnd l d (List.ofFn pr) (List.ofFn h) (List.ofFn Ra) (List.ofFn Rb) = _
    unfold msgR
    have iff : ((l : ℕ) = (rnd : ℕ)) = (l = rnd) := propext Fin.ext_iff.symm
    simp only [iff]
    rfl

/-! #### Sizes -/

section Size

variable {S nrv : ℕ}

lemma card_Idx (x : RedCtx) :
    n1 x S nrv = (x.B.n + (Fintype.card (RI x) + (Fintype.card (EI x) + 1)))
      + (S + (x.B.n + (nrv + (∑ l : Fin x.m, x.V.qLen x.lam l
        + (x.m * x.E.skLen x.lam + (x.m * 3 + (x.m * Fintype.card (RI x ⊕ EI x)
          + x.m * Fintype.card (RI x ⊕ EI x)))))))) := by
  unfold n1 Idx LI AI
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_sigma,
    Fintype.card_unit]

end Size

/-! #### The prover -/

noncomputable def triv : Strategy :=
  ⟨0, WithLp.toLp 2 (fun _ => 1), [], 0, fun _ _ => [], fun _ _ => []⟩

lemma triv_valid : triv.Valid := by
  refine ⟨?_, fun s hs => absurd hs List.not_mem_nil⟩
  show ‖(WithLp.toLp 2 (fun _ => 1) : EuclideanSpace ℂ (Qubits 0))‖ = 1
  rw [EuclideanSpace.norm_eq]
  simp

lemma power_nodup {n K : ℕ} (w : List (Fin n)) (hw : w.Nodup) :
    ((List.finRange K).flatMap fun i => w.map (copyWire i)).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨fun i _ => hw.map (copyWire_injective i), ?_⟩
  refine (List.nodup_finRange K).imp ?_
  intro i j hij a hi hj
  obtain ⟨p, _, rfl⟩ := List.mem_map.1 hi
  obtain ⟨q, _, h⟩ := List.mem_map.1 hj
  exact hij ((TightPQRepetition.Main.Dev.L35.copyWire_inj2 h).1.symm)

lemma length_inW1 (x : RedCtx) (S nrv : ℕ) (l : Fin x.m) :
    (inW1 x S nrv l).length
      = (if (l : ℕ) = 0 then nrv else 0) + x.V.qLen x.lam l + x.E.skLen x.lam := by
  unfold inW1 inE
  split_ifs <;> simp <;> ring

lemma Aof_valid {x : RedCtx} {S nrv : ℕ} (N : Nets x S nrv) {c0 : ℝ} (hS : x.Standing c0)
    (hl : 1 ≤ x.lam) : (Aof N hS hl).Valid := by
  constructor
  · show ‖(WithLp.toLp 2 (TightPQRepetition.Main.Dev.L35.tens fun _ : Fin x.N => init1 x S nrv)
      : EuclideanSpace ℂ (Qubits (x.N * n1 x S nrv)))‖ = 1
    have h1 : ‖(WithLp.toLp 2 (TightPQRepetition.Main.Dev.L35.tens
        fun _ : Fin x.N => init1 x S nrv)
        : EuclideanSpace ℂ (Qubits (x.N * n1 x S nrv)))‖ ^ 2 = 1 := by
      rw [TightPQRepetition.Main.Dev.L35.norm_tens]
      refine Finset.prod_eq_one fun _ _ => ?_
      rw [← nsq_eq_norm, nsq_init hS]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h1
  · intro s hs
    obtain ⟨l, hl'⟩ := List.mem_ofFn.1 hs
    subst hl'
    refine ⟨power_nodup _ (inW1_nodup l), power_nodup _ (outW1_nodup l ?_)⟩
    exact (hS.valid.2 _ (TightPQRepetition.Main.Dev.L54.stepAt_mem x l hS)).2

lemma Aof_size {x : RedCtx} {S nrv : ℕ} (N : Nets x S nrv) {c0 : ℝ} (hS : x.Standing c0)
    (hl : 1 ≤ x.lam) (Li Cb Lo : ℕ) (h1 : ∀ l : Fin x.m, (inW1 x S nrv l).length ≤ Li)
    (h2 : ∀ l : Fin x.m, (circ1 N hS hl l).length ≤ Cb) (h3 : ∀ l : Fin x.m, lenW x l ≤ Lo) :
    (Aof N hS hl).size
      ≤ x.N * n1 x S nrv + x.N * nrv + x.m + x.m * (x.N * Li + x.N * Cb + x.N * Lo) := by
  unfold Strategy.size
  have hlen : (Aof N hS hl).steps.length = x.m := by simp [Aof]
  have hsum : ((Aof N hS hl).steps.map fun s => s.inW.length + s.circ.size + s.outW.length).sum
      ≤ x.m * (x.N * Li + x.N * Cb + x.N * Lo) := by
    refine (List.sum_le_card_nsmul _ (x.N * Li + x.N * Cb + x.N * Lo) fun v hv => ?_).trans
      (le_of_eq (by rw [List.length_map, hlen, smul_eq_mul]))
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hv
    obtain ⟨l, hl'⟩ := List.mem_ofFn.1 hs
    subst hl'
    have e : ∀ {α β : Type} (w : List α) (f : Fin x.N → α → β),
        ((List.finRange x.N).flatMap fun i => w.map (f i)).length = x.N * w.length := by
      intro α β w f
      simp [List.length_flatMap]
    refine Nat.add_le_add (Nat.add_le_add ?_ ?_) ?_
    · show ((List.finRange x.N).flatMap fun i => (inW1 x S nrv l).map (copyWire i)).length ≤ _
      rw [e]
      exact Nat.mul_le_mul_left _ (h1 l)
    · show ((List.finRange x.N).flatMap fun i => (circ1 N hS hl l).map (copyGate i)).length ≤ _
      rw [e]
      exact Nat.mul_le_mul_left _ (h2 l)
    · show ((List.finRange x.N).flatMap fun i => (outW1 x S nrv l).map (copyWire i)).length ≤ _
      rw [e, length_outW1]
      exact Nat.mul_le_mul_left _ (h3 l)
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (le_of_eq rfl) (le_of_eq rfl))
    (le_of_eq hlen)) hsum

/-! #### The length of the rotation programs -/

include hk hν hS hV in
lemma prog_poly : ∃ g : ℕ → ℕ, PB (fun n => n) g ∧ ∀ lam, 1 ≤ lam →
    ((X lam).prog (X lam).epsQ (X lam).delta).length ≤ g lam := by
  obtain ⟨Np, hN⟩ := TightPQRepetition.Main.Dev.T51.N_poly E V B k k' t' ν prog hk hν
  obtain ⟨hνpos, qν, ⟨Q, hQ⟩, hqpos, hqν⟩ := hν
  obtain ⟨K, hK⟩ := hk
  obtain ⟨R, hR⟩ := hV.1
  set c' := ⌈c⌉₊ with hc'
  set g : ℕ → ℕ := fun lam => 3 * (c' * (lam * (2 * Np.eval lam ^ 2
    * (10 * K.eval lam * R.eval lam * Q.eval lam) ^ 2))) with hg
  have hlam : PB (fun n : ℕ => n) (fun n => n) := PB.self _
  have hP : ∀ P : Polynomial ℕ, PB (fun n : ℕ => n) (fun n => P.eval n) := fun P =>
    PB.polyBound (polyBound_eval P) hlam fun _ => le_rfl
  refine ⟨g, ?_, fun lam hl1 => ?_⟩
  · simp only [hg, pow_two]
    exact PB.mul (PB.const _ 3) (PB.mul (PB.const _ c') (PB.mul hlam (PB.mul
      (PB.mul (PB.const _ 2) (PB.mul (hP Np) (hP Np)))
      (PB.mul (PB.mul (PB.mul (PB.mul (PB.const _ 10) (hP K)) (hP R)) (hP Q))
        (PB.mul (PB.mul (PB.mul (PB.const _ 10) (hP K)) (hP R)) (hP Q))))))
  have d := TightPQRepetition.Main.Dev.L56.delta_pos (X lam) c (hS lam) hl1
  have e := TightPQRepetition.Main.Dev.L56.epsQ_pos (X lam) hl1
  obtain ⟨_, a2, a3, a4, _⟩ := (hS lam).rotation _ _ e.1 e.2 d.1 d.2
  set p := (X lam).prog (X lam).epsQ (X lam).delta with hp
  have b0 : p.length ≤ 3 * p.callsA := by
    have := TightPQRepetition.Main.Dev.L54.prog_length p
    have b2 : p.callsA = p.callsB := a2
    have b3 : p.gates = p.callsA := a3
    omega
  refine b0.trans ?_
  simp only [hg]
  refine Nat.mul_le_mul_left 3 ?_
  set Y : ℕ := lam * (2 * Np.eval lam ^ 2
    * (10 * K.eval lam * R.eval lam * Q.eval lam) ^ 2) with hY
  have hlog0 : 0 ≤ Real.log (1 / (X lam).epsQ) :=
    Real.log_nonneg (by rw [le_div_iff₀ e.1]; linarith [e.2])
  have hlog : Real.log (1 / (X lam).epsQ) ≤ lam := by
    have : 1 / (X lam).epsQ = (2 : ℝ) ^ lam := by
      show 1 / ((1 / 2 : ℝ) ^ lam) = 2 ^ lam
      rw [div_pow, one_pow, one_div_one_div]
    rw [this, Real.log_pow]
    have h2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    calc (lam : ℝ) * Real.log 2 ≤ lam * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = lam := mul_one _
  have hdel : 1 / (X lam).delta
      ≤ 2 * ((Np.eval lam : ℕ) : ℝ) ^ 2
        * (10 * ((K.eval lam : ℕ) : ℝ) * ((R.eval lam : ℕ) : ℝ) * ((Q.eval lam : ℕ) : ℝ)) ^ 2 := by
    have hν0 := hνpos lam
    have hk1 : (1 : ℝ) ≤ k lam := by
      exact_mod_cast (show 1 ≤ k lam from (hS lam).one_le.trans (hS lam).le_k)
    have hm1 : (1 : ℝ) ≤ (X lam).m := by exact_mod_cast (hS lam).rounds
    have hq0 : (0 : ℝ) < qν lam := by exact_mod_cast hqpos lam
    have hmu : (X lam).mu = ν lam / (10 * k lam * (X lam).m) := rfl
    have hmu0 : 0 < (X lam).mu := by
      rw [hmu]
      have : (0 : ℝ) < 10 * k lam * (X lam).m := by
        have h1 : (0 : ℝ) < k lam := by linarith
        have h2 : (0 : ℝ) < (X lam).m := by linarith
        positivity
      exact div_pos hν0 this
    have hinv : 1 / (X lam).mu ≤ 10 * ((K.eval lam : ℕ) : ℝ) * ((R.eval lam : ℕ) : ℝ)
        * ((Q.eval lam : ℕ) : ℝ) := by
      have h1 : 1 / ν lam ≤ qν lam := by
        have h2 := hqν lam
        rw [div_le_iff₀ hq0] at h2
        rw [div_le_iff₀ hν0]
        linarith
      have h3 : 1 / (X lam).mu = 10 * k lam * (X lam).m * (1 / ν lam) := by
        rw [hmu, one_div_div]
        ring
      rw [h3]
      have a1 : (k lam : ℝ) ≤ ((K.eval lam : ℕ) : ℝ) := by exact_mod_cast hK lam
      have a2' : ((X lam).m : ℝ) ≤ ((R.eval lam : ℕ) : ℝ) := by exact_mod_cast hR lam
      have a4' : (qν lam : ℝ) ≤ ((Q.eval lam : ℕ) : ℝ) := by exact_mod_cast hQ lam
      refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left a1 (by norm_num)) a2'
        (by positivity) (by positivity)) (h1.trans a4') ?_ (by positivity)
      exact (div_pos one_pos hν0).le
    have h4 : 1 / (X lam).delta = 2 * ((X lam).N : ℝ) ^ 2 * (1 / (X lam).mu) ^ 2 := by
      show 1 / ((X lam).mu ^ 2 / (2 * ((X lam).N : ℝ) ^ 2)) = _
      rw [one_div_div, div_pow, one_pow, mul_one_div]
    rw [h4]
    have a5 : ((X lam).N : ℝ) ≤ ((Np.eval lam : ℕ) : ℝ) := by exact_mod_cast hN lam
    refine mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) a5 2)
      (by norm_num)) (pow_le_pow_left₀ ?_ hinv 2) (by positivity) (by positivity)
    exact (div_pos one_pos hmu0).le
  have hfin : (p.callsA : ℝ) ≤ (c' : ℝ) * Y := by
    refine a4.trans ?_
    have h1 : Real.log (1 / (X lam).epsQ) / (X lam).delta ≤ (Y : ℝ) := by
      rw [div_eq_mul_one_div, hY]
      push_cast
      refine mul_le_mul hlog ?_ (div_pos one_pos d.1).le (by positivity)
      exact hdel
    have h0 : 0 ≤ Real.log (1 / (X lam).epsQ) / (X lam).delta := div_nonneg hlog0 d.1.le
    exact mul_le_mul (Nat.le_ceil c) h1 h0 (by positivity)
  exact_mod_cast hfin

/-! #### The controller is computed by polynomial-size circuits -/

include hE hV hBsize hk hk' hν in
lemma ctrl_efficient (nrv S : ℕ → ℕ) (hnrv : ∀ lam, nrv lam = nR E V k' lam) :
    Efficient₂ (fun lam j v => if 1 ≤ lam then toCoreF (X lam) (S lam) (nrv lam) j v else [])
    ∧ Efficient₂ (fun lam j v => if 1 ≤ lam then toVerifierF (X lam) j v else []) := by
  obtain ⟨Np, hNp⟩ := TightPQRepetition.Main.Dev.T51.N_poly E V B k k' t' ν prog hk hν
  obtain ⟨sq, hsq, hq⟩ := qLen_bound V hV
  let I := ℕ × ℕ × ℕ
  let z : I → ℕ := fun i => i.1 + i.2.1 + i.2.2
  let lam : I → ℕ := fun i => i.1
  let j : I → ℕ := fun i => i.2.1
  let n : I → ℕ := fun i => i.2.2
  have hlam : PB z lam := PB.le (PB.self z) fun i => by simp only [lam, z]; omega
  have hj : PB z j := PB.le (PB.self z) fun i => by simp only [j, z]; omega
  have hn : PB z n := PB.le (PB.self z) fun i => by simp only [n, z]; omega
  let D : I → Dom := fun i => Dom.str (n i)
  have hnD : PB z (fun i => (D i).n) := hn
  have hin : PS D z (fun _ a => a.1) := PS.input hn
  have hm : PB z (fun i => V.rounds (lam i)) := pb_rounds V hV hlam
  have hN : PB z (fun i => (X (lam i)).N) :=
    PB.polyBound (polyBound_eval Np) hlam fun i => hNp _
  have hnR : PB z (fun i => nrv (lam i)) :=
    PB.le (pb_nR E V hE hV k' hk' hlam) fun i => le_of_eq (hnrv _)
  have hsk : PB z (fun i => E.skLen (lam i)) := pb_skLen E hE hlam
  have hql : PB z (fun i => V.qLen (lam i) (j i)) :=
    PB.polyBound hsq (PB.add hlam hj) fun i => hq _ _
  have item : ∀ (k0 : I → ℕ), PB z k0 → PS D z (fun i a => (unpack a.1).getD (k0 i) []) :=
    fun k0 hk0 => PS.item hnD hin hk0
  have h2j : ∀ (g : I → ℕ), PB z g → ∀ b : ℕ, PB z (fun i => 2 * g i + b) :=
    fun g hg b => PB.add (PB.mul (PB.const z 2) hg) (PB.const z b)
  -- the block of the selected copy in round `r`
  have blk : ∀ r : I → ℕ, PB z r → PS D z (fun i a => selBlk (X (lam i)) (r i) (unpack a.1)) := by
    intro r hr
    exact selBlk_PS (D := D) (z := z) hnD hN (item (fun _ => 2) (PB.const z 2))
      (item (fun i => 2 * r i + 2) (h2j r hr 2)) (fun i => lenW (X (lam i)) 0)
      (fun i => lenW (X (lam i)) (r i))
  have skOfS : ∀ f : ∀ i, (D i).α → Bits, PS D z f →
      PS D z (fun i a => (X (lam i)).skOf (f i a)) := by
    intro f hf
    have := PS.item hnD (gen_PS E hE hlam (PS.take hf (fun i => E.genCoins (lam i))))
      (k := fun _ => 1) (PB.const z 1)
    refine this.congr fun i a => ?_
    rw [unpack_pack]
    rfl
  have aS : ∀ r : I → ℕ, PB z r → PS D z
      (fun i a => aStr (X (lam i)) (r i) (selBlk (X (lam i)) (r i) (unpack a.1))) :=
    fun r hr => PS.take (PS.drop (blk r hr) (fun _ => 3)) (fun i => (X (lam i)).rLen (r i))
  have hpos : PBl D z (fun i _ => decide (1 ≤ lam i)) := PBl.const _
  have hjm : PBl D z (fun i _ => decide (j i < V.rounds (lam i))) := PBl.const _
  have finish : ∀ g : ℕ → ℕ → Bits → Bits,
      PS D z (fun i a => g i.1 i.2.1 a.1) → Efficient₂ g := by
    intro g hg
    obtain ⟨Sz, hSz, hc⟩ := computed_of_PS (n := n) (z := z) (f := fun i x => g i.1 i.2.1 x) hg
    obtain ⟨T, hT, hTb⟩ := PB.uniform hSz
    exact ⟨T, hT, fun l0 j0 n0 => computedBySize_mono (hc (l0, j0, n0)) (hTb (l0, j0, n0))⟩
  constructor
  · refine finish _ ?_
    -- the incoming message of every copy
    have hskIn : PS D z (fun i a => skIn (X (lam i)) (j i) (unpack a.1)) := by
      have hj1 : PB z (fun i => j i - 1) := PB.le hj fun i => Nat.sub_le _ _
      have hz0 : PS D z (fun i _ => zeros (E.skLen (lam i))) :=
        PS.const _ (M := fun i => E.skLen (lam i)) hsk fun i => by simp [zeros]
      refine (PS.ite (PBl.const (D := D) (z := z) (fun i => decide (j i = 0))) hz0
        (skOfS _ (aS (fun i => j i - 1) hj1))).congr fun i a => ?_
      unfold skIn
      simp only [decide_eq_true_eq]
      rfl
    have hLin : PB z (fun i => (if j i = 0 then nrv (lam i) else 0) + V.qLen (lam i) (j i)
        + E.skLen (lam i)) := by
      refine PB.add (PB.add (PB.le hnR fun i => ?_) hql) hsk
      split_ifs
      · exact le_rfl
      · exact Nat.zero_le _
    let J := Σ i : I, Fin (X (lam i)).N
    let DJ : J → Dom := fun y => D y.1
    let zJ : J → ℕ := fun y => z y.1
    have hu : PS DJ zJ (fun y a => coordCoins (nrv (lam y.1)) y.2.val
        ((unpack a.1).headD [])) :=
      PS.take (PS.drop (PS.sg (T := fun i => (X (lam i)).N) (PS.headD hin))
        (fun y => y.2.val * nrv (lam y.1))) (fun y => nrv (lam y.1))
    have hmsg : PS DJ zJ (fun y a => msgS (j y.1) (coordCoins (nrv (lam y.1)) y.2.val
        ((unpack a.1).headD [])) ((unpack a.1).getD (2 * j y.1 + 1) [])
        (skIn (X (lam y.1)) (j y.1) (unpack a.1))) := by
      have h1 := PS.ite (PBl.const (D := DJ) (z := zJ) (fun y => decide (j y.1 = 0))) hu PS.nil
      have h2 := PS.sg (T := fun i => (X (lam i)).N) (item (fun i => 2 * j i + 1) (h2j j hj 1))
      have h3 := PS.sg (T := fun i => (X (lam i)).N) hskIn
      refine (PS.append (PS.append h1 h2) h3).congr fun y a => ?_
      unfold msgS
      simp only [decide_eq_true_eq]
    have hzz : PS DJ zJ (fun y _ => zeros ((if j y.1 = 0 then nrv (lam y.1) else 0)
        + V.qLen (lam y.1) (j y.1) + E.skLen (lam y.1))) :=
      PS.const _ (pb_sg (T := fun i => (X (lam i)).N) hLin) fun y => by simp [zeros]
    have hpad := PS.take (PS.append hmsg hzz) (fun y => (if j y.1 = 0 then nrv (lam y.1) else 0)
      + V.qLen (lam y.1) (j y.1) + E.skLen (lam y.1))
    have hall := PS.concat hnD hN (f := fun i t a =>
      padTo ((if j i = 0 then nrv (lam i) else 0) + V.qLen (lam i) (j i) + E.skLen (lam i))
        (msgS (j i) (coordCoins (nrv (lam i)) t ((unpack a.1).headD []))
          ((unpack a.1).getD (2 * j i + 1) []) (skIn (X (lam i)) (j i) (unpack a.1)))) hpad
    refine (PS.ite hpos (PS.ite hjm hall PS.nil) PS.nil).congr fun i a => ?_
    simp only [decide_eq_true_eq]
    refine if_congr Iff.rfl ?_ rfl
    unfold toCoreF
    show (if h : i.2.1 < V.rounds i.1 then _ else []) = _
    by_cases h : i.2.1 < V.rounds i.1
    · rw [dif_pos h, if_pos (show j i < V.rounds (lam i) from h)]
      refine List.flatMap_congr fun t _ => ?_
      rw [length_inW1]
      rfl
    · rw [dif_neg h, if_neg (show ¬ j i < V.rounds (lam i) from h)]
  · refine finish _ ?_
    have hblk := blk j hj
    have hc : PS D z (fun i a => cStr (X (lam i)) (j i)
        (selBlk (X (lam i)) (j i) (unpack a.1))) :=
      PS.drop hblk (fun i => 3 + (X (lam i)).rLen (j i))
    have hct := PS.item hnD hc (k := fun _ => 0) (PB.const z 0)
    have hd := dec_PS E hE hlam (skOfS _ (aS j hj)) hct
    refine (PS.ite hpos (PS.ite hjm hd PS.nil) PS.nil).congr fun i a => ?_
    simp only [decide_eq_true_eq]
    refine if_congr Iff.rfl ?_ rfl
    unfold toVerifierF
    rfl

/-! #### The theorem -/

include hE hV hBsize hk hk' hν hS in
lemma main_prover : ∃ A : ℕ → Strategy, IsQPT A ∧ ∀ (lam : ℕ) (r0 : Fin (X lam).m),
    (r0 : ℕ) = 0 → ∀ V0 : (X lam).Out → ℝ,
      (∀ (rq : Qubits (V.coins lam)) (rv : (X lam).RVer) (A' : (X lam).Rr) (E' : (X lam).Ee)
        (C : (X lam).Zs), V0 (rq, rv, A', E', C) = Vp (x := X lam) rq A' C) →
      ∑ o : (X lam).Out, (X lam).hybrid .h0 r0 (some o) * V0 o ≤ (A lam).acceptProb V lam := by
  obtain ⟨tt, httPB, hnets⟩ := nets_exist E hE V hV B hBsize k k' t' hk' ν prog
  choose NN hNt hbij using hnets
  set S : ℕ → ℕ := fun lam => 4 * tt lam + 3 with hSS
  set nrv : ℕ → ℕ := fun lam => nR E V k' lam with hnrv
  set A : ℕ → Strategy := fun lam =>
    if h : 1 ≤ lam then Aof (NN lam) (hS lam) h else triv with hA
  have Apos : ∀ lam (h : 1 ≤ lam), A lam = Aof (NN lam) (hS lam) h := fun lam h => dif_pos h
  have Aneg : ∀ lam, ¬ 1 ≤ lam → A lam = triv := fun lam h => dif_neg h
  refine ⟨A, ⟨fun lam => ?_, ?_, ?_, ?_, ?_⟩, fun lam r0 h0 V0 hV0 => ?_⟩
  · by_cases h : 1 ≤ lam
    · rw [Apos lam h]
      exact Aof_valid _ _ _
    · rw [Aneg lam h]
      exact triv_valid
  · -- size
    obtain ⟨Np, hNp⟩ := TightPQRepetition.Main.Dev.T51.N_poly E V B k k' t' ν prog hk hν
    obtain ⟨sq0, hsq0, hq0⟩ := qLen_bound V hV
    obtain ⟨Pq, hPq⟩ := hsq0
    set sq : ℕ → ℕ := fun n => Pq.eval n with hsqd
    have hsq : PolyBound sq := polyBound_eval Pq
    obtain ⟨Pe, hPe⟩ := hatQuery_len E V hE hV
    obtain ⟨g, hg, hgb⟩ := prog_poly E V hV B k k' t' hk ν hν prog c hS
    let z : ℕ → ℕ := fun n => n
    have hlam : PB z (fun n => n) := PB.self z
    have hm : PB z (fun lam => V.rounds lam) := pb_rounds V hV hlam
    have hch : PB z (fun lam => chainCoins E V lam) := pb_chain E V hV hE hlam
    have hsize : PB z (fun lam => (B lam).size) := PB.polyBound hBsize hlam fun _ => le_rfl
    have heb : PB z (fun lam => Pe.eval (lam + V.rounds lam)) :=
      PB.polyBound (polyBound_eval Pe) (PB.add hlam hm) fun _ => le_rfl
    have hqm : PB z (fun lam => sq (lam + V.rounds lam)) :=
      PB.polyBound hsq (PB.add hlam hm) fun _ => le_rfl
    have hsk : PB z (fun lam => E.skLen lam) := pb_skLen E hE hlam
    have hN : PB z (fun lam => Np.eval lam) :=
      PB.polyBound (polyBound_eval Np) hlam fun _ => le_rfl
    have hnR : PB z nrv := pb_nR E V hE hV k' hk' hlam
    have hSP : PB z S := PB.add (PB.mul (PB.const z 4) httPB) (PB.const z 3)
    set cR : ℕ → ℕ := fun lam => V.rounds lam * chainCoins E V lam with hcR
    set cE : ℕ → ℕ := fun lam => V.rounds lam * Pe.eval (lam + V.rounds lam) with hcE
    have hcRP : PB z cR := PB.mul hm hch
    have hcEP : PB z cE := PB.mul hm heb
    set cd : ℕ → ℕ := fun lam => cR lam + cE lam with hcd
    have hcdP : PB z cd := PB.add hcRP hcEP
    set n1b : ℕ → ℕ := fun lam => ((B lam).size + (cR lam + (cE lam + 1)))
      + (S lam + ((B lam).size + (nrv lam + (V.rounds lam * sq (lam + V.rounds lam)
        + (V.rounds lam * E.skLen lam + (V.rounds lam * 3 + (V.rounds lam * cd lam
          + V.rounds lam * cd lam))))))) with hn1b
    have hn1bP : PB z n1b :=
      PB.add (PB.add hsize (PB.add hcRP (PB.add hcEP (PB.const z 1))))
        (PB.add hSP (PB.add hsize (PB.add hnR (PB.add (PB.mul hm hqm)
          (PB.add (PB.mul hm hsk) (PB.add (PB.mul hm (PB.const z 3))
            (PB.add (PB.mul hm hcdP) (PB.mul hm hcdP))))))))
    set Mbb : ℕ → ℕ := fun lam => 100 * tt lam + (B lam).size
      + V.rounds lam * (3 * (19 * tt lam) + (B lam).size) + cR lam
      + V.rounds lam * (19 * tt lam) + 18 * (4 * cd lam + 3) + 18 * tt lam + 10 with hMbb
    have hMbbP : PB z Mbb :=
      PB.add (PB.add (PB.add (PB.add (PB.add (PB.add (PB.add (PB.mul (PB.const z 100) httPB)
        hsize) (PB.mul hm (PB.add (PB.mul (PB.const z 3) (PB.mul (PB.const z 19) httPB)) hsize)))
        hcRP) (PB.mul hm (PB.mul (PB.const z 19) httPB)))
        (PB.mul (PB.const z 18) (PB.add (PB.mul (PB.const z 4) hcdP) (PB.const z 3))))
        (PB.mul (PB.const z 18) httPB)) (PB.const z 10)
    set Cb : ℕ → ℕ := fun lam => 5 * Mbb lam + (2 * g lam + 8) * (10 * Mbb lam + 1) with hCb
    have hCbP : PB z Cb :=
      PB.add (PB.mul (PB.const z 5) hMbbP) (PB.mul (PB.add (PB.mul (PB.const z 2) hg)
        (PB.const z 8)) (PB.add (PB.mul (PB.const z 10) hMbbP) (PB.const z 1)))
    set Li : ℕ → ℕ := fun lam => nrv lam + sq (lam + V.rounds lam) + E.skLen lam with hLi
    have hLiP : PB z Li := PB.add (PB.add hnR hqm) hsk
    set Lo : ℕ → ℕ := fun lam => 3 + chainCoins E V lam + (B lam).size with hLo
    have hLoP : PB z Lo := PB.add (PB.add (PB.const z 3) hch) hsize
    set SZ : ℕ → ℕ := fun lam => Np.eval lam * n1b lam + Np.eval lam * nrv lam + V.rounds lam
      + V.rounds lam * (Np.eval lam * Li lam + Np.eval lam * Cb lam + Np.eval lam * Lo lam)
      with hSZ
    have hSZP : PB z SZ :=
      PB.add (PB.add (PB.add (PB.mul hN hn1bP) (PB.mul hN hnR)) hm)
        (PB.mul hm (PB.add (PB.add (PB.mul hN hLiP) (PB.mul hN hCbP)) (PB.mul hN hLoP)))
    refine PB.polyBound_of (PB.le hSZP fun lam => ?_)
    by_cases h : 1 ≤ lam
    swap
    · rw [Aneg lam h]
      show triv.size ≤ _
      simp [triv, Strategy.size]
    rw [Apos lam h]
    set x := X lam with hx
    have hrl : ∀ l : Fin x.m, x.rLen l ≤ chainCoins E V lam := fun l =>
      blockLen_le_chain E V lam l l.2
    have hel : ∀ l : Fin x.m, x.eLen l ≤ Pe.eval (lam + V.rounds lam) := by
      intro l
      have e : x.eLen l = ((hatV E V).query lam [] l []).length :=
        (L54.query_length E V hE hV lam l [] []).symm
      rw [e]
      refine (hPe _ _ _ _).trans (eval_mono Pe ?_)
      have := l.2
      show lam + (l : ℕ) ≤ lam + V.rounds lam
      exact Nat.add_le_add_left (le_of_lt this) _
    have hcR' : Fintype.card (RI x) ≤ cR lam := by
      simp only [Fintype.card_sigma, Fintype.card_fin]
      refine (Finset.sum_le_sum fun l _ => hrl l).trans (le_of_eq ?_)
      simp [hcR]
      exact Or.inl rfl
    have hcE' : Fintype.card (EI x) ≤ cE lam := by
      simp only [Fintype.card_sigma, Fintype.card_fin]
      refine (Finset.sum_le_sum fun l _ => hel l).trans (le_of_eq ?_)
      simp [hcE]
      exact Or.inl rfl
    have hcd' : Fintype.card (RI x ⊕ EI x) ≤ cd lam := by
      rw [Fintype.card_sum]
      exact Nat.add_le_add hcR' hcE'
    have hqle : ∀ l : Fin x.m, x.V.qLen x.lam l ≤ sq (lam + V.rounds lam) := by
      intro l
      have := l.2
      show V.qLen lam l ≤ _
      refine (hq0 _ _).trans ((hPq _).trans (eval_mono Pq ?_))
      exact Nat.add_le_add_left (le_of_lt this) _
    have hBn : x.B.n ≤ (B lam).size := n_le_size (B lam)
    have hn1 : n1 x (S lam) (nrv lam) ≤ n1b lam := by
      rw [card_Idx]
      have e1 : ∑ l : Fin x.m, x.V.qLen x.lam l ≤ V.rounds lam * sq (lam + V.rounds lam) := by
        refine (Finset.sum_le_sum fun l _ => hqle l).trans (le_of_eq ?_)
        simp
        exact Or.inl rfl
      have e2 : x.m * Fintype.card (RI x ⊕ EI x) ≤ V.rounds lam * cd lam :=
        Nat.mul_le_mul_left _ hcd'
      have e6 : x.m * x.E.skLen x.lam = V.rounds lam * E.skLen lam := rfl
      have e7 : x.m * 3 = V.rounds lam * 3 := rfl
      have e8 : x.m = V.rounds lam := rfl
      simp only [hn1b]
      refine Nat.add_le_add (Nat.add_le_add hBn (Nat.add_le_add hcR'
        (Nat.add_le_add hcE' le_rfl))) (Nat.add_le_add le_rfl (Nat.add_le_add hBn
          (Nat.add_le_add le_rfl (Nat.add_le_add e1 (Nat.add_le_add (le_of_eq e6)
            (Nat.add_le_add (le_of_eq e7) (Nat.add_le_add e2 e2)))))))
    have hMb : Mb x (S lam) (NN lam) ≤ Mbb lam := by
      have e3 : x.m * (3 * (19 * tt lam) + x.B.size)
          = V.rounds lam * (3 * (19 * tt lam) + (B lam).size) := rfl
      have e4 : x.m * (19 * tt lam) = V.rounds lam * (19 * tt lam) := rfl
      have e5 : 18 * (4 * Fintype.card (RI x ⊕ EI x) + 3) ≤ 18 * (4 * cd lam + 3) := by omega
      unfold Mb
      rw [hNt lam]
      simp only [hMbb]
      exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
        (Nat.add_le_add (Nat.add_le_add le_rfl le_rfl) (le_of_eq e3)) hcR') (le_of_eq e4)) e5)
        le_rfl) le_rfl
    refine (Aof_size (NN lam) (hS lam) h (Li lam) (Cb lam) (Lo lam) (fun l => ?_) (fun l => ?_)
      (fun l => ?_)).trans ?_
    · rw [length_inW1]
      simp only [hLi]
      refine Nat.add_le_add (Nat.add_le_add ?_ (hqle l)) le_rfl
      split_ifs
      · exact le_rfl
      · exact Nat.zero_le _
    · refine (circ1_length (NN lam) (hS lam) h l).trans ?_
      simp only [hCb]
      have hp := hgb lam h
      exact Nat.add_le_add (Nat.mul_le_mul_left _ hMb) (Nat.mul_le_mul
        (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hp) 8)
        (Nat.add_le_add_right (Nat.mul_le_mul_left 10 hMb) 1))
    · unfold lenW
      simp only [hLo]
      have h1 := hrl l
      have h2 : (x.B.stepAt l).outW.length ≤ (B lam).size := by
        have := step_sizes (B lam) l
        show ((B lam).stepAt l).outW.length ≤ _
        omega
      exact Nat.add_le_add (Nat.add_le_add_left h1 3) h2
    · have hNle : x.N ≤ Np.eval lam := hNp lam
      have e3 : x.m = V.rounds lam := rfl
      simp only [hSZ]
      rw [e3]
      exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul hNle hn1)
        (Nat.mul_le_mul_right _ hNle)) le_rfl) (Nat.mul_le_mul_left _
          (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ hNle)
            (Nat.mul_le_mul_right _ hNle)) (Nat.mul_le_mul_right _ hNle)))
  · -- the messages to the core
    have e : (fun lam j => (A lam).toCore j) = fun lam j v =>
        if 1 ≤ lam then toCoreF (X lam) (S lam) (nrv lam) j v else [] := by
      funext lam j v
      by_cases h : 1 ≤ lam
      · rw [Apos lam h, if_pos h]
        rfl
      · rw [Aneg lam h, if_neg h]
        rfl
    rw [e]
    exact (ctrl_efficient E hE V hV B hBsize k k' t' hk hk' ν hν prog nrv S fun _ => rfl).1
  · have e : (fun lam j => (A lam).toVerifier j) = fun lam j v =>
        if 1 ≤ lam then toVerifierF (X lam) j v else [] := by
      funext lam j v
      by_cases h : 1 ≤ lam
      · rw [Apos lam h, if_pos h]
        rfl
      · rw [Aneg lam h, if_neg h]
        rfl
    rw [e]
    exact (ctrl_efficient E hE V hV B hBsize k k' t' hk hk' ν hν prog nrv S fun _ => rfl).2
  · -- the lengths of the messages
    obtain ⟨Np, hNp⟩ := TightPQRepetition.Main.Dev.T51.N_poly E V B k k' t' ν prog hk hν
    obtain ⟨sq0, hsq0, hq0⟩ := qLen_bound V hV
    obtain ⟨Pq, hPq⟩ := hsq0
    have hE' := hE
    obtain ⟨_, ⟨Sk, hSk⟩, _, _, hgl, _, _, _, ⟨s, ⟨Sd, hSd⟩, hdec⟩⟩ := hE'
    let z : ℕ → ℕ := fun n => n
    have hlam : PB z (fun n => n) := PB.self z
    have hm : PB z (fun lam => V.rounds lam) := pb_rounds V hV hlam
    have hch : PB z (fun lam => chainCoins E V lam) := pb_chain E V hV hE hlam
    have hsize : PB z (fun lam => (B lam).size) := PB.polyBound hBsize hlam fun _ => le_rfl
    have hqm : PB z (fun lam => Pq.eval (lam + V.rounds lam)) :=
      PB.polyBound (polyBound_eval Pq) (PB.add hlam hm) fun _ => le_rfl
    have hsk : PB z (fun lam => E.skLen lam) := pb_skLen E hE hlam
    have hN : PB z (fun lam => Np.eval lam) :=
      PB.polyBound (polyBound_eval Np) hlam fun _ => le_rfl
    have hnR : PB z nrv := pb_nR E V hE hV k' hk' hlam
    set Li : ℕ → ℕ := fun lam => nrv lam + Pq.eval (lam + V.rounds lam) + E.skLen lam with hLi
    have hLiP : PB z Li := PB.add (PB.add hnR hqm) hsk
    set Lo : ℕ → ℕ := fun lam => 3 + chainCoins E V lam + (B lam).size with hLo
    have hLoP : PB z Lo := PB.add (PB.add (PB.const z 3) hch) hsize
    set Ld : ℕ → ℕ := fun lam => Sd.eval (lam + (2 * E.skLen lam + 2 * Lo lam + 2)) with hLd
    have hLdP : PB z Ld := by
      refine PB.polyBound (polyBound_eval Sd) (PB.add hlam (PB.add (PB.add (PB.mul (PB.const z 2)
        hsk) (PB.mul (PB.const z 2) hLoP)) (PB.const z 2))) fun _ => le_rfl
    refine ⟨fun lam => Np.eval lam * Li lam + Ld lam,
      PB.polyBound_of (PB.add (PB.mul hN hLiP) hLdP), fun lam j v => ?_⟩
    by_cases h : 1 ≤ lam
    swap
    · rw [Aneg lam h]
      exact ⟨Nat.zero_le _, Nat.zero_le _⟩
    rw [Apos lam h]
    constructor
    · refine le_trans ?_ (Nat.le_add_right _ _)
      show (toCoreF (X lam) (S lam) (nrv lam) j v).length ≤ _
      unfold toCoreF
      split_ifs with hj
      swap
      · exact Nat.zero_le _
      rw [List.length_flatMap]
      have hpad : ∀ (a : ℕ) (b : Bits), (padTo a b).length = a := by
        intro a b
        simp [padTo, zeros]
      simp only [hpad, List.map_const', List.sum_replicate, List.length_range, smul_eq_mul]
      refine Nat.mul_le_mul (hNp lam) ?_
      rw [length_inW1]
      simp only [hLi]
      refine Nat.add_le_add (Nat.add_le_add ?_ ?_) le_rfl
      · split_ifs
        · exact le_rfl
        · exact Nat.zero_le _
      · show V.qLen lam j ≤ _
        refine (hq0 _ _).trans ((hPq _).trans (eval_mono Pq ?_))
        exact Nat.add_le_add_left (le_of_lt hj) _
    · refine le_trans ?_ (Nat.le_add_left _ _)
      show (toVerifierF (X lam) j v).length ≤ _
      unfold toVerifierF
      split_ifs with hj
      swap
      · exact Nat.zero_le _
      set sk := (X lam).skOf (aStr (X lam) j (selBlk (X lam) j (unpack v))) with hskd
      set ct := coordMsg 0 (cStr (X lam) j (selBlk (X lam) j (unpack v))) with hct
      show (E.dec lam sk ct).length ≤ _
      have h1 : sk.length = E.skLen lam := (hgl lam _).2
      have h2 : ct.length ≤ Lo lam := by
        refine (TightPQRepetition.Main.Dev.Cor53.coordMsg_length 0 _).trans ?_
        have a1 : (selBlk (X lam) j (unpack v)).length ≤ lenW (X lam) j := by
          unfold selBlk coordCoins
          exact List.length_take_le _ _
        have a2 : lenW (X lam) j ≤ Lo lam := by
          unfold lenW
          simp only [hLo]
          have b1 : (X lam).rLen j ≤ chainCoins E V lam := blockLen_le_chain E V lam j hj
          have b2 : ((X lam).B.stepAt j).outW.length ≤ (B lam).size := by
            have := step_sizes (B lam) j
            show ((B lam).stepAt j).outW.length ≤ _
            omega
          omega
        unfold cStr
        rw [List.length_drop]
        omega
      have h3 := length_of_computed (hdec lam (pack [sk, ct]).length) (pack [sk, ct]) rfl
      simp only [unpack_pack, List.getD_cons_zero, List.getD_cons_succ] at h3
      refine h3.trans ((hSd _).trans (eval_mono Sd ?_))
      rw [TightPQRepetition.Main.Dev.C541.length_pack_two, h1]
      omega
  · by_cases h : 1 ≤ lam
    · rw [Apos lam h]
      exact accept_ge (NN lam) (hS lam) h (hbij lam) r0 h0 V0 hV0
    · have l0 : lam = 0 := by omega
      have N0 : (X lam).N = 0 := by
        show ⌈20 * (k lam : ℝ) * lam / ν lam⌉₊ = 0
        simp [l0]
      have z0 : ∀ o, (X lam).hybrid .h0 r0 (some o) = 0 := by
        intro o
        unfold RedCtx.hybrid
        rw [N0]
        simp [RedCtx.attempts, RedCtx.abortLaw]
      simp only [z0, zero_mul, Finset.sum_const_zero]
      exact TightPQRepetition.Main.Dev.L35.acceptProb_nonneg _ _ _

end Fam

end TightPQRepetition.Main.Dev.T51Q

namespace TightPQRepetition.Main

open QAlgorithms

theorem chk_algorithm1_prover (E : EncScheme) (hE : E.IsEfficient) (V : Verifier)
    (hV : V.IsEfficient) (B : ℕ → Strategy) (hBval : ∀ lam, (B lam).Valid)
    (hBsize : PolyBound fun lam => (B lam).size) (k k' t' : ℕ → ℕ) (hk : PolyBound k)
    (hk' : PolyBound k') (ht' : PolyBound t') (ν : ℕ → ℝ) (hν : InversePoly ν)
    (prog : ℝ → ℝ → RotationProgram) (c : ℝ)
    (hS : ∀ lam, (redCtx E V B k k' t' ν prog lam).Standing c) :
    ∃ A : ℕ → Strategy, IsQPT A ∧
      ∀ (lam : ℕ) (r0 : Fin (redCtx E V B k k' t' ν prog lam).m), (r0 : ℕ) = 0 →
        let x := redCtx E V B k k' t' ν prog lam
        ∑ o : x.Out, x.hybrid .h0 r0 (some o) *
            (if x.V.verdict x.lam (toBits o.1)
                ((List.range x.m).map fun i =>
                  let ans := List.ofFn fun ℓ : Fin x.m =>
                    x.E.dec x.lam (x.skOf (toBits (o.2.2.1 ℓ))) (coordMsg 0 (toBits (o.2.2.2.2 ℓ)))
                  (x.V.query x.lam (toBits o.1) i (ans.take i), ans.getD i [])) = true
              then 1 else 0)
          ≤ (A lam).acceptProb V lam := by
  obtain ⟨A, hA, h⟩ := Dev.T51Q.main_prover E hE V hV B hBsize k k' t' hk hk' ν hν prog c hS
  refine ⟨A, hA, fun lam r0 h0 => ?_⟩
  exact h lam r0 h0 _ fun rq rv A' E' C => rfl

end TightPQRepetition.Main
end

theorem solution : type_of% @TightPQRepetition.Main.chk_algorithm1_prover := @TightPQRepetition.Main.chk_algorithm1_prover
