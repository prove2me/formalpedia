-- Prove2me | solution 1 for PPSLattice.pps_hybrid4_hybrid5_negligible
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-08T23:54:10.233636+00:00
-- url     : https://prove2.me/submissions/d787417b-f25b-4b1b-a841-9b6e0e9a5698

import Definitions.hex_43.hex_59.Def_PPSLattice_FigureNoiseHybrids
import Definitions.hex_df.hex_91.Def_PPSLattice_Params_Valid
import Definitions.hex_79.hex_94.Def_PPSLattice_HomEval_Valid
import Definitions.hex_3f.hex_04.Def_PPSLattice_EventApprox
import Definitions.hex_58.hex_31.Def_PPSLattice_dGauss
import Definitions.hex_5d.hex_3f.Def_NoisyOWMPC_Negligible
import Theorems.hex_00.hex_cf.Thm_PPSLattice_FiniteCoins_discrete_gaussian_discarded_mass_le
import Theorems.hex_1d.hex_08.Thm_PPSLattice_PolyTimeOn_outputLength_le_pow_of_inputLength_le_pow
import Theorems.hex_9b.hex_15.Thm_PPSLattice_memCircuit_eval_encvec
import Theorems.hex_ed.hex_93.Thm_PPSLattice_figD_hybrid_decomposition
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open QAlgorithms.Complexity
open scoped ENNReal BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Polynomial Filter Asymptotics
open scoped Topology

namespace BeyondDS

private theorem selfDelim_length (w : Str) : (selfDelim w).length = 2*w.length+2 := by
  have doubled (xs : Str) :
      (xs.flatMap fun b => [b,b]).length = 2*xs.length := by
    induction xs with
    | nil => simp
    | cons b xs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons,
        List.length_nil, ih]
      omega
  simp [selfDelim,doubled]

/-- Each tuple field contributes twice its length and a two-bit separator. -/
theorem tup_length_eq (fields : List Str) :
    (tup fields).length = 2 * ((fields.map List.length).sum + fields.length) := by
  induction fields with
  | nil => rfl
  | cons w ws ih =>
    change (selfDelim w ++ tup ws).length =
      2 * ((w.length :: ws.map List.length).sum + (w :: ws).length)
    simp only [List.length_append,selfDelim_length,ih,List.sum_cons,List.length_cons]
    omega

end BeyondDS

namespace BeyondDS

private theorem length_of_mem_untupAux_le (cur w f : Str) (h : f ∈ untupAux cur w) :
    f.length ≤ cur.length + w.length := by
  cases w with
  | nil => simp [untupAux] at h
  | cons b w =>
    cases w with
    | nil => simp [untupAux] at h
    | cons c rest =>
      rw [untupAux] at h
      split at h
      · have hrec := length_of_mem_untupAux_le (b :: cur) rest f h
        simp only [List.length_cons] at hrec ⊢
        omega
      · split at h
        · rw [List.mem_cons] at h
          rcases h with rfl | hm
          · simp
          · have hrec := length_of_mem_untupAux_le [] rest f hm
            simp only [List.length_nil, List.length_cons] at hrec ⊢
            omega
        · have hrec := length_of_mem_untupAux_le cur rest f h
          simp only [List.length_cons] at hrec ⊢
          omega
termination_by w.length

theorem untup_field_length_le (w : Str) (k : ℕ) : ((untup w).getD k []).length ≤ w.length := by
  by_cases h : k < (untup w).length
  · rw [List.getD_eq_getElem _ _ h]
    simpa only [List.length_nil, Nat.zero_add] using
      length_of_mem_untupAux_le [] w _ (List.getElem_mem h)
  · simp [Nat.le_of_not_lt h]

end BeyondDS

namespace PPSLattice.FiniteCoins

private def centered {q : ℕ} (x : ZMod q) : ℤ :=
  if x.val ≤ q-x.val then x.val else (x.val : ℤ)-q

private theorem centered_mod {q : ℕ} [NeZero q] (x : ZMod q) : (centered x : ZMod q) = x := by
  unfold centered
  split
  · exact (Int.cast_natCast x.val).trans (ZMod.natCast_zmod_val x)
  · rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast,ZMod.natCast_self,sub_zero]
    exact ZMod.natCast_zmod_val x

private theorem centered_abs {q : ℕ} [NeZero q] (x : ZMod q) : |centered x| = (cnorm x : ℤ) := by
  have hv := ZMod.val_lt x
  unfold centered cnorm
  split
  · rename_i h
    rw [Nat.min_eq_left h]
    exact abs_of_nonneg (by exact_mod_cast Nat.zero_le x.val)
  · rw [Nat.min_eq_right (by omega), abs_of_nonpos (by omega), Nat.cast_sub hv.le]
    ring

private def gadgetBit (q n m : ℕ) {lam : ℕ} (P : Matrix (Fin n) (Fin lam) (ZMod q))
    (b : Fin m) (j : Fin lam) : ℤ :=
  if h : b.val < Nat.clog 2 q*n then
    if (P ⟨b.val / Nat.clog 2 q,Nat.div_lt_of_lt_mul h⟩ j).val.testBit (b.val % Nat.clog 2 q)
      then 1 else 0
  else 0

private theorem gadgetBit_mod {q n m lam : ℕ} (P : Matrix (Fin n) (Fin lam) (ZMod q))
    (b : Fin m) (j : Fin lam) : (gadgetBit q n m P b j : ZMod q) = gadgetInv q n m P b j := by
  unfold gadgetBit gadgetInv
  rw [Matrix.of_apply]
  split <;> simp

private theorem gadgetBit_abs_le {q n m lam : ℕ} (P : Matrix (Fin n) (Fin lam) (ZMod q))
    (b : Fin m) (j : Fin lam) : |gadgetBit q n m P b j| ≤ 1 := by
  unfold gadgetBit
  split <;> first | split <;> simp | simp

/-- A deterministic bound for the integer perturbation after Figure 1 decryption.
Uses the exact source entrywise matrix norm and the 0/1 gadget decomposition. -/
theorem construction46_noise_bound {q n a m lam T U : ℕ} [NeZero q]
    (H : Matrix (Fin a) (Fin m) (ZMod q)) (P : Matrix (Fin n) (Fin lam) (ZMod q))
    (e : Fin a → ℤ) (et : Fin lam → ℤ)
    (he : ∀ k, |e k| ≤ (T : ℤ)) (het : ∀ j, |et j| ≤ (U : ℤ)) :
    ∃ noise : Fin lam → ℤ,
      (∀ j, (noise j : ZMod q) = (et j : ZMod q) -
        ∑ k, (e k : ZMod q) * (H * gadgetInv q n m P) k j) ∧
      (∀ j, |noise j| ≤ ((U + a*m*T*normInf H : ℕ) : ℤ)) := by
  let v (k : Fin a) (b : Fin m) (j : Fin lam) :=
    e k * centered (H k b) * gadgetBit q n m P b j
  refine ⟨fun j => et j - ∑ k, ∑ b, v k b j, ?_, ?_⟩
  · intro j
    push_cast
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    simp only [v, Int.cast_mul, centered_mod, gadgetBit_mod, Matrix.mul_apply]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    rw [mul_assoc]
  · intro j
    have hSup (k : Fin a) (b : Fin m) : cnorm (H k b) ≤ normInf H := by
      exact Finset.le_sup (f := fun p : Fin a × Fin m => cnorm (H p.1 p.2))
        (Finset.mem_univ (k,b))
    have hv (k : Fin a) (b : Fin m) : |v k b j| ≤ (T * normInf H : ℕ) := by
      simp only [v, abs_mul, centered_abs, Nat.cast_mul]
      calc
        _ ≤ ((T : ℤ)*(normInf H : ℤ))*1 := by
          gcongr
          · exact he k
          · exact_mod_cast hSup k b
          · exact gadgetBit_abs_le P b j
        _ = _ := mul_one _
    have hSum (k : Fin a) : |∑ b, v k b j| ≤ (m : ℤ)*(T * normInf H : ℕ) := by
      calc
        _ ≤ ∑ b, |v k b j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ : Fin m, ((T * normInf H : ℕ) : ℤ) := Finset.sum_le_sum fun b _ => hv k b
        _ = _ := by simp
    calc
      _ ≤ |et j|+|∑ k, ∑ b, v k b j| := abs_sub _ _
      _ ≤ (U : ℤ) + (∑ k, |∑ b, v k b j|) := add_le_add (het j) (Finset.abs_sum_le_sum_abs _ _)
      _ ≤ (U : ℤ) + ∑ _ : Fin a, (m : ℤ)*(T*normInf H : ℕ) :=
        add_le_add_right (Finset.sum_le_sum fun k _ => hSum k) _
      _ = _ := by simp [Nat.cast_add,Nat.cast_mul]; ring
end PPSLattice.FiniteCoins

namespace PPSLattice

@[simp] theorem smudge_decBin_encBin_checked (n : ℕ) : decBin (encBin n) = n := by
  induction n using Nat.binaryRec with
  | zero => rfl
  | bit b n ih =>
    by_cases h : n = 0 ∧ b = false
    · obtain ⟨rfl,rfl⟩ := h
      rfl
    · have hb (hn : n = 0) : b = true := by
        cases b <;> simp_all
      change decBin (Nat.bit b n).bits = _
      rw [Nat.bits_append_bit n b hb]
      change Nat.bit b (decBin (encBin n)) = _
      rw [ih]

private theorem smudge_fixedBits_succ (w n : ℕ) :
    AvoidPlast.fixedBits (w + 1) n = n.testBit 0 :: AvoidPlast.fixedBits w (n/2) := by
  simp [AvoidPlast.fixedBits, List.range_succ_eq_map, List.map_map, Function.comp_def, Nat.testBit_succ]

theorem smudge_decBin_fixedBits_of_lt (w n : ℕ) (hn : n < 2^w) :
    decBin (AvoidPlast.fixedBits w n) = n := by
  induction w generalizing n with
  | zero =>
    have he : n = 0 := by simpa using hn
    subst n
    rfl
  | succ w ih =>
    rw [smudge_fixedBits_succ]
    change Nat.bit (n.testBit 0) (decBin (AvoidPlast.fixedBits w (n/2))) = n
    have hdiv : n/2 < 2^w := by rw [pow_succ] at hn; omega
    rw [ih _ hdiv]
    exact Nat.bit_testBit_zero_shiftRight_one n

theorem smudge_take_drop_ofFn_blocks {α : Type} {n : ℕ} (w : ℕ) (v : Fin n → List α)
    (hw : ∀ i, (v i).length = w) (i : Fin n) :
    (((List.ofFn v).flatten.drop (i.val*w)).take w) = v i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [List.ofFn_succ, List.flatten_cons]
    refine Fin.cases ?_ (fun j => ?_) i
    · change ((v 0 ++ _).drop (0*w)).take w = v 0
      simp only [Nat.zero_mul, List.drop_zero]
      exact List.take_left' (hw 0)
    · change ((v 0 ++ _).drop ((j.val+1)*w)).take w = v j.succ
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm, ← List.drop_drop, List.drop_left' (hw 0)]
      exact ih (fun k => v k.succ) (fun k => hw k.succ) j

@[simp] theorem smudge_decVec_encVec_checked (q k : ℕ) [NeZero q] (v : Fin k → ZMod q) :
    decVec q (Nat.clog 2 q) k (encVec q v) = v := by
  funext j
  unfold decVec encVec
  rw [smudge_take_drop_ofFn_blocks _ _ (by intro i; simp [AvoidPlast.fixedBits])]
  rw [smudge_decBin_fixedBits_of_lt _ _ ((ZMod.val_lt (v j)).trans_le (Nat.le_pow_clog (by decide) _))]
  exact ZMod.natCast_zmod_val _

private theorem smudge_encMat_as_encVec (q a b : ℕ) (A : Matrix (Fin a) (Fin b) (ZMod q)) :
    encMat q A =
      encVec q (fun t : Fin (a*b) => A (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2) := by
  unfold encMat encVec
  conv_rhs =>
    arg 1
    rw [List.ofFn_mul]
  rw [List.flatten_flatten]
  congr 1
  rw [List.map_ofFn]
  congr 1
  funext i
  simp only [Function.comp_apply]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext j
  have hj : (⟨i.val * b + j.val, by
      calc
        i.val * b + j.val < (i.val + 1) * b := by rw [Nat.add_mul, Nat.one_mul]; omega
        _ ≤ a*b := Nat.mul_le_mul_right _ i.isLt⟩ : Fin (a*b)) = finProdFinEquiv (i,j) := by
    apply Fin.ext
    change i.val * b + j.val = j.val + b * i.val
    ac_rfl
  simp [hj]

@[simp] theorem smudge_decMat_encMat_checked (q a b : ℕ) [NeZero q]
    (A : Matrix (Fin a) (Fin b) (ZMod q)) : decMat q a b (encMat q A) = A := by
  rw [smudge_encMat_as_encVec]
  unfold decMat
  rw [smudge_decVec_encVec_checked]
  ext i j
  change A (finProdFinEquiv.symm (finProdFinEquiv (i,j))).1
    (finProdFinEquiv.symm (finProdFinEquiv (i,j))).2 = A i j
  simp

theorem key_bind_eq_on_support {α β : Type} (p : PMF α) (f g : α → PMF β)
    (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  ext b
  rw [PMF.bind_apply, PMF.bind_apply]
  apply tsum_congr
  intro a
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · rw [(PMF.apply_eq_zero_iff p a).2 ha,zero_mul,zero_mul]

namespace EventApprox

theorem refl {α : Type} (p : PMF α) (ε : ℝ≥0∞) : EventApprox p p ε :=
  fun _ => ⟨le_self_add,le_self_add⟩

theorem symm {α : Type} {p q : PMF α} {ε : ℝ≥0∞} (h : EventApprox p q ε) :
    EventApprox q p ε := fun S => (h S).symm

theorem trans {α : Type} {p q r : PMF α} {ε δ : ℝ≥0∞}
    (h₁ : EventApprox p q ε) (h₂ : EventApprox q r δ) :
    EventApprox p r (ε+δ) := by
  intro S
  constructor
  · calc
      _ ≤ q.toOuterMeasure S+ε := (h₁ S).1
      _ ≤ r.toOuterMeasure S+δ+ε := add_le_add (h₂ S).1 le_rfl
      _ = _ := by ac_rfl
  · calc
      _ ≤ q.toOuterMeasure S+δ := (h₂ S).2
      _ ≤ p.toOuterMeasure S+ε+δ := add_le_add (h₁ S).2 le_rfl
      _ = _ := by rw [add_assoc]

theorem map {α β : Type} {p q : PMF α} {ε : ℝ≥0∞} (h : EventApprox p q ε)
    (f : α → β) : EventApprox (p.map f) (q.map f) ε := by
  intro S
  simpa only [PMF.toOuterMeasure_map_apply] using h (f ⁻¹' S)

private theorem pmf_event_finite {α : Type} (p : PMF α) (S : Set α) :
    p.toOuterMeasure S ≠ ⊤ := by
  rw [PMF.toOuterMeasure_apply]
  exact p.tsum_coe_indicator_ne_top S

/-- Convert an absolute error bound on real event probabilities to an additive
bound on the mission's ENNReal-valued events. -/
theorem ofReal_error {α : Type} {p q : PMF α} {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ S, |(p.toOuterMeasure S).toReal - (q.toOuterMeasure S).toReal| ≤ ε) :
    EventApprox p q (ENNReal.ofReal ε) := by
  intro S
  have hp := pmf_event_finite p S
  have hq := pmf_event_finite q S
  obtain ⟨h₁,h₂⟩ := abs_le.mp (h S)
  constructor
  · apply (ENNReal.toReal_le_toReal hp (ENNReal.add_ne_top.mpr ⟨hq,ENNReal.ofReal_ne_top⟩)).1
    rw [ENNReal.toReal_add hq ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hε]
    linarith
  · apply (ENNReal.toReal_le_toReal hq (ENNReal.add_ne_top.mpr ⟨hp,ENNReal.ofReal_ne_top⟩)).1
    rw [ENNReal.toReal_add hp ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hε]
    linarith

private theorem positive_mass_le {α : Type} {p q : PMF α} {ε : ℝ≥0∞}
    (h : ∀ S : Set α, p.toOuterMeasure S ≤ q.toOuterMeasure S + ε) :
    (∑' x, (p x-q x)) ≤ ε := by
  classical
  let A : Set α := {x | q x < p x}
  have he : q.toOuterMeasure A + (∑' x, (p x-q x)) = p.toOuterMeasure A := by
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← ENNReal.tsum_add]
    apply tsum_congr
    intro x
    by_cases hx : q x < p x
    · simp [A, hx, add_comm (q x), tsub_add_cancel_of_le hx.le]
    · have hle : p x ≤ q x := le_of_not_gt hx
      simp [A, hx, tsub_eq_zero_of_le hle]
  exact (ENNReal.add_le_add_iff_left (pmf_event_finite q A)).1 (by rw [he]; exact h A)

private theorem bind_input_le {α β : Type} {p q : PMF α} {ε : ℝ≥0∞}
    (h : ∀ S : Set α, p.toOuterMeasure S ≤ q.toOuterMeasure S + ε)
    (k : α → PMF β) (S : Set β) :
    (p.bind k).toOuterMeasure S ≤ (q.bind k).toOuterMeasure S + ε := by
  rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
  calc
    _ ≤ ∑' x, (q x + (p x-q x)) * (k x).toOuterMeasure S := by
      apply ENNReal.tsum_le_tsum
      intro x
      gcongr
      exact le_add_tsub
    _ = (∑' x, q x * (k x).toOuterMeasure S) + (∑' x, (p x-q x) * (k x).toOuterMeasure S) := by
      simp_rw [add_mul, ENNReal.tsum_add]
    _ ≤ _ := by
      refine add_le_add le_rfl ((ENNReal.tsum_le_tsum ?_).trans (positive_mass_le h))
      intro x
      calc
        _ ≤ (p x-q x) * (k x).toOuterMeasure Set.univ := by
          gcongr
          exact Set.subset_univ S
        _ = p x - q x := by
          rw [(PMF.toOuterMeasure_apply_eq_one_iff _ _).2 (Set.subset_univ _), mul_one]

/-- Applying the same randomized kernel to two laws cannot increase their
additive event error. -/
theorem bind_input {α β : Type} {p q : PMF α} {ε : ℝ≥0∞}
    (h : EventApprox p q ε) (k : α → PMF β) :
    EventApprox (p.bind k) (q.bind k) ε :=
  fun S => ⟨bind_input_le (fun T => (h T).1) k S,bind_input_le (fun T => (h T).2) k S⟩

private theorem bind_kernel_le {α β : Type} (p : PMF α) (f g : α → PMF β) (ε : ℝ≥0∞)
    (h : ∀ x S, (f x).toOuterMeasure S ≤ (g x).toOuterMeasure S + ε) (S : Set β) :
    (p.bind f).toOuterMeasure S ≤ (p.bind g).toOuterMeasure S + ε := by
  rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
  calc
    _ ≤ ∑' x, p x * ((g x).toOuterMeasure S + ε) := by
      apply ENNReal.tsum_le_tsum
      intro x
      gcongr
      exact h x S
    _ = _ := by simp_rw [mul_add, ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- A uniform error bound on each conditional kernel also bounds the error
after averaging over its initial state. -/
theorem bind_kernel {α β : Type} (p : PMF α) {f g : α → PMF β} {ε : ℝ≥0∞}
    (h : ∀ x, EventApprox (f x) (g x) ε) :
    EventApprox (p.bind f) (p.bind g) ε :=
  fun S => ⟨bind_kernel_le p f g ε (fun x T => (h x T).1) S,
    bind_kernel_le p g f ε (fun x T => (h x T).2) S⟩

/-- Sequential sampling adds the error in the input and the uniform error
of the conditional kernel. -/
theorem bind {α β : Type} {p q : PMF α} {f g : α → PMF β} {ε δ : ℝ≥0∞}
    (hpq : EventApprox p q ε) (hfg : ∀ x, EventApprox (f x) (g x) δ) :
    EventApprox (p.bind f) (q.bind g) (ε+δ) :=
  (hpq.bind_input f).trans (bind_kernel q hfg)

/-- Replacing a scalar distribution with an event approximation incurs at
most a linear loss for the mission's actual independent-vector law. -/
theorem iidVec_bound {α : Type} {p q : PMF α} {ε : ℝ≥0∞}
    (h : EventApprox p q ε) (n : ℕ) :
    EventApprox (PPSLattice.iidVec p n) (PPSLattice.iidVec q n) ((n : ℝ≥0∞)*ε) := by
  induction n with
  | zero => exact refl _ _
  | succ n ih =>
    have htail (a : α) : EventApprox
        ((PPSLattice.iidVec p n).map (Fin.cons (α:=fun _ : Fin (n+1) => α) a))
        ((PPSLattice.iidVec q n).map (Fin.cons (α:=fun _ : Fin (n+1) => α) a))
        ((n : ℝ≥0∞)*ε) :=
      EventApprox.map ih (Fin.cons (α:=fun _ : Fin (n+1) => α) a)
    simpa only [PPSLattice.iidVec, Nat.cast_succ, add_mul, one_mul, add_comm ε]
      using EventApprox.bind h htail

/-- A bounded event error entails the corresponding error for any one
outcome of a randomized test. -/
theorem bind_point {α β : Type} {p q : PMF α} {ε : ℝ≥0∞}
    (h : EventApprox p q ε) (test : α → PMF β) (b : β) :
    (p.bind test) b ≤ (q.bind test) b + ε := by
  simpa only [PMF.toOuterMeasure_apply_singleton] using (h.bind_input test {b}).1
end EventApprox

/-- The acceptance probability of a Boolean test under a finite uniform law is its
accepting cardinality divided by the total cardinality. -/
theorem uniformFinset_test_probability {α : Type} (s : Finset α) (hs : s.Nonempty)
    (test : α → Bool) :
    (((PMF.uniformOfFinset s hs).map test) true).toReal =
      ((s.filter fun x => test x = true).card : ℝ) / s.card := by
  classical
  let accepted := s.filter fun x => test x = true
  rw [PMF.map_apply]
  rw [tsum_eq_sum (s := accepted)]
  · have hs' (x : α) (hx : x ∈ accepted) :
        PMF.uniformOfFinset s hs x = (s.card : ℝ≥0∞)⁻¹ := by
      rw [PMF.uniformOfFinset_apply, if_pos (Finset.mem_filter.mp hx).1]
    have hsum :
        (∑ x ∈ accepted, if true = test x then PMF.uniformOfFinset s hs x else 0) =
          ∑ _ ∈ accepted, (s.card : ℝ≥0∞)⁻¹ := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [if_pos (Finset.mem_filter.mp hx).2.symm, hs' x hx]
    have hrewrite : (∑ x ∈ accepted, if true = test x
          then PMF.uniformOfFinset s hs x else 0).toReal =
          (∑ _ ∈ accepted, (s.card : ℝ≥0∞)⁻¹).toReal := congrArg ENNReal.toReal hsum
    calc
      _ = (∑ _ ∈ accepted, (s.card : ℝ≥0∞)⁻¹).toReal := by
        convert hrewrite using 1
        congr 1
        apply Finset.sum_congr rfl
        intro x hx
        have htest := (Finset.mem_filter.mp hx).2.symm
        simp only [if_pos htest]
      _ = _ := by
        simp [accepted,Finset.sum_const,nsmul_eq_mul,ENNReal.toReal_mul,
          ENNReal.toReal_inv,div_eq_mul_inv]
  · intro x h
    split
    · rename_i htest
      have hn : x ∉ s := fun hmem => h (Finset.mem_filter.mpr ⟨hmem,htest.symm⟩)
      rw [PMF.uniformOfFinset_apply, if_neg hn]
    · rfl

/-- Restricting a uniform law to a nonempty subset changes each Boolean acceptance
probability by at most the discarded fraction. -/
theorem uniformFinset_subset_bias {α : Type} [DecidableEq α] (s t : Finset α)
    (hs : s.Nonempty) (ht : t.Nonempty) (hst : s ⊆ t) (test : α → Bool) :
    |(((PMF.uniformOfFinset s hs).map test) true).toReal -
        (((PMF.uniformOfFinset t ht).map test) true).toReal| ≤
      ((t.card : ℝ) - s.card) / t.card := by
  classical
  let sf := s.filter fun x => test x = true
  let tf := t.filter fun x => test x = true
  have hsub : sf ⊆ tf := by
    intro x hx
    exact Finset.mem_filter.mpr ⟨hst (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2⟩
  have hdiff : tf \ sf ⊆ t \ s := by
    intro x hx
    have hh := Finset.mem_sdiff.mp hx
    have hm := Finset.mem_filter.mp hh.1
    exact Finset.mem_sdiff.mpr ⟨hm.1, fun h => hh.2 (Finset.mem_filter.mpr ⟨h,hm.2⟩)⟩
  have sf_pos : (0 : ℝ) < s.card := by exact_mod_cast Finset.card_pos.mpr hs
  have tf_pos : (0 : ℝ) < t.card := by exact_mod_cast Finset.card_pos.mpr ht
  have hCard : (s.card : ℝ) ≤ t.card := by exact_mod_cast Finset.card_le_card hst
  have hWidth : (sf.card : ℝ) ≤ s.card := by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  have hLo : (sf.card : ℝ) ≤ tf.card := by exact_mod_cast Finset.card_le_card hsub
  have hB : (tf.card : ℝ) - sf.card ≤ (t.card : ℝ) - s.card := by
    have h : ((tf \ sf).card : ℝ) ≤ (t \ s).card := by
      exact_mod_cast Finset.card_le_card hdiff
    have hNum : ((tf \ sf).card : ℝ) + sf.card = tf.card := by
      exact_mod_cast Finset.card_sdiff_add_card_eq_card hsub
    have hDen : ((t \ s).card : ℝ) + s.card = t.card := by
      exact_mod_cast Finset.card_sdiff_add_card_eq_card hst
    linarith
  rw [uniformFinset_test_probability s hs test,uniformFinset_test_probability t ht test]
  change |(sf.card : ℝ) / s.card - (tf.card : ℝ) / t.card| ≤ _
  have hfirst : 0 ≤ (sf.card : ℝ) / s.card * ((t.card : ℝ)-s.card) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr hCard)
  have hfirst_le : (sf.card : ℝ) / s.card * ((t.card : ℝ)-s.card) ≤
      (t.card : ℝ)-s.card :=
    mul_le_of_le_one_left (sub_nonneg.mpr hCard) ((div_le_one sf_pos).2 hWidth)
  have hsecond : 0 ≤ (tf.card : ℝ)-sf.card := sub_nonneg.mpr hLo
  have he :
      (sf.card : ℝ) / s.card - (tf.card : ℝ) / t.card =
        ((sf.card : ℝ) / s.card * ((t.card : ℝ)-s.card) - ((tf.card : ℝ)-sf.card)) / t.card := by
    field_simp
    ring
  rw [he,abs_div,abs_of_pos tf_pos]
  apply div_le_div_of_nonneg_right _ tf_pos.le
  rw [abs_le]
  constructor <;> linarith

theorem iidVec_map_coordinates {α β : Type} (p : PMF α) (f : α → β) (n : ℕ) :
    (iidVec p n).map (fun v i => f (v i)) = iidVec (p.map f) n := by
  induction n with
  | zero =>
    simp only [iidVec, PMF.pure_map]
    congr 1
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    simp only [iidVec, PMF.map_bind, PMF.bind_map, PMF.map_comp]
    congr 1
    funext a
    rw [← ih]
    simp only [Function.comp_apply, PMF.map_comp]
    congr 1
    funext v i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp

private theorem filter_sdiff_subset {α : Type} [DecidableEq α]
    (s t : Finset α) (test : α → Bool) :
    (s.filter fun x => test x = true) \ (t.filter fun x => test x = true) ⊆ s \ t := by
  intro x hx
  obtain ⟨hL,hR⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨hs,hTest⟩ := Finset.mem_filter.mp hL
  exact Finset.mem_sdiff.mpr ⟨hs,fun h => hR (Finset.mem_filter.mpr ⟨h,hTest⟩)⟩

private theorem finset_card_difference_le {α : Type} [DecidableEq α] (s t : Finset α) :
    (s.card : ℝ) - t.card ≤ (s \ t).card := by
  have hI : (s ∩ t).card ≤ t.card := Finset.card_le_card Finset.inter_subset_right
  have hCount := Finset.card_sdiff_add_card_eq_card
    (Finset.inter_subset_left : s ∩ t ⊆ s)
  rw [Finset.sdiff_inter_self_left] at hCount
  have hCountR : ((s \ t).card : ℝ) + (s ∩ t).card = s.card := by exact_mod_cast hCount
  have hIR : ((s ∩ t).card : ℝ) ≤ t.card := by exact_mod_cast hI
  linarith

private theorem equalCard_uniform_gap {α : Type} [DecidableEq α]
    (s t : Finset α) (hs : s.Nonempty) (ht : t.Nonempty) (hCard : s.card = t.card)
    (D : ℕ) (hsGap : (s \ t).card ≤ D) (htGap : (t \ s).card ≤ D) (test : α → Bool) :
    |(((PMF.uniformOfFinset s hs).map test) true).toReal -
      (((PMF.uniformOfFinset t ht).map test) true).toReal| ≤ (D : ℝ)/s.card := by
  rw [uniformFinset_test_probability,uniformFinset_test_probability,← hCard,
    ← sub_div,abs_div,abs_of_nonneg (show (0 : ℝ) ≤ s.card by positivity)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  let sf := s.filter fun x => test x = true
  let tf := t.filter fun x => test x = true
  change |(sf.card : ℝ) - tf.card| ≤ D
  have hS : (sf.card : ℝ) - tf.card ≤ D := (finset_card_difference_le sf tf).trans (by
    exact_mod_cast (Finset.card_le_card (filter_sdiff_subset s t test)).trans hsGap)
  have hT : (tf.card : ℝ) - sf.card ≤ D := (finset_card_difference_le tf sf).trans (by
    exact_mod_cast (Finset.card_le_card (filter_sdiff_subset t s test)).trans htGap)
  exact abs_le.mpr ⟨by linarith, hS⟩

private theorem integer_interval_shift_sdiff (a b d : ℤ) :
    (Finset.Icc (a+d) (b+d) \ Finset.Icc a b).card ≤ d.natAbs := by
  by_cases hd : 0 ≤ d
  · have h : Finset.Icc (a+d) (b+d) \ Finset.Icc a b ⊆ Finset.Ioc b (b+d) := by
      intro x hx
      simp only [Finset.mem_sdiff,Finset.mem_Icc,Finset.mem_Ioc] at hx ⊢
      omega
    apply (Finset.card_le_card h).trans
    rw [Int.card_Ioc]
    have hd' := Int.natAbs_of_nonneg hd
    omega
  · have h : Finset.Icc (a+d) (b+d) \ Finset.Icc a b ⊆ Finset.Ico (a+d) a := by
      intro x hx
      simp only [Finset.mem_sdiff,Finset.mem_Icc,Finset.mem_Ico] at hx ⊢
      omega
    apply (Finset.card_le_card h).trans
    rw [Int.card_Ico]
    have hd' := Int.natAbs_of_nonneg (show 0 ≤ -d by omega)
    rw [Int.natAbs_neg] at hd'
    omega

/-- Translating a uniform integer error by δ changes any Boolean acceptance
probability by at most |δ| over the original interval size. -/
theorem unifInt_translation_gap (B : ℕ) (δ : ℤ) (test : ℤ → Bool) :
    |(((unifInt B).map fun z => test (z+δ)) true).toReal -
      (((unifInt B).map test) true).toReal| ≤ (δ.natAbs : ℝ)/(2*B+1) := by
  classical
  let lo : ℤ := -(B : ℤ)
  let hi : ℤ := B
  let s := Finset.Icc lo hi
  let t := Finset.Icc (lo+δ) (hi+δ)
  have hs : s.Nonempty := ⟨0,Finset.mem_Icc.mpr (by dsimp [lo,hi]; omega)⟩
  have ht : t.Nonempty := ⟨δ,Finset.mem_Icc.mpr (by dsimp [lo,hi]; omega)⟩
  have hc : s.card = 2*B+1 := by
    unfold s
    rw [Int.card_Icc]
    dsimp [lo,hi]
    omega
  have hm : s.card = t.card := by
    unfold s t
    rw [Int.card_Icc,Int.card_Icc]
    congr 1
    ring
  have hTS := integer_interval_shift_sdiff lo hi δ
  have hST := integer_interval_shift_sdiff (lo+δ) (hi+δ) (-δ)
  simp only [add_neg_cancel_right, Int.natAbs_neg] at hST
  have hp :
      (((PMF.uniformOfFinset s hs).map fun z => test (z+δ)) true).toReal =
      (((PMF.uniformOfFinset t ht).map test) true).toReal := by
    rw [uniformFinset_test_probability,uniformFinset_test_probability,hm]
    congr 1
    have hFilter : (s.filter fun x => test (x+δ) = true).card =
        (t.filter fun x => test x = true).card := by
      apply Finset.card_bij (fun x _ => x+δ)
      · intro x hx
        simp only [Finset.mem_filter, s,t,Finset.mem_Icc] at hx ⊢
        exact ⟨⟨by omega,by omega⟩,hx.2⟩
      · intro x hx y hy he
        omega
      · intro y hy
        refine ⟨y-δ,?_,by omega⟩
        simp only [Finset.mem_filter,s,t,Finset.mem_Icc] at hy ⊢
        exact ⟨⟨by omega,by omega⟩,by simpa using hy.2⟩
    exact_mod_cast hFilter
  change |(((MinSumClust.unifOr s 0).map fun z => test (z+δ)) true).toReal -
    (((MinSumClust.unifOr s 0).map test) true).toReal| ≤ _
  rw [MinSumClust.unifOr,dif_pos hs,hp,abs_sub_comm]
  have h := equalCard_uniform_gap s t hs ht hm δ.natAbs hST hTS test
  rw [hc, Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at h
  exact h

private theorem translatedInteger_eventApprox (B : ℕ) (shift : ℤ) :
    EventApprox ((unifInt B).map (fun z => z+shift)) (unifInt B)
      (ENNReal.ofReal ((shift.natAbs : ℝ)/(2*B+1))) := by
  classical
  apply EventApprox.ofReal_error (by positivity)
  intro S
  have hEvent (law : PMF ℤ) :
      law.toOuterMeasure S = ((law.map fun z => decide (z ∈ S)) true) := by
    rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
    congr 1
    ext z
    simp
  rw [hEvent,hEvent,PMF.map_comp]
  exact unifInt_translation_gap B shift (fun z => decide (z ∈ S))

private theorem eventApprox_mono {α : Type} {left right : PMF α} {a b : ℝ≥0∞}
    (h : EventApprox left right a) (he : a ≤ b) : EventApprox left right b := by
  intro S
  exact ⟨(h S).1.trans (add_le_add_right he _),(h S).2.trans (add_le_add_right he _)⟩

/-- Uniform coordinatewise majorants add across arbitrary deterministic shifts
of independent integer noise. -/
theorem unifInt_vector_translation_gap (B : ℕ) {k : ℕ} (shift : Fin k → ℤ) (D : ℕ)
    (hShift : ∀ j, (shift j).natAbs ≤ D) :
    EventApprox ((iidVec (unifInt B) k).map (fun z j => z j + shift j)) (iidVec (unifInt B) k)
      ((k : ℝ≥0∞) * ENNReal.ofReal ((D : ℝ)/(2*B+1))) := by
  let err := ENNReal.ofReal ((D : ℝ)/(2*B+1))
  change EventApprox _ _ ((k : ℝ≥0∞)*err)
  induction k with
  | zero =>
    have he : (fun z : Fin 0 → ℤ => (fun j => z j + shift j)) = id := by
      funext u i
      exact Fin.elim0 i
    rw [he,PMF.map_id]
    exact EventApprox.refl _ _
  | succ k ih =>
    let tailShift : Fin k → ℤ := fun i => shift i.succ
    let shifted := (unifInt B).map (fun x => x + shift 0)
    let tail := (iidVec (unifInt B) k).map (fun x i => x i + tailShift i)
    have hShiftTail := ih tailShift (fun j => hShift j.succ)
    have headErr : EventApprox shifted (unifInt B) err := by
      apply eventApprox_mono (translatedInteger_eventApprox B (shift 0))
      exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
        (by exact_mod_cast hShift 0) (by positivity))
    have hl :
        (iidVec (unifInt B) (k+1)).map (fun z j => z j+shift j) =
          shifted.bind fun x => tail.map (Fin.cons x) := by
      simp only [iidVec,shifted,tail,PMF.map_bind,PMF.bind_map,PMF.map_comp,Function.comp_def]
      congr 1
      funext a
      congr 1
      funext v j
      refine Fin.cases ?_ (fun i => ?_) j
      · simp
      · simp [tailShift]
    rw [hl,iidVec,show ((k+1 : ℕ):ℝ≥0∞)*err = err + (k:ℝ≥0∞)*err by
      simp only [Nat.cast_succ,add_mul,one_mul]; exact add_comm _ _]
    apply EventApprox.bind headErr
    intro x
    exact hShiftTail.map (fun v : Fin k → ℤ => Fin.cons x v : (Fin k → ℤ) → Fin (k+1) → ℤ)

/-- The same shift estimate holds for field-valued sums after reducing the
independent signed noise and perturbation integers modulo the modulus. -/
theorem zmod_uniform_noise_translation_gap (q B k : ℕ) (shift : Fin k → ℤ) (D : ℕ)
    (hShift : ∀ j, (shift j).natAbs ≤ D) (base : Fin k → ZMod q) :
    let law := iidVec (unifInt B) k
    EventApprox (law.map fun z j => base j + ((z j + shift j : ℤ) : ZMod q))
      (law.map fun z j => base j + (z j : ZMod q))
      ((k : ℝ≥0∞) * ENNReal.ofReal ((D : ℝ)/(2*B+1))) := by
  have h := (unifInt_vector_translation_gap B shift D hShift).map
    (fun z (j : Fin k) => base j + (z j : ZMod q))
  simpa only [PMF.map_comp,Function.comp_def] using h

open scoped BigOperators

private theorem sum_binary_digits (v k : ℕ) (hv : v < 2 ^ k) :
    (∑ t ∈ Finset.range k, if v.testBit t then 2 ^ t else 0) = v := by
  have hfilter : (Finset.range k).filter (fun t => v.testBit t) = v.bitIndices.toFinset := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset, Nat.mem_bitIndices]
    refine ⟨And.right, fun ht => ⟨?_, ht⟩⟩
    by_contra h
    have hvt : v < 2 ^ t := lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) (by omega))
    simp [Nat.testBit_eq_false_of_lt hvt] at ht
  rw [← Finset.sum_filter, hfilter, List.sum_toFinset _ v.bitIndices_nodup]
  exact v.sum_map_two_pow_bitIndices

/-- The published binary digit decomposition is a right inverse to left multiplication
by the gadget matrix, including when its binary blocks are padded with extra columns. -/
theorem gadget_mul_gadgetInv {q n m c : ℕ} [NeZero q]
    (hq : 1 < q) (hm : n * Nat.clog 2 q ≤ m)
    (P : Matrix (Fin n) (Fin c) (ZMod q)) :
    gadget q n m * gadgetInv q n m P = P := by
  classical
  let k := Nat.clog 2 q
  have hk : 0 < k := by
    by_contra h
    have he : k = 0 := by omega
    have hqk : q ≤ 2 ^ k := Nat.le_pow_clog (by decide) q
    simp [he] at hqk
    omega
  ext i j
  rw [Matrix.mul_apply]
  let sameRow (r : Fin m) : Prop := r.val < k * n ∧ r.val / k = i.val
  let digitColumn (t : Fin k) : Fin m := ⟨k * i.val + t.val, by
    have hstep := Nat.mul_le_mul_left k i.isLt
    rw [Nat.mul_succ] at hstep
    have hb : k * n ≤ m := by simpa [k, Nat.mul_comm] using hm
    omega⟩
  have hcolumnBound (t : Fin k) : (digitColumn t).val < k * n := by
    change k * i.val + t.val < k * n
    have hstep := Nat.mul_le_mul_left k i.isLt
    rw [Nat.mul_succ] at hstep
    omega
  have hcolumnDiv (t : Fin k) : (digitColumn t).val / k = i.val := by
    simp [digitColumn, Nat.mul_add_div hk, Nat.div_eq_of_lt t.isLt]
  have hcolumnMod (t : Fin k) : (digitColumn t).val % k = t.val := by
    simp [digitColumn, Nat.mod_eq_of_lt t.isLt]
  calc
    (∑ r : Fin m, gadget q n m i r * gadgetInv q n m P r j) =
        ∑ r ∈ Finset.univ.filter sameRow, gadget q n m i r * gadgetInv q n m P r j := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro r _ hr
      have hnr : ¬ sameRow r := by simpa using hr
      have hg : gadget q n m i r = 0 := by
        change (if sameRow r then (2 : ZMod q) ^ (r.val % k) else 0) = 0
        exact if_neg hnr
      rw [hg, zero_mul]
    _ = ∑ t : Fin k, if (P i j).val.testBit t.val then (2 : ZMod q) ^ t.val else 0 := by
      apply Finset.sum_bij'
        (fun r _ => (⟨r.val % k, Nat.mod_lt _ hk⟩ : Fin k)) (fun t _ => digitColumn t)
      · simp
      · intro t _
        simp [sameRow, hcolumnBound t, hcolumnDiv t]
      · intro r hr
        have hh : r.val / k = i.val := (Finset.mem_filter.mp hr).2.2
        apply Fin.ext
        change k * i.val + r.val % k = r.val
        rw [← hh]
        exact Nat.div_add_mod _ _
      · intro t _
        apply Fin.ext
        exact hcolumnMod t
      · intro r hr
        have hh := (Finset.mem_filter.mp hr).2
        have hi : (⟨r.val / k, Nat.div_lt_of_lt_mul hh.1⟩ : Fin n) = i := Fin.ext hh.2
        change
          (if r.val < k * n ∧ r.val / k = i.val then (2 : ZMod q) ^ (r.val % k) else 0) *
            (if h : r.val < k * n then
              if (P ⟨r.val / k, Nat.div_lt_of_lt_mul h⟩ j).val.testBit (r.val % k)
              then 1 else 0
              else 0) = _
        rw [if_pos hh, dif_pos hh.1, hi]
        split <;> simp [*]
    _ = P i j := by
      rw [Fin.sum_univ_eq_sum_range
        (fun t : ℕ => if (P i j).val.testBit t then (2 : ZMod q) ^ t else 0)]
      have hv : (P i j).val < 2 ^ k :=
        (ZMod.val_lt (P i j)).trans_le (Nat.le_pow_clog (by decide) q)
      have hsum := congrArg (fun a : ℕ => (a : ZMod q)) (sum_binary_digits _ _ hv)
      simpa only [Nat.cast_sum, Nat.cast_ite, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_zero,
        ZMod.natCast_zmod_val] using hsum

/-- For a fixed bounded Gaussian realization, the change to the dynamic output
is a small additive shift of its independent smudging noise. -/
theorem pps_hybrid45_fixed_noise_gap (H : HomEval) (c : ℕ) (hH : H.Valid c)
    (q n m N lam istar : ℕ) [NeZero q] (hq : q.Prime) (hm : m = n * Nat.clog 2 q)
    (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 N) (hi : istar ∈ Finset.Icc 1 N)
    (payload : Bool)
    (hWhich : (payload = true ∧ istar ∉ S) ∨ (payload = false ∧ istar ∈ S))
    (A : Matrix (Fin n) (Fin (Nat.clog 2 N*m)) (ZMod q)) (s : Fin n → ZMod q)
    (e : Fin (Nat.clog 2 N*m) → ℤ) (ep : Fin lam → ℤ)
    (P : Matrix (Fin n) (Fin lam) (ZMod q)) (tg : Fin lam → ZMod q)
    (T U R : ℕ) (he : ∀ j, |e j| ≤ (T : ℤ)) (hep : ∀ j, |ep j| ≤ (U : ℤ)) :
    let HS := H.evalFX q n m (Nat.clog 2 N) A (memCircuit N S) (encvec N istar)
    let AS := H.evalF q n m (Nat.clog 2 N) A (memCircuit N S)
    let cVec (j : Fin (Nat.clog 2 N*m)) :=
      (∑ t, s t * (A-kronG q n m (Nat.clog 2 N) (encvec N istar)) t j) + (e j : ZMod q)
    let orig (et : Fin lam → ZMod q) := figD q n m lam s P et tg (encMat q AS)
    let revised (et : Fin lam → ZMod q) (j : Fin lam) :=
      (∑ k, cVec k * (HS * gadgetInv q n m P) k j) + et j + tg j -
        (if payload then (∑ t, s t * P t j) + (ep j : ZMod q) else 0)
    let eta := iidVec ((unifInt R).map fun z : ℤ => (z : ZMod q)) lam
    EventApprox (eta.map orig) (eta.map revised)
      ((lam : ℝ≥0∞) * ENNReal.ofReal
        (((U + (Nat.clog 2 N*m)*m*T*normInf HS : ℕ) : ℝ)/(2*R+1))) := by
  dsimp only
  let HS := H.evalFX q n m (Nat.clog 2 N) A (memCircuit N S) (encvec N istar)
  let AS := H.evalF q n m (Nat.clog 2 N) A (memCircuit N S)
  let B := A-kronG q n m (Nat.clog 2 N) (encvec N istar)
  have hMem := memCircuit_eval_encvec N S hS istar hi
  have hOut : (memCircuit N S).outs.length = 1 := by
    have h := congrArg List.length hMem
    simpa only [RestrictedDec.Circuit.eval,List.length_map,List.length_cons,List.length_nil] using h
  have hx : (encvec N istar).length = Nat.clog 2 N := by simp [encvec,AvoidPlast.fixedBits]
  have hIdent := (hH q n m (Nat.clog 2 N) hq hm.ge A (memCircuit N S) (encvec N istar) hOut hx).1
  have hAS : AS = B * HS + (if !payload then gadget q n m else 0) := by
    change B * HS = AS -
      (if ((memCircuit N S).eval (encvec N istar)).headD false then 1 else 0 : ZMod q) •
        gadget q n m at hIdent
    rw [hMem] at hIdent
    have hRearrange := congrArg (fun M => M +
      (if ([decide (istar ∈ S)] : Str).headD false then 1 else 0 : ZMod q) • gadget q n m) hIdent
    rw [sub_add_cancel] at hRearrange
    rcases hWhich with ⟨hPayload,hNo⟩ | ⟨hPayload,hYes⟩
    · simpa [hPayload,hNo] using hRearrange.symm
    · simpa [hPayload,hYes] using hRearrange.symm
  have hG : gadget q n m * gadgetInv q n m P = P :=
    gadget_mul_gadgetInv (q:=q) (n:=n) (m:=m) hq.one_lt hm.ge P
  let extra (j : Fin lam) : ℤ := if payload then ep j else 0
  have hExtra (j : Fin lam) : |extra j| ≤ (U : ℤ) := by
    unfold extra
    split
    · exact hep j
    · simp
  obtain ⟨shift,hShift,hShiftBound⟩ := PPSLattice.FiniteCoins.construction46_noise_bound
    HS P e extra he hExtra
  let cVec (j : Fin (Nat.clog 2 N*m)) := (∑ t, s t * B t j) + (e j : ZMod q)
  let fixed (j : Fin lam) :=
    (∑ k, cVec k * (HS * gadgetInv q n m P) k j) + tg j -
      (if payload then (∑ t, s t * P t j) + (ep j : ZMod q) else 0)
  have hEq (et : Fin lam → ZMod q) (j : Fin lam) :
      figD q n m lam s P et tg (encMat q AS) j = fixed j + et j + (shift j : ZMod q) := by
    rw [figD_hybrid_decomposition B AS HS (gadget q n m) P s (fun j => (e j : ZMod q))
      et tg (!payload) hAS hG, hShift]
    cases payload <;> simp only [Bool.not_false,Bool.not_true,ite_true,Bool.false_eq_true,if_false,
      fixed,extra,cVec,Int.cast_zero] <;> abel
  have hAbs (j : Fin lam) : (shift j).natAbs ≤ U + (Nat.clog 2 N*m)*m*T*normInf HS := by
    rw [← Int.ofNat_le,Int.natCast_natAbs]
    exact hShiftBound j
  have hg := zmod_uniform_noise_translation_gap q R lam shift
    (U + (Nat.clog 2 N*m)*m*T*normInf HS) hAbs fixed
  rw [← iidVec_map_coordinates]
  simp only [PMF.map_comp,Function.comp_def]
  have hLeft : (fun z : Fin lam → ℤ => figD q n m lam s P (fun j => (z j : ZMod q)) tg (encMat q AS)) =
      (fun z j => fixed j + ((z j+shift j : ℤ) : ZMod q)) := by
    funext z j
    rw [hEq,Int.cast_add,add_assoc]
  have hRight : (fun z : Fin lam → ℤ => fun j =>
      (∑ k, cVec k * (HS*gadgetInv q n m P) k j) + (z j : ZMod q) + tg j -
        (if payload then (∑ t, s t * P t j) + (ep j : ZMod q) else 0)) =
      (fun z j => fixed j + (z j : ZMod q)) := by
    funext z j
    unfold fixed
    abel
  change EventApprox ((_ : PMF (Fin lam → ℤ)).map _) ((_ : PMF (Fin lam → ℤ)).map _) _
  rw [hLeft,hRight]
  exact hg

/-- Changing two deterministic functions only on an exceptional set loses at
most the probability of that set, even after testing any output event. -/
theorem pmf_map_agree_outside_event {α β : Type} (p : PMF α)
    (f g : α → β) (exception : Set α) (h : ∀ x ∉ exception, f x = g x) :
    EventApprox (p.map f) (p.map g) (p.toOuterMeasure exception) := by
  intro S
  rw [PMF.toOuterMeasure_map_apply,PMF.toOuterMeasure_map_apply]
  have hf : f ⁻¹' S ⊆ g ⁻¹' S ∪ exception := by
    intro x hx
    by_cases he : x ∈ exception
    · exact Or.inr he
    · exact Or.inl (by simpa only [Set.mem_preimage,← h x he] using hx)
  have hg : g ⁻¹' S ⊆ f ⁻¹' S ∪ exception := by
    intro x hx
    by_cases he : x ∈ exception
    · exact Or.inr he
    · exact Or.inl (by simpa only [Set.mem_preimage,h x he] using hx)
  exact ⟨(p.toOuterMeasure.mono hf).trans (MeasureTheory.measure_union_le (μ:=p.toOuterMeasure) _ _),
    (p.toOuterMeasure.mono hg).trans (MeasureTheory.measure_union_le (μ:=p.toOuterMeasure) _ _)⟩

/-- Truncate a signed Gaussian by sending the exceptional samples to zero. -/
noncomputable def truncateGaussian (σ : ℝ) (T : ℕ) : PMF ℤ :=
  (dGauss σ).map fun z => if z.natAbs ≤ T then z else 0

theorem truncateGaussian_support_bound (σ : ℝ) (T : ℕ) (z : ℤ)
    (hz : z ∈ (truncateGaussian σ T).support) : |z| ≤ (T : ℤ) := by
  unfold truncateGaussian at hz
  obtain ⟨x,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
  split
  · rename_i hx
    rw [← Int.natCast_natAbs]
    exact Int.ofNat_le.mpr hx
  · simp

theorem truncateGaussian_eventApprox (σ : ℝ) (T : ℕ) :
    EventApprox (dGauss σ) (truncateGaussian σ T)
      ((dGauss σ).toOuterMeasure {z | T < Int.natAbs z}) := by
  have h := pmf_map_agree_outside_event (dGauss σ) id (fun z => if z.natAbs ≤ T then z else 0)
    {z | T < Int.natAbs z} (by
      intro x hx
      have hX : x.natAbs ≤ T := Nat.le_of_not_gt hx
      simp only [id_eq,if_pos hX])
  simpa only [PMF.map_id,truncateGaussian] using h

/-- Replacing the common scalar Gaussian law in the two Figure 1 blocks
incurs at most the sum of their independent-coordinate losses. -/
theorem ppsFigureHybridRawWithNoise_approx (P : Params) (H : HomEval)
    (payload rewritten : Bool) (lam N istar : ℕ) (crs muA : Str) (S : Finset ℕ)
    (left right : PMF (ZMod (P.q lam N))) (ε : ℝ≥0∞) (h : EventApprox left right ε) :
    EventApprox (ppsFigureHybridRawWithNoise P H payload rewritten lam N istar crs muA S left)
      (ppsFigureHybridRawWithNoise P H payload rewritten lam N istar crs muA S right)
      (((Nat.clog 2 N * P.m lam N + lam : ℕ) : ℝ≥0∞)*ε) := by
  unfold ppsFigureHybridRawWithNoise
  dsimp only
  rw [Nat.cast_add,add_mul]
  let a := Nat.clog 2 N * P.m lam N
  have hNoise := h.iidVec_bound a
  cases payload <;> cases rewritten <;> simp only [Bool.true_and,Bool.false_and,if_true,
    Bool.false_eq_true,if_false]
  all_goals
    apply EventApprox.bind_kernel
    intro mu
    apply EventApprox.bind_kernel
    intro s
    apply EventApprox.bind hNoise
    intro e
    apply EventApprox.bind_kernel
    intro Pm
    apply EventApprox.bind_kernel
    intro tg
    apply EventApprox.bind_kernel
    intro et
  all_goals first
    | apply EventApprox.bind_input (h.iidVec_bound lam)
    | exact EventApprox.refl _ _

private theorem iidVec_support_each {α : Type} (law : PMF α) (n : ℕ)
    (x : Fin n → α) (hx : x ∈ (iidVec law n).support) (i : Fin n) :
    x i ∈ law.support := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [iidVec,PMF.mem_support_bind_iff] at hx
    obtain ⟨a,ha,hm⟩ := hx
    obtain ⟨t,ht,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hm
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [Fin.cons_zero] using ha
    · simpa only [Fin.cons_succ] using ih t ht j

private theorem eventApprox_bind_kernel_support {α β : Type} (p : PMF α)
    (f g : α → PMF β) (E : ℝ≥0∞)
    (h : ∀ a ∈ p.support, EventApprox (f a) (g a) E) :
    EventApprox (p.bind f) (p.bind g) E := by
  classical
  let both (a : α) := if a ∈ p.support then f a else g a
  have he : p.bind f = p.bind both := key_bind_eq_on_support _ _ _ fun a ha => by
    simp only [both,if_pos ha]
  rw [he]
  apply EventApprox.bind_kernel
  intro a
  by_cases ha : a ∈ p.support
  · simpa only [both,if_pos ha] using h a ha
  · exact (by simpa only [both,if_neg ha] using EventApprox.refl (g a) E)

private theorem encElems_split_output (q lam : ℕ) (r : List ℕ)
    (xs ys : List (ZMod q)) :
    encElems q lam 0 r (xs++ys) = encElems q lam 0 r xs ++ encElems q lam xs.length r ys := by
  unfold encElems
  rw [List.mapIdx_append,List.flatten_append]
  congr 1
  simp only [Nat.add_zero,Nat.add_comm]

private theorem ppsPackedFigure_eq_original (q n m N lam i : ℕ)
    (A : Matrix (Fin n) (Fin (Nat.clog 2 N*m)) (ZMod q))
    (s : Fin n→ZMod q) (e : Fin (Nat.clog 2 N*m)→ZMod q)
    (Pm : Matrix (Fin n) (Fin lam) (ZMod q)) (et tg : Fin lam→ZMod q)
    (mu : Str) (r : List ℕ) (input : Str) :
    let cVec : Fin (Nat.clog 2 N*m) → ZMod q := fun j =>
      (∑ t, s t * (A-kronG q n m (Nat.clog 2 N) (encvec N i)) t j) + e j
    let pre := List.ofFn cVec ++ List.ofFn (fun t : Fin (n*lam) =>
      Pm (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2)
    encElems q lam 0 r (pre ++ List.ofFn (figD q n m lam s Pm et tg input)) ++
      (List.ofFn fun j : Fin lam => xor (round2 (tg j)) (mu.getD j.val false)) =
      figOut q n m N lam A s e Pm et tg i mu r input := by
  dsimp only
  rw [figOut_eq_pre_append_dynamic,encElems_split_output]
  simp only [figPreOut, figDynamicOut,List.length_append,List.length_ofFn,List.append_assoc]

/-- Clamped coordinate laws satisfy the exact H4 to H5 bound with no tail
event remaining. This comparison uses the original nonlinear encoders. -/
theorem ppsFigureRaw_clamped_comparison (P : Params) (c : ℕ) (hP : P.Valid c)
    (H : HomEval) (hH : H.Valid c) (payload : Bool) (lam N istar : ℕ) (crs muA : Str)
    (T : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 N) (hi : istar ∈ Finset.Icc 1 N)
    (hWhich : (payload = true ∧ istar ∉ S) ∨ (payload = false ∧ istar ∈ S)) :
    let q := P.q lam N
    let n := P.n lam N
    let m := P.m lam N
    let A := decMat q n (Nat.clog 2 N*m) crs
    let HS := H.evalFX q n m (Nat.clog 2 N) A (memCircuit N S) (encvec N istar)
    let law := (truncateGaussian (P.chi lam N) T).map fun z : ℤ => (z : ZMod q)
    let radius := ⌊Real.sqrt m * P.chit lam N⌋₊
    EventApprox (ppsFigureHybridRawWithNoise P H payload false lam N istar crs muA S law)
      (ppsFigureHybridRawWithNoise P H payload true lam N istar crs muA S law)
      ((lam : ℝ≥0∞) * ENNReal.ofReal
        (((T + (Nat.clog 2 N*m)*m*T*normInf HS : ℕ) : ℝ)/(2*radius+1))) := by
  dsimp only
  have hN := (Finset.mem_Icc.mp hi).1.trans (Finset.mem_Icc.mp hi).2
  have hq := (hP.1 lam N hN).1
  have : NeZero (P.q lam N) := ⟨hq.ne_zero⟩
  unfold ppsFigureHybridRawWithNoise
  dsimp only
  apply EventApprox.bind_kernel
  intro mu
  apply EventApprox.bind_kernel
  intro s
  rw [← iidVec_map_coordinates]
  simp only [PMF.bind_map,Function.comp_def]
  apply eventApprox_bind_kernel_support
  intro e hE
  apply EventApprox.bind_kernel
  intro Pm
  apply EventApprox.bind_kernel
  intro tg
  let q := P.q lam N
  let n := P.n lam N
  let m := P.m lam N
  let a := Nat.clog 2 N*m
  let A := decMat q n a crs
  let etLaw := iidVec ((unifInt ⌊Real.sqrt m * P.chit lam N⌋₊).map
    (fun z : ℤ => (z : ZMod q))) lam
  let quot := iidVec (MinSumClust.unifOr (Finset.range (2^(Nat.clog 2 q + lam)/q)) 0)
    (a+n*lam+lam)
  let epLaw := if payload then iidVec (truncateGaussian (P.chi lam N) T) lam else PMF.pure 0
  let HS := H.evalFX q n m (Nat.clog 2 N) A (memCircuit N S) (encvec N istar)
  let AS := H.evalF q n m (Nat.clog 2 N) A (memCircuit N S)
  let eMod (k : Fin a) : ZMod q := (e k : ZMod q)
  let cVec (k : Fin a) := (∑ t, s t * (A-kronG q n m (Nat.clog 2 N) (encvec N istar)) t k) + eMod k
  let original (et : Fin lam → ZMod q) (r : Fin (a+n*lam+lam) → ℕ) :=
    figOut q n m N lam A s eMod Pm et tg istar mu (List.ofFn r) (encMat q AS)
  let revised (ep : Fin lam → ℤ) (et : Fin lam → ZMod q) (r : Fin (a+n*lam+lam) → ℕ) :=
    let d (j : Fin lam) := (∑ k, cVec k * (HS*gadgetInv q n m Pm) k j) + et j + tg j -
      (if payload then (∑ t, s t * Pm t j) + (ep j : ZMod q) else 0)
    let pre := List.ofFn cVec ++ List.ofFn (fun t : Fin (n*lam) =>
      Pm (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2)
    encElems q lam 0 (List.ofFn r) (pre ++ List.ofFn d) ++
      (List.ofFn fun j : Fin lam => xor (round2 (tg j)) (mu.getD j.val false))
  have eph : ∀ ep ∈ epLaw.support, ∀ j, |ep j| ≤ (T : ℤ) := by
    intro ep hEp j
    cases hPayload : payload
    · simp only [epLaw,hPayload,Bool.false_eq_true,if_false,PMF.mem_support_pure_iff] at hEp
      simp [hEp]
    · simp only [epLaw,hPayload,if_true] at hEp
      exact truncateGaussian_support_bound _ _ _ (iidVec_support_each _ _ ep hEp j)
  have hLeft : (etLaw.bind fun et => quot.map (original et)) =
      epLaw.bind fun _ => etLaw.bind fun et => quot.map (original et) := (PMF.bind_const _ _).symm
  have hEpMap :
      (if payload then iidVec ((truncateGaussian (P.chi lam N) T).map
          (fun z : ℤ => (z : ZMod q))) lam else PMF.pure (fun _ => 0)) =
        epLaw.map (fun ep j => (ep j : ZMod q)) := by
    cases payload <;>
      simp only [epLaw,Bool.false_eq_true,if_false,if_true,PMF.pure_map,iidVec_map_coordinates]
    congr 1
    funext j
    simp
  simp only [Bool.and_false,Bool.and_true,Bool.false_eq_true,if_false,if_true,PMF.pure_bind]
  rw [hEpMap]
  simp only [PMF.bind_map,Function.comp_def]
  change EventApprox (etLaw.bind fun et => quot.map (original et))
    (etLaw.bind fun et => epLaw.bind fun ep => quot.map (revised ep et)) _
  rw [hLeft,PMF.bind_comm etLaw epLaw]
  apply eventApprox_bind_kernel_support
  intro ep hEp
  simp only [PMF.map,Function.comp_def]
  rw [PMF.bind_comm etLaw quot,PMF.bind_comm etLaw quot]
  apply EventApprox.bind_kernel
  intro r
  let pre := List.ofFn cVec ++ List.ofFn (fun t : Fin (n*lam) =>
    Pm (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2)
  let pack (d : Fin lam → ZMod q) :=
    encElems q lam 0 (List.ofFn r) (pre ++ List.ofFn d) ++
      (List.ofFn fun j : Fin lam => xor (round2 (tg j)) (mu.getD j.val false))
  have h := (pps_hybrid45_fixed_noise_gap H c hH q n m N lam istar hq rfl
    S hS hi payload hWhich A s e ep Pm tg T T ⌊Real.sqrt m * P.chit lam N⌋₊ (fun j =>
      truncateGaussian_support_bound _ _ _ (iidVec_support_each _ _ e hE j)) (eph ep hEp)).map pack
  simp only [PMF.map_comp,Function.comp_def] at h
  change EventApprox (etLaw.map (fun et => original et r)) (etLaw.map (fun et => revised ep et r)) _
  have hPack (et : Fin lam → ZMod q) :
      pack (figD q n m lam s Pm et tg (encMat q AS)) = original et r :=
    ppsPackedFigure_eq_original q n m N lam istar A s eMod Pm et tg mu (List.ofFn r) (encMat q AS)
  change EventApprox (etLaw.map (fun et => pack (figD q n m lam s Pm et tg (encMat q AS))))
    (etLaw.map (fun et => revised ep et r)) _ at h
  rw [show (fun et => pack (figD q n m lam s Pm et tg (encMat q AS))) =
    (fun et => original et r) from funext hPack] at h
  exact h

private theorem decBin_lt_two_pow_length (w : Str) : decBin w < 2 ^ w.length := by
  induction w with
  | nil => decide
  | cons b w ih =>
    change Nat.bit b (decBin w) < 2^(w.length + 1)
    rw [pow_succ]
    cases b <;> simp [Nat.bit] <;> omega

private theorem clog_le_encBin_length (x : ℕ) : Nat.clog 2 x ≤ (encBin x).length := by
  apply Nat.clog_le_of_le_pow
  simpa only [smudge_decBin_encBin_checked] using (decBin_lt_two_pow_length (encBin x)).le

private theorem encBin_length_le_of_lt_pow (x width : ℕ) (h : x < 2 ^ width) :
    (encBin x).length ≤ width := by
  induction x using Nat.binaryRec' generalizing width with
  | zero => simp [encBin]
  | bit b x hb ih =>
    cases width with
    | zero =>
      have hz : x = 0 := by
        rw [Nat.bit_val] at h
        omega
      have he : b = true := hb hz
      subst x
      subst b
      norm_num [Nat.bit] at h
    | succ width =>
      have hx : x < 2 ^ width := by
        rw [Nat.bit_val, pow_succ] at h
        omega
      have hlen := ih width hx
      change (Nat.bit b x).bits.length ≤ _
      rw [Nat.bits_append_bit x b hb, List.length_cons]
      exact Nat.succ_le_succ hlen

private theorem adversary_supported_population_size (A : RestrictedDec.Adversary)
    (lam : ℕ) (r : Str × Str) (hr : r ∈ (A.activate lam [] (BeyondDS.tup [])).support) :
    (encBin (decBin ((BeyondDS.untup r.2).getD 0 []))).length ≤ A.p.eval lam := by
  have hm : r.2.length ≤ A.p.eval lam := by
    rw [RestrictedDec.Adversary.activate,PMF.support_map] at hr
    obtain ⟨coins,_,rfl⟩ := hr
    simp only [List.length_take]
    exact min_le_left _ _
  have hl := BeyondDS.untup_field_length_le r.2 0
  exact (encBin_length_le_of_lt_pow _ _ (decBin_lt_two_pow_length _)).trans (hl.trans hm)

/-- The number of field coordinates in the Figure 1 output is bounded by
one polynomial on every population that a given adversary can choose. -/
theorem pps_field_and_dimension_polynomial (P : Params) (c : ℕ) (hP : P.Valid c)
    (A : RestrictedDec.Adversary) :
    ∃ p : Polynomial ℕ, ∀ lam r, r ∈ (A.activate lam [] (BeyondDS.tup [])).support →
      let N := decBin ((BeyondDS.untup r.2).getD 0 [])
      1 ≤ N → Nat.clog 2 N * P.m lam N + P.n lam N * lam + lam ≤ p.eval lam ∧
        P.n lam N ≤ p.eval lam ∧ P.m lam N ≤ p.eval lam := by
  obtain ⟨expN,hNum⟩ := hP.2.1
  let code (a : ℕ × ℕ) := BeyondDS.tup [encNat a.1,encBin a.2]
  let base (a : ℕ × ℕ) := a.1+(encBin a.2).length+3
  have hQ : PolyTimeOn code (fun a => encBin (P.q a.1 a.2)) := hP.2.2.1 P.q (by simp)
  have hbase (a : ℕ × ℕ) : 2 ≤ base a := by dsimp [base]; omega
  have hCode (a : ℕ × ℕ) : (code a).length ≤ (base a)^2 := by
    have he : (code a).length = 2*base a := by
      unfold code base
      rw [BeyondDS.tup_length_eq]
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_cons,
        List.length_nil,add_zero,encNat,List.length_append,List.length_replicate]
      omega
    rw [he,pow_two]
    exact Nat.mul_le_mul_right _ (hbase a)
  obtain ⟨expQ,hMod⟩ := hQ.outputLength_le_pow_of_inputLength_le_pow base 2 hbase hCode
  let exp := expN+expQ+1
  let polynomial := (X + A.p + C 3 : Polynomial ℕ)^(exp+2)
  refine ⟨polynomial, ?_⟩
  intro lam r hr
  dsimp only
  let N := decBin ((BeyondDS.untup r.2).getD 0 [])
  intro hN
  let b := lam + A.p.eval lam + 3
  have hb : 2 ≤ b := by dsimp [b]; omega
  have hEnc : (encBin N).length ≤ A.p.eval lam := adversary_supported_population_size A lam r hr
  have hClog := (clog_le_encBin_length N).trans hEnc
  have hL : lam ≤ b := by dsimp [b]; omega
  have hC : Nat.clog 2 N ≤ b := by dsimp [b]; omega
  have hBase : base (lam,N) ≤ b := by dsimp [base,b]; omega
  have hq : Nat.clog 2 (P.q lam N) ≤ b^expQ :=
    ((clog_le_encBin_length _).trans (hMod (lam,N))).trans (Nat.pow_le_pow_left hBase _)
  have hn : P.n lam N ≤ b^expN :=
    (hNum lam N hN).1.trans (Nat.pow_le_pow_left (by dsimp [b]; omega) _)
  have hFirst : Nat.clog 2 N * P.m lam N ≤ b^exp := by
    calc
      _ ≤ b * (b^expN * b^expQ) := Nat.mul_le_mul hC (Nat.mul_le_mul hn hq)
      _ = _ := by dsimp [exp]; rw [pow_succ,pow_add,mul_comm]
  have hSecond : P.n lam N * lam ≤ b^exp := by
    refine (Nat.mul_le_mul hn hL).trans ?_
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by omega) (by dsimp [exp]; omega)
  have hThird : lam ≤ b^exp := hL.trans (by
    conv_lhs => rw [← pow_one b]
    exact Nat.pow_le_pow_right (by omega) (by dsimp [exp]; omega))
  have hThree : 3 ≤ b^2 := by calc
    3 ≤ 2^2 := by decide
    _ ≤ b^2 := Nat.pow_le_pow_left hb _
  simp only [polynomial,Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C]
  change Nat.clog 2 N * P.m lam N + P.n lam N * lam + lam ≤ b^(exp+2) ∧
    P.n lam N ≤ b^(exp+2) ∧ P.m lam N ≤ b^(exp+2)
  constructor
  · calc
      _ ≤ b^exp + b^exp + b^exp := Nat.add_le_add (Nat.add_le_add hFirst hSecond) hThird
      _ = b^exp * 3 := by ring
      _ ≤ b^exp * b^2 := Nat.mul_le_mul_left _ hThree
      _ = _ := (pow_add _ _ _).symm
  · constructor
    · exact hn.trans (Nat.pow_le_pow_right (by omega) (by dsimp [exp]; omega))
    · refine (Nat.mul_le_mul hn hq).trans ?_
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by omega) (by dsimp [exp]; omega)

theorem pps_output_field_count_polynomial (P : Params) (c : ℕ) (hP : P.Valid c)
    (A : RestrictedDec.Adversary) :
    ∃ p : Polynomial ℕ, ∀ lam r, r ∈ (A.activate lam [] (BeyondDS.tup [])).support →
      let N := decBin ((BeyondDS.untup r.2).getD 0 [])
      1 ≤ N → Nat.clog 2 N * P.m lam N + P.n lam N * lam + lam ≤ p.eval lam := by
  obtain ⟨p,h⟩ := pps_field_and_dimension_polynomial P c hP A
  exact ⟨p,fun lam r hr hN => (h lam r hr hN).1⟩

/-- Pointwise changes to a conditional acceptance probability are averaged by the outer law. -/
theorem bind_true_le_add_average {α : Type} (p : PMF α)
    (f g : α → PMF Bool) (error : α → ℝ≥0∞)
    (h : ∀ a, f a true ≤ g a true + error a) :
    (p.bind f) true ≤ (p.bind g) true + ∑' a, p a * error a := by
  rw [PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum
  intro a
  rw [← mul_add]
  gcongr
  exact h a

/-- Uniform pointwise probability errors remain bounded by the same error after sampling. -/
theorem bind_true_le_add_uniform {α : Type} (p : PMF α) (f g : α → PMF Bool)
    (ε : ℝ≥0∞) (h : ∀ a, f a true ≤ g a true + ε) :
    (p.bind f) true ≤ (p.bind g) true + ε := by
  simpa only [ENNReal.tsum_mul_right, p.tsum_coe, one_mul] using
    bind_true_le_add_average p f g (fun _ => ε) h

theorem bind_true_mono {α : Type} (p : PMF α) (f g : α → PMF Bool)
    (h : ∀ a, f a true ≤ g a true) : (p.bind f) true ≤ (p.bind g) true := by
  rw [PMF.bind_apply, PMF.bind_apply]
  apply ENNReal.tsum_le_tsum
  intro a
  gcongr
  exact h a

/-- Aborting on an event can reduce acceptance by at most its probability plus the
uniform difference in the trials that continue. -/
theorem bind_abort_true_le {α : Type} (p : PMF α) (bad : α → Bool)
    (f g : α → PMF Bool) (ε : ℝ≥0∞)
    (h : ∀ a, f a true ≤ g a true + ε) :
    (p.bind f) true ≤
      (p.bind fun a => if bad a then PMF.pure false else g a) true + ε + (p.map bad) true := by
  let error (a : α) : ℝ≥0∞ := ε + if bad a then 1 else 0
  have h1 : ∀ a, f a true ≤ (if bad a then PMF.pure false else g a) true + error a := by
    intro a
    cases hb : bad a
    · simpa [hb,error] using h a
    · simpa [hb,error] using ((f a).coe_le_one true).trans
        (show (1 : ℝ≥0∞) ≤ ε + 1 from le_add_self)
  have hs : (∑' a, p a * (if bad a then (1 : ℝ≥0∞) else 0)) = (p.map bad) true := by
    rw [PMF.map_apply]
    apply tsum_congr
    intro a
    cases bad a <;> simp
  have hsum : (∑' a, p a * error a) = ε + (p.map bad) true := by
    simp only [error,mul_add,ENNReal.tsum_add, ENNReal.tsum_mul_right,p.tsum_coe,one_mul,hs]
  rw [add_assoc, ← hsum]
  exact bind_true_le_add_average p f _ error h1

/-- A middle-hybrid run can request its challenge key at most once. A uniform
pointwise bound on that single law therefore survives all adaptive query steps
with no factor for the number of allowed queries. -/
theorem runMiddleHybrid_key_gap (E : PPS) (A : RestrictedDec.Adversary)
    (lam N : ℕ) (crs msk : Str) (istar : ℕ) (payload : Bool) (nonce : Str)
    (keyLaw keyLaw' : Finset ℕ → PMF Str) (ε : ℝ≥0∞)
    (hLaw : ∀ (S : Finset ℕ), S ⊆ Finset.Icc 1 N →
      ((payload = true ∧ istar ∉ S) ∨ (payload = false ∧ istar ∈ S)) →
      ∀ (test : Str → PMF Bool),
        ((keyLaw S).bind test) true ≤ ((keyLaw' S).bind test) true + ε) :
    ∀ (fuel : ℕ) (state input : Str),
      (runMiddleHybrid E A lam N crs msk istar payload nonce keyLaw fuel state input) true ≤
      (runMiddleHybrid E A lam N crs msk istar payload nonce keyLaw' fuel state input) true + ε := by
  intro fuel
  induction fuel with
  | zero =>
    intro state input
    exact le_self_add
  | succ fuel ih =>
    intro state input
    unfold runMiddleHybrid
    rw [ppsRunAbortQuery,ppsRunAbortQuery]
    apply bind_true_le_add_uniform
    intro reply
    cases decPMove reply.2 with
    | guess guess =>
      exact le_self_add
    | query i mu =>
      by_cases hQuery : i ∈ Finset.Icc 1 N ∧ i ≠ istar ∧ mu.length = lam
      · simp only [if_pos hQuery]
        apply bind_true_le_add_uniform
        intro ct
        by_cases hit : decide (ciphertextNonce ct = nonce) = true
        · simp only [if_pos hit]
          exact le_self_add
        · simp only [if_neg hit]
          exact ih reply.1 ct
      · simp only [if_neg hQuery]
        exact ih reply.1 []
    | setS S =>
      by_cases valid :
          S ⊆ Finset.Icc 1 N ∧ ((payload = true ∧ istar ∉ S) ∨ (payload = false ∧ istar ∈ S))
      · simp only [if_pos valid]
        exact hLaw S valid.1 valid.2 _
      · simp only [if_neg valid]
        exact le_self_add

/-- A statistical estimate for the raw simulated output survives the actual
garbling and equivocation calls, key formatting, and adversary's last activation. -/
theorem middleKeyLaw_raw_gap (G : Garb) (F : SEPRF) (equivKey gk maskedChallenge : Str)
    (input garbInput : Finset ℕ → Str) (rawLaw rawLaw' : Finset ℕ → PMF Str)
    (S : Finset ℕ) (ε : ℝ≥0∞)
    (hRaw : ∀ (test : Str → PMF Bool),
      ((rawLaw S).bind test) true ≤ ((rawLaw' S).bind test) true + ε)
    (test : Str → PMF Bool) :
    ((middleKeyLaw G F equivKey gk maskedChallenge input garbInput rawLaw S).bind test) true ≤
    ((middleKeyLaw G F equivKey gk maskedChallenge input garbInput rawLaw' S).bind test) true + ε := by
  unfold middleKeyLaw
  rw [PMF.bind_bind, PMF.bind_bind]
  exact hRaw _

theorem real_abs_le_of_probability_bounds (p q : PMF Bool) {ε : ℝ} (hε : 0 ≤ ε)
    (h₁ : p true ≤ q true + ENNReal.ofReal ε)
    (h₂ : q true ≤ p true + ENNReal.ofReal ε) :
    |(p true).toReal - (q true).toReal| ≤ ε := by
  have hp := p.apply_ne_top true
  have hq := q.apply_ne_top true
  have h₁' := (ENNReal.toReal_le_toReal hp
    (ENNReal.add_ne_top.mpr ⟨hq, ENNReal.ofReal_ne_top⟩)).2 h₁
  have h₂' := (ENNReal.toReal_le_toReal hq
    (ENNReal.add_ne_top.mpr ⟨hp, ENNReal.ofReal_ne_top⟩)).2 h₂
  rw [ENNReal.toReal_add hq ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hε] at h₁'
  rw [ENNReal.toReal_add hp ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hε] at h₂'
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem polynomial_eval_le_monomial (p : Polynomial ℕ) (n : ℕ) (hn : 1 ≤ n) :
    p.eval n ≤ p.eval 1 * n ^ p.natDegree := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range 1]
  simp only [one_pow, mul_one, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (by simpa [Finset.mem_range] using hi))

/-- Polynomially many trials of a probability at most `2⁻λ` incur negligible loss. -/
theorem polynomial_times_inverse_pow_two_negligible (p : Polynomial ℕ) :
    NoisyOWMPC.Negligible (fun lam => ((p.eval lam : ℕ) : ℝ) * ((2 : ℝ) ^ lam)⁻¹) := by
  refine ⟨fun _ => by positivity, ?_⟩
  intro c hc
  let d := p.natDegree
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLittle := isLittleO_rpow_exp_pos_mul_atTop ((d : ℝ) + c) hlog
  have hScaled := hLittle.const_mul_left ((p.eval 1 : ℕ) : ℝ)
  have he := hScaled.eventuallyLE.filter_mono tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := eventually_atTop.1 he
  refine ⟨max N 1, fun lam hlam => ?_⟩
  have hl1 : 1 ≤ lam := le_trans (le_max_right _ _) hlam
  have hlpos : (0 : ℝ) < lam := by exact_mod_cast (Nat.zero_lt_of_lt hl1)
  have hExp : Real.exp (Real.log 2 * (lam : ℝ)) = (2 : ℝ) ^ lam := by
    simpa only [Real.rpow_natCast] using (Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)
      (lam : ℝ)).symm
  have h := hN lam (le_trans (le_max_left _ _) hlam)
  change ‖((p.eval 1 : ℕ) : ℝ) * (lam : ℝ) ^ ((d : ℝ) + c)‖ ≤
    ‖Real.exp (Real.log 2 * (lam : ℝ))‖ at h
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    hExp, Real.rpow_add hlpos, Real.rpow_natCast, ← mul_assoc] at h
  have hPower : 0 < (lam : ℝ) ^ c := Real.rpow_pos_of_pos hlpos c
  have hTwo : 0 < (2 : ℝ) ^ lam := by positivity
  rw [Real.rpow_neg hlpos.le, ← one_div]
  apply (le_div_iff₀ hPower).mpr
  change (((p.eval lam : ℕ) : ℝ) * ((2 : ℝ)^lam)⁻¹) * (lam : ℝ)^c ≤ 1
  rw [mul_right_comm, ← div_eq_mul_inv]
  apply (div_le_iff₀ hTwo).mpr
  have hp : ((p.eval lam : ℕ) : ℝ) ≤ ((p.eval 1 : ℕ) : ℝ) * (lam : ℝ) ^ d := by
    exact_mod_cast polynomial_eval_le_monomial p lam hl1
  simpa using (mul_le_mul_of_nonneg_right hp hPower.le).trans h

theorem eventApprox_error_le {α : Type} {p q : PMF α} {ε δ : ℝ≥0∞}
    (h : EventApprox p q ε) (hLe : ε ≤ δ) : EventApprox p q δ := by
  intro S
  exact ⟨(h S).1.trans (add_le_add_right hLe _), (h S).2.trans (add_le_add_right hLe _)⟩

private theorem truncatedGaussian_power_bound (sigma lam : ℕ) (hs : 1 ≤ sigma) :
    let T := 2*sigma^2+lam
    EventApprox (dGauss sigma) (truncateGaussian sigma T)
      (ENNReal.ofReal (4 * ((2:ℝ)^lam)⁻¹)) := by
  classical
  dsimp only
  let T := 2*sigma^2+lam
  refine eventApprox_error_le (truncateGaussian_eventApprox sigma T) ?_
  have hσ : (0 : ℝ) < sigma := by exact_mod_cast hs
  have hT : 2 * (sigma : ℝ)^2 ≤ T := by
    exact_mod_cast (show 2*sigma^2 ≤ T by dsimp [T]; omega)
  have hh := PPSLattice.FiniteCoins.discrete_gaussian_discarded_mass_le (sigma : ℝ) hσ T hT
  let guard := {z : ℤ | T ≤ z.natAbs}
  have hb : ((dGauss sigma).map fun z : ℤ => decide (T ≤ z.natAbs)) true =
      (dGauss sigma).toOuterMeasure guard := by
    rw [← PMF.toOuterMeasure_apply_singleton,PMF.toOuterMeasure_map_apply]
    congr 1
    ext z
    simp [guard]
  rw [hb] at hh
  have hPow : (1/2 : ℝ)^T ≤ ((2 : ℝ)^lam)⁻¹ := by
    rw [one_div, inv_pow]
    apply inv_anti₀
    · positivity
    · exact pow_le_pow_right₀ (by norm_num) (by dsimp [T]; omega)
  have hMass : (dGauss sigma).toOuterMeasure guard ≤ ENNReal.ofReal (4 * ((2:ℝ)^lam)⁻¹) := by
    have ht : (dGauss sigma).toOuterMeasure guard ≠ ⊤ := by
      rw [← hb]
      exact PMF.apply_ne_top _ _
    apply (ENNReal.toReal_le_toReal ht ENNReal.ofReal_ne_top).1
    rw [ENNReal.toReal_ofReal (by positivity)]
    exact hh.trans (mul_le_mul_of_nonneg_left hPow (by norm_num))
  exact ((dGauss sigma).toOuterMeasure.mono (fun z hz => Nat.le_of_lt hz)).trans hMass

/-- Exact raw Hybrid 4 to Hybrid 5 loss, including both Gaussian tails and the
bounded shift, before applying any simulated garbling or final key sampling. -/
theorem pps_hybrid45_raw_stat_bound (P : Params) (c : ℕ) (hP : P.Valid c)
    (H : HomEval) (hH : H.Valid c) (payload : Bool) (lam N istar : ℕ) (crs muA : Str)
    (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 N) (hi : istar ∈ Finset.Icc 1 N)
    (hWhich : (payload = true ∧ istar ∉ S) ∨ (payload = false ∧ istar ∈ S)) :
    let q := P.q lam N
    let n := P.n lam N
    let m := P.m lam N
    let a := Nat.clog 2 N*m
    let T := 2*(P.chi lam N)^2+lam
    let HS := H.evalFX q n m (Nat.clog 2 N) (decMat q n a crs) (memCircuit N S) (encvec N istar)
    let err := ((a+lam : ℕ) : ℝ≥0∞)*ENNReal.ofReal (4*((2:ℝ)^lam)⁻¹)
    let shift := (lam : ℝ≥0∞)*ENNReal.ofReal
      (((T + a*m*T*normInf HS : ℕ) : ℝ)/(2*(⌊Real.sqrt m * P.chit lam N⌋₊ : ℕ)+1))
    EventApprox (ppsFigureHybridRaw P H payload false lam N istar crs muA S)
      (ppsFigureHybridRaw P H payload true lam N istar crs muA S) (err+shift+err) := by
  dsimp only
  have hN := (Finset.mem_Icc.mp hi).1.trans (Finset.mem_Icc.mp hi).2
  have hChi := (hP.1 lam N hN).2.2
  have hTrunc := (truncatedGaussian_power_bound (P.chi lam N) lam hChi).map
    (fun z : ℤ => (z : ZMod (P.q lam N)))
  unfold ppsFigureHybridRaw dGaussZq
  have h0 := ppsFigureHybridRawWithNoise_approx P H payload false lam N istar crs muA S _ _ _ hTrunc
  have h1 := ppsFigureRaw_clamped_comparison P c hP H hH payload lam N istar crs muA
    (2*(P.chi lam N)^2+lam) S hS hi hWhich
  have h2 := ppsFigureHybridRawWithNoise_approx P H payload true lam N istar crs muA S _ _ _ hTrunc
  exact (h0.trans h1).trans h2.symm

/-- The deterministic smudging loss divides by an arbitrarily large security
power, up to polynomially bounded dimension and Gaussian width factors. -/
theorem smudge_ratio_bound (lam m ell chi chit W D k : ℕ)
    (hl : 1 ≤ lam) (hm : 1 ≤ m) (hchi : 1 ≤ chi) (hW : 1 ≤ W) (hD : D ≤ W)
    (hLarge : (lam : ℝ)^k * chi * max 1 ell * Real.sqrt m * W ≤ chit) :
    let T := 2*chi^2+lam
    let R := ⌊Real.sqrt m * chit⌋₊
    (lam : ℝ) * (((T + (ell*m)*m*T*D : ℕ) : ℝ)/(2*R+1)) ≤
      (lam : ℝ) * (1+m*m) * (2*chi+lam) / (lam : ℝ)^k := by
  dsimp only
  let T := 2*chi^2+lam
  let ell' := max 1 ell
  let R : ℕ := ⌊Real.sqrt m * chit⌋₊
  let scale : ℝ := (chi : ℝ) * ell' * W
  have hLam : (1 : ℝ) ≤ lam := by exact_mod_cast hl
  have hMs : (1 : ℝ) ≤ Real.sqrt m := by
    have hMr : (1 : ℝ) ≤ m := by exact_mod_cast hm
    calc
      _ = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ _ := Real.sqrt_le_sqrt hMr
  have hSc : 1 ≤ scale := by
    dsimp only [scale]
    suffices 1 ≤ chi*ell'*W by exact_mod_cast this
    exact Nat.mul_pos (Nat.mul_pos (by omega) (by dsimp [ell']; omega)) (by omega)
  have hFloor : (lam : ℝ)^k * scale ≤ 2*(R : ℝ)+1 := by
    let magnitude := Real.sqrt m * chit
    have hA : (lam : ℝ)^k * scale ≤ chit := by
      calc
        _ ≤ (lam : ℝ)^k * scale * Real.sqrt m := le_mul_of_one_le_right (by positivity) hMs
        _ = (lam : ℝ)^k * chi * max 1 ell * Real.sqrt m * W := by dsimp [scale,ell']; ring
        _ ≤ _ := hLarge
    have hB : (chit : ℝ) ≤ magnitude := by
      dsimp [magnitude]
      exact le_mul_of_one_le_left (by positivity) hMs
    have hX : 1 ≤ magnitude := by
      exact (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hLam) hSc).trans (hA.trans hB)
    have hR : 1 ≤ R := (Nat.one_le_floor_iff magnitude).mpr hX
    have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
    have hFloor := Nat.lt_floor_add_one magnitude
    exact (hA.trans hB).trans (by change magnitude < (R:ℝ)+1 at hFloor; linarith)
  have hT : T ≤ chi*(2*chi+lam) := by
    have hh : lam ≤ chi*lam := by simpa using Nat.mul_le_mul_right lam hchi
    dsimp only [T]
    calc
      _ ≤ 2*chi^2+chi*lam := Nat.add_le_add_left hh _
      _ = _ := by ring
  have hNum : T + (ell*m)*m*T*D ≤ ((1+m*m)*(2*chi+lam)) * (chi*ell'*W) := by
    have hBase : 1 ≤ ell' * W := Nat.mul_pos (by dsimp [ell']; omega) (by omega)
    have hEll : ell ≤ ell' := le_max_right _ _
    calc
      _ ≤ T + (ell'*m)*m*T*W :=
        Nat.add_le_add_left (Nat.mul_le_mul (Nat.mul_le_mul_right T
          (Nat.mul_le_mul_right m (Nat.mul_le_mul_right m hEll))) hD) _
      _ ≤ T*(ell'*W) + (ell'*m)*m*T*W :=
        Nat.add_le_add_right (by simpa using Nat.mul_le_mul_left T hBase) _
      _ = (1+m*m)*T*(ell'*W) := by ring
      _ ≤ (1+m*m)*(chi*(2*chi+lam))*(ell'*W) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hT)
      _ = _ := by ring
  have hNumR : ((T + (ell*m)*m*T*D : ℕ) : ℝ) ≤ ((1+m*m)*(2*chi+lam))*scale := by
    dsimp only [scale]
    exact_mod_cast hNum
  have hScale : 0 < scale := by linarith
  change (lam : ℝ) * (((T + (ell*m)*m*T*D : ℕ) : ℝ)/(2*(R : ℝ)+1)) ≤ _
  calc
    _ ≤ (lam : ℝ) * ((((1 : ℝ)+m*m)*(2*chi+lam))*scale / ((lam : ℝ)^k * scale)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (div_le_div_of_nonneg_right hNumR (by positivity)).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hFloor)
    _ = _ := by
      rw [mul_div_mul_right _ _ hScale.ne',mul_div_assoc]
      ring

private theorem bind_true_le_add_on_support {α : Type} (p : PMF α) (f g : α → PMF Bool)
    (error : ℝ≥0∞) (h : ∀ a ∈ p.support, f a true ≤ g a true + error) :
    (p.bind f) true ≤ (p.bind g) true + error := by
  rw [PMF.bind_apply,PMF.bind_apply,← show (∑' x, p x * error) = error by
    rw [ENNReal.tsum_mul_right,p.tsum_coe,one_mul],← ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum
  intro a
  rw [← mul_add]
  by_cases ha : a ∈ p.support
  · gcongr
    exact h a ha
  · simp [(PMF.apply_eq_zero_iff _ _).2 ha]

/-- Lift a raw comparison required only for publicly chosen inputs in the
support of the first adversarial activation. -/
theorem ppsMiddleHybrid_raw_gap_on_support (P : Params) (K : Str → RestrictedDec.Circuit)
    (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (H : HomEval) (F : SEPRF) (G : Garb)
    (payload : Bool) (A : RestrictedDec.Adversary) (lam : ℕ) (error : ℝ≥0∞)
    (left right : ℕ → ℕ → Str → Str → Finset ℕ → PMF Str)
    (h : ∀ r ∈ (A.activate lam [] (BeyondDS.tup [])).support,
      let N := decBin ((BeyondDS.untup r.2).getD 0 [])
      ∀ istar, istar ∈ Finset.Icc 1 N → ∀ crs muA S, S ⊆ Finset.Icc 1 N →
      ((payload = true ∧ istar ∉ S) ∨ (payload = false ∧ istar ∈ S)) →
      ∀ (test : Str → PMF Bool),
      ((left N istar crs muA S).bind test) true ≤ ((right N istar crs muA S).bind test) true + error) :
    (ppsMiddleHybrid P K sC H F G payload A lam left) true ≤
      (ppsMiddleHybrid P K sC H F G payload A lam right) true + error := by
  unfold ppsMiddleHybrid
  apply bind_true_le_add_on_support
  intro r hr
  dsimp only
  by_cases hInit : decBin ((BeyondDS.untup r.2).getD 1 []) ∈
      Finset.Icc 1 (decBin ((BeyondDS.untup r.2).getD 0 [])) ∧
      (payload = true → ((BeyondDS.untup r.2).getD 2 []).length = lam)
  · simp only [if_pos hInit]
    apply bind_true_le_add_uniform
    intro nonce
    apply bind_true_le_add_uniform
    intro crs
    apply bind_true_le_add_uniform
    intro gk
    apply bind_true_le_add_uniform
    intro eqKey
    apply bind_true_le_add_uniform
    intro mask
    apply runMiddleHybrid_key_gap
    intro S hS hs test
    apply middleKeyLaw_raw_gap
    exact h r hr _ hInit.1 crs _ S hS hs
  · simp only [if_neg hInit]
    exact le_self_add

private theorem pps_hybrid45_norm_bound (P : Params) (c : ℕ) (hP : P.Valid c)
    (H : HomEval) (hH : H.Valid c) (lam N istar : ℕ) (crs : Str) (S : Finset ℕ)
    (hS : S ⊆ Finset.Icc 1 N) (hi : istar ∈ Finset.Icc 1 N) :
    let n := P.n lam N
    let q := P.q lam N
    let m := P.m lam N
    let ell := Nat.clog 2 N
    1 ≤ m ∧ normInf (H.evalFX q n m ell (decMat q n (ell*m) crs)
        (memCircuit N S) (encvec N istar)) ≤ m^(c*(dmax N+1)) := by
  dsimp only
  have hN := (Finset.mem_Icc.mp hi).1.trans (Finset.mem_Icc.mp hi).2
  have ⟨hq,hn,_⟩ := hP.1 lam N hN
  have hclog := Nat.clog_pos (by decide : 1 < 2) hq.one_lt
  have hm : 1 ≤ P.m lam N := Nat.mul_pos (by omega) hclog
  refine ⟨hm,?_⟩
  have hOut : (memCircuit N S).outs.length = 1 := by
    have h := congrArg List.length (memCircuit_eval_encvec N S hS istar hi)
    simpa only [RestrictedDec.Circuit.eval,List.length_map,List.length_cons,List.length_nil] using h
  have hx : (encvec N istar).length = Nat.clog 2 N := by simp [encvec,AvoidPlast.fixedBits]
  have hDepth : circDepth (Nat.clog 2 N) (memCircuit N S) ≤ dmax N := by
    unfold dmax
    exact Finset.le_sup (f := fun S => circDepth (Nat.clog 2 N) (memCircuit N S))
      (Finset.mem_powerset.mpr hS)
  exact (hH _ _ _ _ hq le_rfl _ _ _ hOut hx).2.trans
    (Nat.pow_le_pow_right hm (Nat.mul_le_mul_left _ (Nat.add_le_add_right hDepth _)))

private theorem polynomial_inverse_power_bound (p : Polynomial ℕ) (lam : ℕ) (exponent : ℝ)
    (hl : max 1 (p.eval 1) ≤ lam) :
    ((p.eval lam : ℕ) : ℝ) / (lam : ℝ)^(p.natDegree+1+⌈exponent⌉₊) ≤
      (lam : ℝ)^(-exponent) := by
  have hl1 : 1 ≤ lam := (le_max_left _ _).trans hl
  have hlR : (1 : ℝ) ≤ lam := by exact_mod_cast hl1
  have hlPos : (0 : ℝ) < lam := by linarith
  have hEval : ((p.eval lam : ℕ) : ℝ) ≤ ((p.eval 1 : ℕ) : ℝ) * (lam : ℝ)^p.natDegree := by
    exact_mod_cast polynomial_eval_le_monomial p lam hl1
  have hEval1 : ((p.eval 1 : ℕ) : ℝ) ≤ lam := by exact_mod_cast (le_max_right 1 (p.eval 1)).trans hl
  have hNum : ((p.eval lam : ℕ) : ℝ) ≤ (lam : ℝ)^(p.natDegree+1) := by
    rw [pow_succ,mul_comm]
    exact hEval.trans (mul_le_mul_of_nonneg_right hEval1 (by positivity))
  have hExp : (lam : ℝ)^exponent ≤ (lam : ℝ)^⌈exponent⌉₊ := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hlR (Nat.le_ceil _)
  rw [Real.rpow_neg hlPos.le,← one_div]
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hlPos _)).mpr
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (pow_pos hlPos _)).mpr
  rw [one_mul,pow_add]
  exact mul_le_mul hNum hExp (by positivity) (by positivity)

private theorem pps_hybrid45_raw_rate (P : Params) (c : ℕ) (hP : P.Valid c)
    (hStrong : ∀ k : ℕ, ∃ start : ℕ, ∀ lam ≥ start, ∀ N ≥ 1,
      (lam : ℝ)^k * P.chi lam N * max 1 (Nat.clog 2 N) * Real.sqrt (P.m lam N) *
        (P.m lam N : ℝ)^(c*(dmax N+1)) ≤ P.chit lam N) (H : HomEval) (hH : H.Valid c)
    (payload : Bool) (A : RestrictedDec.Adversary) (exponent : ℝ) (hExp : 0 < exponent) :
    ∃ start : ℕ, ∀ lam ≥ start, ∀ r ∈ (A.activate lam [] (BeyondDS.tup [])).support,
      let N := decBin ((BeyondDS.untup r.2).getD 0 [])
      ∀ istar, istar ∈ Finset.Icc 1 N → ∀ crs muA S, S ⊆ Finset.Icc 1 N →
      ((payload = true ∧ istar ∉ S) ∨ (payload = false ∧ istar ∈ S)) →
      EventApprox (ppsFigureHybridRaw P H payload false lam N istar crs muA S)
        (ppsFigureHybridRaw P H payload true lam N istar crs muA S)
        (ENNReal.ofReal ((lam : ℝ)^(-exponent))) := by
  obtain ⟨dim,hDim⟩ := pps_field_and_dimension_polynomial P c hP A
  obtain ⟨expN,hNum⟩ := hP.2.1
  let numerator : Polynomial ℕ := X * (1+dim*dim) * (C 2*(dim+C 2)^expN + X)
  let tail : Polynomial ℕ := C 8 * dim
  let k := numerator.natDegree+1+⌈exponent+1⌉₊
  obtain ⟨large,hLarge⟩ := hStrong k
  obtain ⟨expStart,hExpStart⟩ := (polynomial_times_inverse_pow_two_negligible tail).2
    (exponent+1) (by linarith)
  refine ⟨max 2 (max (max 1 (numerator.eval 1)) (max large expStart)),?_⟩
  intro lam hlam r hr
  dsimp only
  let N := decBin ((BeyondDS.untup r.2).getD 0 [])
  intro istar hi crs muA S hS hWhich
  have hN := (Finset.mem_Icc.mp hi).1.trans (Finset.mem_Icc.mp hi).2
  let n := P.n lam N
  let m := P.m lam N
  let chi := P.chi lam N
  let ell := Nat.clog 2 N
  let T := 2*chi^2+lam
  let radius := ⌊Real.sqrt m * P.chit lam N⌋₊
  let HS := H.evalFX (P.q lam N) n m ell (decMat (P.q lam N) n (ell*m) crs)
    (memCircuit N S) (encvec N istar)
  let W := m^(c*(dmax N+1))
  have h2 : 2 ≤ lam := (le_max_left _ _).trans hlam
  have hl : (0 : ℝ) < lam := by exact_mod_cast (show 0 < lam by omega)
  have hInner := (le_max_right 2 _).trans hlam
  have hC := (le_max_right (max 1 (numerator.eval 1)) _).trans hInner
  have hLarge' := hLarge lam ((le_max_left large expStart).trans hC) N hN
  have hTail := hExpStart lam ((le_max_right large expStart).trans hC)
  obtain ⟨hm,hD⟩ := pps_hybrid45_norm_bound P c hP H hH lam N istar crs S hS hi
  have hW : 1 ≤ W := Nat.pow_pos (by omega)
  have hDim' := hDim lam r hr hN
  obtain ⟨hFields,hn,hm'⟩ := hDim'
  have hChi : chi ≤ (dim.eval lam+2)^expN :=
    (hNum lam N hN).2.trans (Nat.pow_le_pow_left (Nat.add_le_add_right hn 2) _)
  have hNumerator : (lam : ℝ) * (1+(m:ℝ)*m) * (2*chi+lam) ≤ numerator.eval lam := by
    have hn' : lam * (1+m*m) * (2*chi+lam) ≤ numerator.eval lam := by
      simp only [numerator,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_one,
        Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul hm' hm') 1))
        (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hChi) lam)
    exact_mod_cast hn'
  have hRatio := smudge_ratio_bound lam m ell chi (P.chit lam N) W (normInf HS) k
    (by omega) hm (hP.1 lam N hN).2.2 hW hD (by exact_mod_cast hLarge')
  have hShift : (lam : ℝ) * (((T + (ell*m)*m*T*normInf HS : ℕ) : ℝ)/(2*radius+1)) ≤
      (lam : ℝ)^(-(exponent+1)) := by
    exact hRatio.trans ((div_le_div_of_nonneg_right hNumerator (by positivity)).trans
      (polynomial_inverse_power_bound numerator lam (exponent+1) ((le_max_left _ _).trans hInner)))
  have hTail' : (ell*m+lam : ℕ) * (8:ℝ) * ((2:ℝ)^lam)⁻¹ ≤ (lam : ℝ)^(-(exponent+1)) := by
    apply le_trans _ hTail
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have hb : 8*(ell*m+lam) ≤ tail.eval lam := by
      simp only [tail,Polynomial.eval_mul,Polynomial.eval_C]
      change ell*m + n*lam + lam ≤ dim.eval lam at hFields
      exact Nat.mul_le_mul_left _ (by omega)
    rw [mul_comm]
    exact_mod_cast hb
  have hDouble : 2 * (lam : ℝ)^(-(exponent+1)) ≤ (lam : ℝ)^(-exponent) := by
    have hLam : (2 : ℝ) ≤ lam := by exact_mod_cast h2
    calc
      _ ≤ (lam : ℝ) * (lam : ℝ)^(-(exponent+1)) := mul_le_mul_of_nonneg_right hLam (by positivity)
      _ = _ := by
        conv_lhs => lhs; rw [← Real.rpow_one (lam : ℝ)]
        rw [← Real.rpow_add hl]
        congr 1
        ring
  have hGap := pps_hybrid45_raw_stat_bound P c hP H hH payload lam N istar crs muA S hS hi hWhich
  change EventApprox _ _ (((ell*m+lam : ℕ) : ℝ≥0∞) * ENNReal.ofReal (4*((2:ℝ)^lam)⁻¹) +
    (lam : ℝ≥0∞) * ENNReal.ofReal (((T+(ell*m)*m*T*normInf HS : ℕ) : ℝ)/(2*radius+1)) +
    ((ell*m+lam : ℕ) : ℝ≥0∞) * ENNReal.ofReal (4*((2:ℝ)^lam)⁻¹)) at hGap
  refine eventApprox_error_le hGap ?_
  rw [← ENNReal.ofReal_natCast (ell*m+lam), ← ENNReal.ofReal_natCast lam]
  simp only [← ENNReal.ofReal_mul (by positivity : 0 ≤ ((ell*m+lam : ℕ) : ℝ)),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ (lam : ℝ))]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  linarith [hTail',hShift,hDouble]

/-- In both full adaptive security games, Hybrids 4 and 5 have negligible
probability gap for the positive-smudging parameter family. -/
theorem _root_.solution (P : Params) (c : ℕ) (hP : P.Valid c)
    (hStrong : ∀ k : ℕ, ∃ start : ℕ, ∀ lam ≥ start, ∀ N ≥ 1,
      (lam : ℝ)^k * P.chi lam N * max 1 (Nat.clog 2 N) * Real.sqrt (P.m lam N) *
        (P.m lam N : ℝ)^(c*(dmax N+1)) ≤ P.chit lam N) (K : Str → RestrictedDec.Circuit)
    (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (H : HomEval) (hH : H.Valid c)
    (F : SEPRF) (G : Garb) (payload : Bool) (A : RestrictedDec.Adversary) :
    NoisyOWMPC.Negligible fun lam =>
      |((ppsHybrid45 P K sC H F G payload false A lam) true).toReal -
        ((ppsHybrid45 P K sC H F G payload true A lam) true).toReal| := by
  refine ⟨fun _ => abs_nonneg _,?_⟩
  intro exponent hExp
  obtain ⟨start,hRate⟩ := pps_hybrid45_raw_rate P c hP hStrong H hH payload A exponent hExp
  refine ⟨start,?_⟩
  intro lam hlam
  unfold ppsHybrid45
  apply real_abs_le_of_probability_bounds _ _ (by positivity)
  · apply ppsMiddleHybrid_raw_gap_on_support
    intro r hr
    dsimp only
    intro istar hi crs muA S hS hWhich test
    exact (hRate lam hlam r hr istar hi crs muA S hS hWhich).bind_point test true
  · apply ppsMiddleHybrid_raw_gap_on_support
    intro r hr
    dsimp only
    intro istar hi crs muA S hS hWhich test
    exact (hRate lam hlam r hr istar hi crs muA S hS hWhich).symm.bind_point test true

end PPSLattice

#print axioms solution
