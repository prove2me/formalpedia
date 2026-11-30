-- Prove2me | solution 1 for Kyprianou.Ch06.firstStrictLadderTransformSeries
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T13:03:10.584201+00:00
-- url     : https://prove2.me/submissions/8c04900f-4eef-489a-b57b-97024ff82e5b

import Theorems.hex_bf.hex_09.Thm_Kyprianou_Ch06_firstStrictLadderEpochCriterion
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Analysis.Complex.Exponential
open MeasureTheory Set Filter Function Classical
open scoped ENNReal BigOperators
set_option autoImplicit false

/-- Expand the defective first-ladder transform over the finite positive epochs. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (S : Nat → Omega → Real) (hS : ∀ n, Measurable (S n))
    (N : Omega → WithTop Nat) (hN : Measurable N)
    (hdef : ∀ w, N w = sInf ((fun n : Nat => (n : WithTop Nat)) ''
      {n : Nat | 0 < n ∧ 0 < S n w}))
    (r theta : Real) (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    (∫ w, if N w = ⊤ then (0:Complex) else
      (↑(r^(N w).untopD 0) : Complex) *
        Complex.exp (Complex.I * (↑(theta*S ((N w).untopD 0) w) : Complex)) ∂P) =
    ∑' j : Nat, (↑(r^(j+1)) : Complex) *
      (∫ w, if 0 < S (j+1) w ∧ (∀ i : Nat, 0 < i → i < j+1 → S i w ≤ 0)
        then Complex.exp (Complex.I * (↑(theta*S (j+1) w) : Complex)) else 0 ∂P) := by
  classical
  let A (j : Nat) : Set Omega := {w | N w = ((j+1 : Nat) : WithTop Nat)}
  have hA (j : Nat) : MeasurableSet (A j) := hN (measurableSet_singleton _)
  have hcrit (w : Omega) (k : Nat) : N w = (k : WithTop Nat) ↔
      0 < k ∧ 0 < S k w ∧ ∀ i : Nat, 0 < i → i < k → S i w ≤ 0 := by
    rw [hdef w]
    exact (Kyprianou.Ch06.firstStrictLadderEpochCriterion (fun n => S n w)).1 k
  have hd : Pairwise (Disjoint on A) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro w hi hj
    have he : ((i+1 : Nat) : WithTop Nat) = ((j+1 : Nat) : WithTop Nat) :=
      hi.symm.trans hj
    have h : i+1=j+1 := WithTop.coe_inj.mp he
    exact hij (Nat.succ.inj h)
  let B : Set Omega := {w | N w ≠ ⊤}
  have hB : MeasurableSet B := (hN (measurableSet_singleton ⊤)).compl
  have hcover : (⋃ j, A j) = B := by
    ext w
    constructor
    · intro hw
      obtain ⟨j,hj⟩ := mem_iUnion.mp hw
      change N w ≠ ⊤
      exact hj.trans_ne WithTop.coe_ne_top
    · intro hw
      have hw' : N w ≠ ⊤ := hw
      have he : (((N w).untopD 0 : Nat) : WithTop Nat) = N w := by
        cases h : N w with
        | top => exact (hw' h).elim
        | coe n => rfl
      have hp := ((hcrit w _).mp he.symm).1
      exact mem_iUnion.mpr ⟨(N w).untopD 0-1,by
        change N w = (((N w).untopD 0-1+1 : Nat) : WithTop Nat)
        rw [Nat.sub_add_cancel (by omega),he]⟩
  let T (w : Omega) := (N w).untopD 0
  have hT : Measurable T := (measurable_of_countable _).comp hN
  have hEval : Measurable (fun w => S (T w) w) :=
    (measurable_from_prod_countable_right (f := fun z : Nat × Omega => S z.1 z.2) hS).comp
      (hT.prodMk measurable_id)
  let f (w : Omega) : Complex := (↑(r^T w) : Complex) *
    Complex.exp (Complex.I * (↑(theta*S (T w) w) : Complex))
  have hchar : Measurable (fun w => Complex.exp (Complex.I * (↑(theta*S (T w) w) : Complex))) :=
    Complex.continuous_exp.measurable.comp (measurable_const.mul (Complex.continuous_ofReal.measurable.comp (measurable_const.mul hEval)))
  have hf : Measurable f :=
    ((measurable_of_countable (fun n : Nat => (↑(r^n) : Complex))).comp hT).mul hchar
  have hi : Integrable f P := (integrable_const (1:Real)).mono'
    hf.aestronglyMeasurable (Eventually.of_forall fun w => by
      dsimp [f]
      rw [norm_mul,Complex.norm_exp]
      simp only [Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,
        zero_mul,mul_zero,sub_self,Real.exp_zero,mul_one,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (pow_nonneg hr _)]
      exact pow_le_one₀ hr hr1)
  change (∫ w, if N w=⊤ then 0 else f w ∂P) = _
  have he : (fun w => if N w=⊤ then 0 else f w) = B.indicator f := by
    funext w
    by_cases h : N w=⊤ <;> simp [B,h]
  rw [he,integral_indicator hB,← hcover,integral_iUnion hA hd hi.integrableOn]
  apply tsum_congr
  intro j
  have hEq : (∫ w in A j, f w ∂P) =
      ∫ w in A j, (↑(r^(j+1)) : Complex) *
        Complex.exp (Complex.I * (↑(theta*S (j+1) w) : Complex)) ∂P := by
    apply setIntegral_congr_fun (hA j)
    intro w hw
    have hn : N w = ((j+1 : Nat) : WithTop Nat) := hw
    have ht : T w = j+1 := by dsimp [T]; rw [hn]; rfl
    simp only [f,ht]
  rw [hEq,integral_const_mul,← integral_indicator (hA j)]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with w
  have he' : w∈A j ↔ 0 < S (j+1) w ∧ ∀ i : Nat, 0 < i → i < j+1 → S i w ≤ 0 := by
    change N w = ((j+1 : Nat) : WithTop Nat) ↔ _
    rw [hcrit]
    simp
  by_cases hw : w ∈ A j
  · rw [Set.indicator_of_mem hw,if_pos (he'.mp hw)]
  · rw [Set.indicator_of_notMem hw,if_neg (fun h => hw (he'.mpr h))]
