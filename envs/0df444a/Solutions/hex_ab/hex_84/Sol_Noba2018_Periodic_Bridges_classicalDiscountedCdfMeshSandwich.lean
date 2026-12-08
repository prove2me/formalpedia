-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.classicalDiscountedCdfMeshSandwich
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:16:06.026866+00:00
-- url     : https://prove2.me/submissions/68815017-9446-4cd3-8295-f98a48756f42

import Theorems.hex_e6.hex_db.Thm_LoeffenRenaud2010_Bridges_endpoint_discount_partition_total
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith

open MeasureTheory Set
open scoped ENNReal BigOperators
set_option autoImplicit false


private theorem discountedCellSandwich (μ : Measure ℝ) (q a b h : ℝ)
    (hq : 0 ≤ q) (hb : b-a ≤ h) :
    let V := ∫⁻ t in Ioc a b, ENNReal.ofReal (Real.exp (-q*t)) ∂μ
    let C := ENNReal.ofReal (Real.exp (-q*b)) * μ (Ioc a b)
    ENNReal.ofReal (Real.exp (-q*h))*V ≤ C ∧ C ≤ V := by
  let f := fun t => ENNReal.ofReal (Real.exp (-q*t))
  let r := ENNReal.ofReal (Real.exp (-q*h))
  change r * (∫⁻ t in Ioc a b, f t ∂μ) ≤ f b * μ (Ioc a b) ∧
    f b * μ (Ioc a b) ≤ ∫⁻ t in Ioc a b, f t ∂μ
  have hf : Measurable f := ENNReal.measurable_ofReal.comp
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable
  constructor
  · rw [← lintegral_const_mul _ hf, ← Measure.restrict_apply_univ, ← lintegral_const]
    apply setLIntegral_mono' measurableSet_Ioc
    intro t ht
    dsimp [r,f]
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have ht' : b ≤ h+t := by linarith [ht.1]
    nlinarith [mul_le_mul_of_nonneg_left ht' hq]
  · rw [← Measure.restrict_apply_univ, ← lintegral_const]
    apply setLIntegral_mono' measurableSet_Ioc
    intro t ht
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left ht.2 (neg_nonpos.mpr hq)))

private theorem cdfCellMass (μ : Measure ℝ) (A : ℝ → ℝ)
    (hA : ∀ t ≥ 0, 0 ≤ A t)
    (hMass : ∀ t ≥ (0 : ℝ), μ (Icc 0 t) = ENNReal.ofReal (A t))
    (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
    μ (Ioc a b) = ENNReal.ofReal (A b - A a) := by
  have hb : 0 ≤ b := ha.trans hab
  have hUn : Icc (0 : ℝ) a ∪ Ioc a b = Icc 0 b := by
    ext x
    simp only [mem_union,mem_Icc,mem_Ioc]
    constructor
    · rintro (hx|hx)
      · exact ⟨hx.1,hx.2.trans hab⟩
      · exact ⟨ha.trans hx.1.le,hx.2⟩
    · intro hx
      rcases le_or_gt x a with h|h
      · exact Or.inl ⟨hx.1,h⟩
      · exact Or.inr ⟨h,hx.2⟩
  have hd : Disjoint (Icc 0 a) (Ioc a b) :=
    Set.disjoint_left.mpr (fun _ hx hy => (not_lt_of_ge hx.2) hy.1)
  have he := measure_union (μ := μ) hd measurableSet_Ioc
  rw [hUn,hMass b hb,hMass a ha] at he
  have hFin : μ (Ioc a b) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := A b)) ?_
    rw [← hMass b hb]
    exact measure_mono (fun _ hz => ⟨ha.trans hz.1.le,hz.2⟩)
  have h' := congrArg ENNReal.toReal he
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hFin,
    ENNReal.toReal_ofReal (hA _ hb), ENNReal.toReal_ofReal (hA _ ha)] at h'
  rw [← ENNReal.ofReal_toReal hFin, show (μ (Ioc a b)).toReal = A b - A a by linarith]

/-- For any nonnegative cumulative distribution on the positive time axis,
right-endpoint discounted payment sums converge to the exact Stieltjes cash.
This two-sided quantitative estimate also retains the mass at zero. -/
theorem solution (μ : Measure ℝ) (A : ℝ → ℝ)
    (hA : ∀ t ≥ 0, 0 ≤ A t) (hMono : Monotone A)
    (hMass : ∀ t ≥ (0 : ℝ), μ (Icc 0 t) = ENNReal.ofReal (A t))
    (q h : ℝ) (hq : 0 ≤ q) (hh : 0 ≤ h)
    (u : ℕ → ℝ) (hu : Monotone u) (hu0 : u 0 = 0)
    (k : ℕ) (hstep : ∀ i < k, u (i+1)-u i ≤ h) :
    let V := ∫⁻ t in Icc (0 : ℝ) (u k), ENNReal.ofReal (Real.exp (-q*t)) ∂μ
    let C := A 0 + ∑ i ∈ Finset.range k, Real.exp (-q*(u (i+1))) * (A (u (i+1))-A (u i))
    Real.exp (-q*h)*V.toReal ≤ C ∧ C ≤ V.toReal := by
  let f := fun t => ENNReal.ofReal (Real.exp (-q*t))
  let Z := Icc (0:ℝ) (0:ℝ)
  let J := Ioc (0:ℝ) (u k)
  let V := ∫⁻ t in Icc (0:ℝ) (u k), f t ∂μ
  let I := fun i => Ioc (u i) (u (i+1))
  let C := fun i => f (u (i+1)) * μ (I i)
  let r := ENNReal.ofReal (Real.exp (-q*h))
  have huN (i : ℕ) : 0 ≤ u i := by rw [← hu0]; exact hu (Nat.zero_le _)
  have hM : μ (Icc (0:ℝ) (u k)) < ⊤ := by
    rw [hMass _ (huN _)]; exact ENNReal.ofReal_lt_top
  have hV : V < ⊤ := by
    refine lt_of_le_of_lt ?_ hM
    rw [← mul_one (μ _),mul_comm,← Measure.restrict_apply_univ,← lintegral_const]
    apply setLIntegral_mono' measurableSet_Icc
    intro t ht
    simpa [f] using (ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq) ht.1)))
  have hZ : (∫⁻ t in Z, f t ∂μ) = ENNReal.ofReal (A 0) := by
    have H : ∀ t ∈ Z, f t = 1 := fun t ht => by
      have h0 : t = 0 := le_antisymm ht.2 ht.1
      simp [f,h0]
    rw [setLIntegral_congr_fun measurableSet_Icc H,lintegral_const,one_mul,
      Measure.restrict_apply_univ]
    exact hMass 0 le_rfl
  have hPart : (∫⁻ t in J, f t ∂μ) = ∑ i ∈ Finset.range k, ∫⁻ t in I i, f t ∂μ := by
    have H := LoeffenRenaud2010.Bridges.endpoint_discount_partition_total μ f u hu k
    simpa only [hu0,I,J] using H
  have hZA : Z ∪ J = Icc (0 : ℝ) (u k) := by
    ext t
    change t ∈ Icc (0 : ℝ) (0 : ℝ) ∪ Ioc 0 (u k) ↔ _
    simp only [mem_union,mem_Icc,mem_Ioc]
    constructor
    · rintro (ht|ht)
      · exact ⟨ht.1,ht.2.trans (huN _)⟩
      · exact ⟨ht.1.le,ht.2⟩
    · intro ht
      by_cases hp : 0 < t
      · exact Or.inr ⟨hp,ht.2⟩
      · exact Or.inl ⟨ht.1,not_lt.mp hp⟩
  have hd : Disjoint Z J := Set.disjoint_left.mpr (fun _ hz hj => hj.1.not_ge hz.2)
  have he : V = ENNReal.ofReal (A 0) +
      ∑ i ∈ Finset.range k, ∫⁻ t in I i, f t ∂μ := by
    dsimp only [V]
    rw [← hZA,lintegral_union measurableSet_Ioc hd,hZ,hPart]
  let E := ENNReal.ofReal (A 0) + ∑ i ∈ Finset.range k, C i
  have hUpper : E ≤ V := by
    dsimp only [E]
    rw [he]
    gcongr with i hi
    exact (discountedCellSandwich μ q (u i) (u (i+1)) h hq
      (hstep i (Finset.mem_range.mp hi))).2
  have hLower : r * V ≤ E := by
    dsimp only [E]
    rw [he,mul_add,Finset.mul_sum]
    have hr : r ≤ 1 := by
      simpa [r] using ENNReal.ofReal_le_ofReal
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq) hh))
    gcongr with i hi
    · exact mul_le_of_le_one_left (by positivity) hr
    · exact (discountedCellSandwich μ q (u i) (u (i+1)) h hq
        (hstep i (Finset.mem_range.mp hi))).1
  have hC (i : ℕ) : C i = ENNReal.ofReal
      (Real.exp (-q*(u (i+1)))*(A (u (i+1))-A (u i))) := by
    dsimp [C,f,I]
    rw [cdfCellMass μ A hA hMass _ _ (huN _) (hu (Nat.le_succ i)),
      ENNReal.ofReal_mul (Real.exp_nonneg _)]
  have hER : E.toReal = A 0 + ∑ i ∈ Finset.range k,
      Real.exp (-q*(u (i+1))) * (A (u (i+1))-A (u i)) := by
    dsimp only [E]
    rw [ENNReal.toReal_add ENNReal.ofReal_ne_top
      (ne_top_of_le_ne_top hV.ne ((le_add_of_nonneg_left bot_le).trans hUpper)),
      ENNReal.toReal_ofReal (hA _ le_rfl),ENNReal.toReal_sum]
    · apply congrArg (fun y : ℝ => A 0 + y)
      apply Finset.sum_congr rfl
      intro i hi
      rw [hC,ENNReal.toReal_ofReal (mul_nonneg (Real.exp_nonneg _)
        (sub_nonneg.mpr (hMono (hu (Nat.le_succ i)))))]
    · intro i hi
      rw [hC]
      exact ENNReal.ofReal_ne_top
  constructor
  · have h' := ENNReal.toReal_mono (ne_top_of_le_ne_top hV.ne hUpper) hLower
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.exp_nonneg _),hER] at h'
    exact h'
  · have h' := ENNReal.toReal_mono hV.ne hUpper
    rw [hER] at h'
    exact h'


