-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.scalarSubordinatorLaplaceExponent
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T11:54:00.048935+00:00
-- url     : https://prove2.me/submissions/194d392c-67e2-4c5b-b321-177b632d359c

import Theorems.hex_04.hex_47.Thm_Kyprianou_Ch06_WorkerA_realLevyTripletExists
import Theorems.hex_56.hex_c9.Thm_Kyprianou_Ch06_Bridges_tripletToPublished
import Theorems.hex_5c.hex_7c.Thm_Kyprianou_Ch06_Bridges_realLevySourceToPublished
import Theorems.hex_34.hex_ce.Thm_Kyprianou_Ch02_subordinatorMarginalNecessityV1
import Theorems.hex_6a.hex_5e.Thm_Kyprianou_Ch02_subordinatorComplexLaplaceFromTripletV1
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
open MeasureTheory Filter Set ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (S : NNReal → Omega → NNReal)
    (hS : Kyprianou.Ch06.IsSubordinatorProcess P (fun t w => (S t w : Real))) :
    ∃ (d : NNReal) (nu : Measure NNReal),
      nu {0} = 0 ∧
      (∫⁻ y : NNReal, ENNReal.ofReal (min 1 (y : Real)) ∂nu) < ⊤ ∧
      ∀ s q : NNReal,
        (∫ w, Real.exp (-(q : Real) * (S s w : Real)) ∂P) =
          Real.exp (-(s : Real) * ((d : Real) * (q : Real) +
            (∫⁻ y : NNReal, ENNReal.ofReal
              (1 - Real.exp (-(q : Real) * (y : Real))) ∂nu).toReal)) := by
  let X : NNReal → Omega → Real := fun t w => (S t w : Real)
  let Y : NNReal → Omega → NNReal := fun t w => if t = 0 then 0 else S t w
  obtain ⟨b,sigma2,nu,hTrip⟩ := Kyprianou.Ch06.WorkerA.realLevyTripletExists P X hS.1
  obtain ⟨Q,hQb,hQs,hQnu,hchar⟩ :=
    Kyprianou.Ch06.Bridges.tripletToPublished P X b sigma2 nu hS.1.1 hTrip
  have hnu : ProbabilityTheory.IsLevyMeasure nu := by
    rw [← hQnu]
    exact Q.levyMeasure_isLevyMeasure
  let sigma := NNReal.sqrt sigma2
  let Q' : ProbabilityTheory.LevyKhintchineTriple := ⟨-(-b),sigma^2,nu,hnu⟩
  have hQ : Q = Q' := by
    rcases Q with ⟨d,v,m,hm⟩
    change d = b at hQb
    change v = sigma2 at hQs
    change m = nu at hQnu
    subst d
    subst v
    subst m
    simp [Q',sigma,NNReal.sq_sqrt]
  have hYE : (fun t w => (Y t w : Real)) = (fun t w => if t = 0 then 0 else X t w) := by
    funext t w
    by_cases ht : t = 0 <;> simp [Y,X,ht]
  have hY : IsLevyProcess (fun t w => (Y t w : Real)) P := by
    rw [hYE]
    exact Kyprianou.Ch06.Bridges.realLevySourceToPublished P X hS.1
  have heq : ∀ᵐ w ∂P, ∀ t, (Y t w : Real) = X t w := by
    filter_upwards [hS.1.2.1] with w hw
    intro t
    by_cases ht : t = 0
    · subst t
      simpa [Y] using hw.symm
    · simp [Y,X,ht]
  have hcharY (t : NNReal) (xi : Real) :
      charFun (P.map (fun w => (Y t w : Real))) xi =
        Complex.exp (((t : Real) : Complex) * Kyprianou.Ch01.levyTripleExponent Q' xi) := by
    have he : (fun w => (Y t w : Real)) =ᵐ[P] X t := by
      filter_upwards [heq] with w hw using hw t
    rw [Measure.map_congr he,hchar]
    exact congrArg (fun R : ProbabilityTheory.LevyKhintchineTriple =>
      Complex.exp (((t : Real) : Complex) * Kyprianou.Ch01.levyTripleExponent R xi)) hQ
  obtain ⟨hn,hs,hi,hd⟩ := Kyprianou.Ch02.subordinatorMarginalNecessityV1
    (-b) sigma nu hnu P (fun t w => (Y t w : Real)) hY hcharY
    (fun t => Eventually.of_forall (fun w => (Y t w).coe_nonneg))
  let dr : Real := -(-b) - ∫ x in Ioo (0 : Real) 1, x ∂nu
  let N : Measure NNReal := Measure.map Real.toNNReal (nu.restrict (Ioi 0))
  refine ⟨dr.toNNReal,N,?_,?_,?_⟩
  · dsimp [N]
    rw [Measure.map_apply measurable_real_toNNReal (measurableSet_singleton 0),
      Measure.restrict_apply ((measurableSet_singleton 0).preimage measurable_real_toNNReal)]
    have hz : Real.toNNReal ⁻¹' ({0} : Set NNReal) ∩ Ioi (0 : Real) = ∅ := by
      ext x
      simp only [Set.mem_inter_iff,Set.mem_preimage,Set.mem_singleton_iff,Set.mem_Ioi,
        Set.mem_empty_iff_false,iff_false]
      rintro ⟨he,hp⟩
      exact (ne_of_gt (Real.toNNReal_pos.mpr hp)) he
    rw [hz,measure_empty]
  · dsimp [N]
    rw [lintegral_map (by fun_prop) measurable_real_toNNReal]
    have he : (∫⁻ y : Real, ENNReal.ofReal (min 1 (y.toNNReal : Real))
        ∂nu.restrict (Ioi 0)) =
        ∫⁻ y : Real, ENNReal.ofReal (min 1 |y|) ∂nu.restrict (Ioi 0) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      rw [Real.coe_toNNReal y (show 0 ≤ y from hy.le),abs_of_nonneg hy.le]
    rw [he]
    exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall (fun y => by positivity))).mp hi.2
  intro s q
  have hLap := Kyprianou.Ch02.subordinatorComplexLaplaceFromTripletV1
    P Y (-b) sigma nu hnu hY hcharY hn hs hi hd s ((q : Real) : Complex) (by simp)
  dsimp only at hLap
  have hleft : (fun w => Complex.exp (-((q : Real) : Complex) * ((Y s w : Real) : Complex))) =
      fun w => ((Real.exp (-(q : Real) * (Y s w : Real)) : Real) : Complex) := by
    funext w
    rw [Complex.ofReal_exp]
    push_cast
    rfl
  have hright : (fun x : Real => 1 - Complex.exp (-((q : Real) : Complex) * (x : Complex))) =
      fun x => ((1 - Real.exp (-(q : Real) * x) : Real) : Complex) := by
    funext x
    rw [Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_exp]
    push_cast
    rfl
  rw [hleft,integral_complex_ofReal,hright,integral_complex_ofReal] at hLap
  have hreal :
      (∫ w, Real.exp (-(q : Real) * (Y s w : Real)) ∂P) =
      Real.exp (-(s : Real) * (dr * (q : Real) +
        ∫ x in Ioi (0 : Real), (1 - Real.exp (-(q : Real) * x)) ∂nu)) := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_exp]
    push_cast
    exact hLap
  have hJ :
      (∫ x in Ioi (0 : Real), (1 - Real.exp (-(q : Real) * x)) ∂nu) =
        (∫⁻ y : NNReal, ENNReal.ofReal
          (1 - Real.exp (-(q : Real) * (y : Real))) ∂N).toReal := by
    dsimp [N]
    rw [lintegral_map (by fun_prop) measurable_real_toNNReal]
    rw [integral_eq_lintegral_of_nonneg_ae
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
          exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [q.coe_nonneg, (show (0 : Real) ≤ x from (show (0 : Real) < x from hx).le)])))
      ((by fun_prop : Measurable (fun x : Real => 1 - Real.exp (-(q : Real) * x))).aestronglyMeasurable)]
    congr 1
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.coe_toNNReal x (show 0 ≤ x from hx.le)]
  have he : (∫ w, Real.exp (-(q : Real) * (S s w : Real)) ∂P) =
      ∫ w, Real.exp (-(q : Real) * (Y s w : Real)) ∂P := by
    apply integral_congr_ae
    filter_upwards [heq] with w hw
    rw [hw s]
  rw [he,hreal,hJ,Real.coe_toNNReal dr (show 0 ≤ dr from hd)]
