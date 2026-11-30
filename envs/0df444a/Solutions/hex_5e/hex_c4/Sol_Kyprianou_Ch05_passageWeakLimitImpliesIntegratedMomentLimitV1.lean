-- Prove2me | solution 1 for Kyprianou.Ch05.passageWeakLimitImpliesIntegratedMomentLimitV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T20:30:11.599904+00:00
-- url     : https://prove2.me/submissions/7a17c55c-7fac-4671-becb-b0dd2e82a345

import Theorems.hex_e4.hex_36.Thm_Kyprianou_Ch05_fullWeightedPassageSpatialIntegrableV1
import Theorems.hex_32.hex_22.Thm_Kyprianou_Ch05_jointFirstPassageMomentUnitBoundV1
import Theorems.hex_de.hex_50.Thm_Kyprianou_Ch05_unkilledPassageAEFromPositiveLaplaceV1
import Theorems.hex_c3.hex_1e.Thm_Kyprianou_Ch05_unkilledFinitePassageBoundaryAEV1
import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_63.hex_3c.Def_Kyprianou_Ch05_WeakPassageObservables
import Definitions.hex_19.hex_f7.Def_Kyprianou_Ch05_ExponentialPassageMoments
open MeasureTheory Filter Set ProbabilityTheory Kyprianou.Ch05
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false
/-- Dominated convergence over the positive barrier variable. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real) (death : Omega → WithTop NNReal)
    (d : Real) (Pi : Measure Real) (Phi : Real → Real) (U : Real → Measure Real)
    (hKilled : IsKilledSubordinator P Y death 0)
    (hTriplet : IsKilledLaplaceTriplet 0 d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ w, Real.exp (-theta * Y t w) ∂P) = Real.exp (-(t : Real) * Phi theta))
    (hLeft : IsLeftLimitVersion P Y Yleft) (hPotential : IsKilledPotentialFamily P Y death U)
    (h1 : 0 < Phi 1) (l : Filter Real) [l.IsCountablyGenerated]
    (hp : ∀ᶠ t in l, 0 < t)
    (hscale : ∀ y : Real, 0 < y → Tendsto (fun t => t*y) l l)
    (mu : Measure (Real × Real)) [IsProbabilityMeasure mu]
    (hW : ∀ f : Real × Real → Real, IsBoundedContinuousTest f →
      Tendsto (fun x => ∫ w in {w : Omega | PassageFinite Y death x w},
        f (Yleft (passageFiniteTime Y death x w) w / x,
          passageOvershoot Y death x w / x) ∂P) l (nhds (∫ z, f z ∂mu)))
    (a : Real) (ha : 0 ≤ a) :
    Tendsto (fun t => ∫ y in Ioi (0 : Real), Real.exp (-y) *
      jointFirstPassageMoment P Y Yleft death (a/t) 0 (t*y) false) l
      (nhds (∫ y in Ioi (0 : Real), Real.exp (-y) *
        (∫ z : Real × Real, Real.exp (-a*y*min 1 (max 0 z.1)) ∂mu))) := by
  let F := fun t y : Real => Real.exp (-y) *
    jointFirstPassageMoment P Y Yleft death (a/t) 0 (t*y) false
  let f := fun y : Real => Real.exp (-y) *
    (∫ z : Real × Real, Real.exp (-a*y*min 1 (max 0 z.1)) ∂mu)
  change Tendsto (fun t => ∫ y in Ioi (0 : Real), F t y) l (nhds (∫ y in Ioi (0 : Real), f y))
  apply tendsto_integral_filter_of_dominated_convergence (fun y : Real => Real.exp (-y))
  · filter_upwards [hp] with t ht
    let g := fun x : Real => Real.exp (-(1/t)*x) *
      jointFirstPassageMoment P Y Yleft death (a/t) 0 x false
    have hg : IntegrableOn g (Ioi 0) :=
      fullWeightedPassageSpatialIntegrableV1 P Y Yleft death d Pi Phi U
        hKilled hTriplet hLaplaceLaw hLeft hPotential h1 (1/t) (a/t) 0
        (one_div_pos.mpr ht) (div_nonneg ha ht.le) le_rfl
    have hh := (integrableOn_Ioi_comp_mul_left_iff g 0 ht).2 (by simpa using hg)
    apply hh.aestronglyMeasurable.congr
    exact Eventually.of_forall fun y => by
      dsimp [g,F]
      congr 2
      field_simp
  · filter_upwards [hp] with t ht
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with y hy
    have h := jointFirstPassageMomentUnitBoundV1 P Y Yleft death hKilled hLeft
      (t*y) (a/t) 0 (mul_pos ht hy) (div_nonneg ha ht.le) le_rfl false
    dsimp [F]
    rw [abs_of_nonneg (mul_nonneg (Real.exp_pos _).le h.1)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le h.2
  · change IntegrableOn (fun y : Real => Real.exp (-y)) (Ioi 0)
    simpa only [neg_mul,one_mul] using
      (integrableOn_exp_mul_Ioi (by norm_num : (-1 : Real) < 0) 0)
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with y hy
    let test := fun z : Real × Real => Real.exp (-a*y*min 1 (max 0 z.1))
    have htst : IsBoundedContinuousTest test := by
      refine ⟨by unfold test; fun_prop,1,zero_le_one,?_⟩
      intro z
      have hh : 0 ≤ min 1 (max 0 z.1) := le_min zero_le_one (le_max_left _ _)
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) (show 0 < y from hy).le) hh)
    have h := ((hW test htst).comp (hscale y hy)).const_mul (Real.exp (-y))
    apply h.congr'
    filter_upwards [hp] with t ht
    dsimp [Function.comp_def,F]
    congr 1
    have hfin := unkilledPassageAEFromPositiveLaplaceV1 P Y death Phi hKilled
      hLaplaceLaw h1 (t*y)
    have hB := unkilledFinitePassageBoundaryAEV1 P Y Yleft death hKilled hLeft
      (t*y) (mul_pos ht hy)
    have hmem : ∀ᵐ w ∂P, w ∈ ({w : Omega | PassageFinite Y death (t*y) w} : Set Omega) := hfin
    rw [Measure.restrict_eq_self_of_ae_mem hmem]
    unfold jointFirstPassageMoment
    apply integral_congr_ae
    filter_upwards [hfin, hB] with w hw hbw
    simp only [hw,Bool.false_eq_true,or_true,true_or,and_true,if_true,zero_mul,sub_zero]
    have hnon : 0 ≤ Yleft (passageFiniteTime Y death (t*y) w) w/(t*y) :=
      div_nonneg (hbw hw).2.2.1 (mul_pos ht hy).le
    have hle : Yleft (passageFiniteTime Y death (t*y) w) w/(t*y) ≤ 1 :=
      (div_le_one (mul_pos ht hy)).mpr (hbw hw).2.2.2
    dsimp [test]
    rw [max_eq_right hnon,min_eq_right hle]
    congr 1
    field_simp [ht.ne',(show 0 < y from hy).ne'] <;> ring
