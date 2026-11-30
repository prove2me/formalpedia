-- Prove2me | solution 1 for Kyprianou.Ch06.snUBVKilledPassageSmallLevelSlope
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T00:19:19.052695+00:00
-- url     : https://prove2.me/submissions/547bd441-3e7f-4ed5-bb5e-064aca8382a3

import Theorems.hex_29.hex_eb.Thm_Kyprianou_Ch06_snUBVPassageZeroSlopeOnSurvival
import Theorems.hex_62.hex_b2.Thm_Kyprianou_Ch06_strictUpperEntranceAEMeasurable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Positivity
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (b : Real) (sigma2 : NNReal) (nu : Measure Real)
    (psi : NNReal → Real) (Phi : NNReal → NNReal)
    (kill drift : NNReal) (ladderJump : Measure NNReal)
    (hX : IsRealLevyProcess P X)
    (hTriplet : IsLevyKhintchineTriplet P X b sigma2 nu)
    (hNoPositiveJumps : nu (Set.Ioi 0) = 0)
    (hUnboundedVariation : ¬ (sigma2 = 0 ∧
      (∫⁻ y in {y : Real | |y| < 1},
        ENNReal.ofReal |y| ∂nu) < ⊤))
    (hLaplace : ∀ (t lambda : NNReal),
      (∫ omega,
        Real.exp ((lambda : Real) * X t omega) ∂P) =
          Real.exp ((t : Real) * psi lambda))
    (hRightInverse : ∀ a : NNReal,
      psi (Phi a) = (a : Real))
    (hLadderMeasure : ladderJump {0} = 0 ∧
      (∫⁻ y : NNReal, ENNReal.ofReal (min 1 (y : Real))
        ∂ladderJump) < ⊤)
    (hLadderExponent : ∀ a : NNReal,
      (Phi a : Real) = (kill : Real) +
        (drift : Real) * (a : Real) +
        (∫⁻ y : NNReal,
          ENNReal.ofReal
            (1 - Real.exp (-(a : Real) * (y : Real)))
          ∂ladderJump).toReal)
    (hPassageTransform : ∀ (a x : NNReal),
      (∫ omega,
        if firstEntranceTime X 0 (Set.Ioi (x : Real)) omega = ⊤
        then (0 : Real)
        else Real.exp (-(a : Real) *
          (↑((firstEntranceTime X 0
             (Set.Ioi (x : Real)) omega).untopD 0) : Real)) ∂P) =
        Real.exp (-(x : Real) * (Phi a : Real)))
    (hDriftZero : drift = 0) :
    (∀ᵐ omega ∂P, ∃ delta : NNReal, 0 < delta ∧
      ∀ x : NNReal, 0 < x → x < delta →
        firstEntranceTime X 0 (Set.Ioi (x : Real)) omega ≠ ⊤) ∧
    (∀ᵐ omega ∂P,
      Tendsto (fun x : NNReal =>
        (firstEntranceTime X 0 (Set.Ioi (x : Real))
          omega).untopD 0 / x)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) := by
  have hSurv :     (∀ᵐ omega ∂P, ∃ delta : NNReal, 0 < delta ∧
      ∀ x : NNReal, 0 < x → x < delta →
        firstEntranceTime X 0 (Set.Ioi (x : Real)) omega ≠ ⊤) := by
    let T := firstEntranceTime X 0 (Ioi (0 : ℝ))
    have hm : AEMeasurable T P := strictUpperEntranceAEMeasurable P X hX 0
    let U := hm.mk T
    have hU : Measurable U := hm.measurable_mk
    have hEq : T =ᵐ[P] U := hm.ae_eq_mk
    let A : Set Omega := {w | U w ≠ ⊤}
    have hA : MeasurableSet A := (measurableSet_eq_fun hU measurable_const).compl
    have hv : (∫ w, if T w = ⊤ then (0 : ℝ) else 1 ∂P) = 1 := by
      simpa only [NNReal.coe_zero, zero_mul, neg_zero, Real.exp_zero] using hPassageTransform 0 0
    have hi : (∫ w, A.indicator (fun _ => (1 : ℝ)) w ∂P) = 1 := by
      refine Eq.trans ?_ hv
      apply integral_congr_ae
      filter_upwards [hEq] with w hw
      by_cases ht : T w = ⊤
      · simp [A, ← hw, ht]
      · simp [A, ← hw, ht]
    rw [integral_indicator hA, integral_const, smul_eq_mul, mul_one] at hi
    have hprob : P A = 1 := by
      change ((P.restrict A) univ).toReal = 1 at hi
      rw [Measure.restrict_apply MeasurableSet.univ, univ_inter] at hi
      have he := congrArg ENNReal.ofReal hi
      rw [ENNReal.ofReal_toReal (measure_ne_top P A), ENNReal.ofReal_one] at he
      exact he
    have hfinite : ∀ᵐ w ∂P, T w ≠ ⊤ := by
      filter_upwards [(mem_ae_iff_prob_eq_one hA).mpr hprob,hEq] with w hw he
      rw [he]
      exact hw
    filter_upwards [hfinite] with w hw
    let C : Set NNReal := {t | 0 < t ∧ X t w > 0}
    have hC : C.Nonempty := by
      by_contra hc
      have hEmpty := Set.not_nonempty_iff_eq_empty.mp hc
      have ht : T w = ⊤ := by
        change sInf ((fun t : NNReal => (t : WithTop NNReal)) ''
          {t | 0 < t ∧ (0 : ℝ) + X t w ∈ Ioi (0 : ℝ)}) = ⊤
        have he : {t : NNReal | 0 < t ∧ (0 : ℝ) + X t w ∈ Ioi (0 : ℝ)} = C := by
          ext t
          simp [C]
        rw [he,hEmpty,image_empty,sInf_empty]
      exact hw ht
    obtain ⟨t,ht,hx⟩ := hC
    let δ := Real.toNNReal (X t w)
    have hd : 0 < δ := Real.toNNReal_pos.mpr hx
    have hδ : (δ : ℝ) = X t w := Real.coe_toNNReal _ hx.le
    refine ⟨δ,hd,?_⟩
    intro x _ hxd
    have hx' : (x : ℝ) < X t w := by
      rw [← hδ]
      exact_mod_cast hxd
    have hle : firstEntranceTime X 0 (Ioi (x : ℝ)) w ≤ (t : WithTop NNReal) := by
      apply sInf_le
      exact ⟨t,⟨ht,by simpa using hx'⟩,rfl⟩
    exact ne_of_lt (hle.trans_lt (WithTop.coe_lt_top _))
  exact ⟨hSurv, snUBVPassageZeroSlopeOnSurvival P X b sigma2 nu psi Phi kill drift ladderJump hX hTriplet hNoPositiveJumps hUnboundedVariation hLaplace hRightInverse hLadderMeasure hLadderExponent hPassageTransform hDriftZero hSurv⟩
