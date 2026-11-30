-- Prove2me | solution 1 for UpperTheory.Lit.Bur.HWSpanType.root_kills
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:34:52.383379+00:00
-- url     : https://prove2.me/submissions/fcae09f1-f234-4ae5-af84-dea904f8ad8b

import Mathlib
import Definitions.hex_50.hex_cf.Def_Formalism_HermitianCurvature_BesselNonvanishingReduction
import Definitions.hex_71.hex_8c.Def_Formalism_HermitianCurvature_WeylElementCommutesLevelOne
import Definitions.hex_cc.hex_7a.Def_Formalism_RealPlaceAnalysis_QuotientSettingHolds
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_fa.hex_a2.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CompactExponentialSurjective
import Definitions.hex_76.hex_3b.Def_Formalism_PeriodIntegrals_UpqRep
import Definitions.hex_d6.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsWtOnIffOfTorus
import Definitions.hex_0c.hex_68.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SetIntegralDifferentiability
import Definitions.hex_48.hex_20.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_BesselModels_HWSpan
import Theorems.hex_7a.hex_f3.Thm_UpperTheory_Lit_Bur_HWSpanType_mem_of_skew
import Theorems.hex_33.hex_d1.Thm_UpperTheory_Lit_Bur_HWSpanType_actL_single
import Theorems.hex_61.hex_ca.Thm_UpperTheory_Lit_Bur_HWSpanType_hasDerivAt_exp_entry

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Finset
open scoped InnerProductSpace ContDiff Topology
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory
open scoped InnerProductSpace ENNReal
noncomputable section
open UpperTheory UpperTheory.Lit UpperTheory.Lit.Bur UpperTheory.Lit.Bur.HWSpanType
open PI.UpqRep UpperTheory.Lit.Bur.HWSpanType.Wt
variable {k : ℕ} {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  {π : Matrix (Fin k) (Fin k) ℂ → (W →L[ℂ] W)}
namespace UpperTheory.Lit.Bur.HWSpanType
theorem _root_.solution (E : Fin k → Fin k → Module.End ℂ W)
    (hE : ∀ Z : Matrix (Fin k) (Fin k) ℂ, Zᴴ = -Z → ∀ v,
      HasDerivAt (fun t : ℝ => π (NormedSpace.exp ((t : ℂ) • Z)) v) (∑ a, ∑ b, Z a b • E a b v) 0)
    (x : W) (hd : DifferentiableAt ℂ (fun B : Fin k → Fin k → ℂ => π (Matrix.of B) x)
      (Matrix.of.symm (1 : Matrix (Fin k) (Fin k) ℂ)))
    (a b : Fin k) (hfix : ∀ t : ℝ, π (1 + (t : ℂ) • Matrix.single a b 1) x = x) : E a b x = 0 := by
  set D := fderiv ℂ (fun B : Fin k → Fin k → ℂ => π (Matrix.of B) x)
      (Matrix.of.symm (1 : Matrix (Fin k) (Fin k) ℂ)) with hD
  have hcurve : ∀ (γ : ℝ → Matrix (Fin k) (Fin k) ℂ) (Z : Matrix (Fin k) (Fin k) ℂ), γ 0 = 1 →
      (∀ i j, HasDerivAt (fun t => γ t i j) (Z i j) 0) →
      HasDerivAt (fun t => π (γ t) x) (D (Matrix.of.symm Z)) 0 := by
    intro γ Z h0 hγ
    have h1 : HasDerivAt (fun t => (Matrix.of.symm (γ t) : Fin k → Fin k → ℂ)) (Matrix.of.symm Z) 0 :=
      hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => hγ i j
    have h2 := (hd.hasFDerivAt.restrictScalars ℝ)
    rw [← h0] at h2
    have h3 := h2.comp_hasDerivAt 0 h1
    rw [h0] at h3
    exact h3
  let DL : Matrix (Fin k) (Fin k) ℂ →ₗ[ℂ] W :=
    (D : (Fin k → Fin k → ℂ) →ₗ[ℂ] W).comp (Matrix.ofLinearEquiv ℂ).symm.toLinearMap
  have h1 : (actL E x - DL) (Matrix.single a b 1) ∈ (⊥ : Submodule ℂ W) := by
    refine mem_of_skew _ _ (fun Z hZ => ?_) _
    rw [Submodule.mem_bot, LinearMap.sub_apply, sub_eq_zero]
    exact (hE Z hZ x).unique (hcurve _ Z (by simp) (hasDerivAt_exp_entry Z))
  rw [Submodule.mem_bot, LinearMap.sub_apply, sub_eq_zero, actL_single] at h1
  have h2 := hcurve (fun t => 1 + (t : ℂ) • Matrix.single a b 1) (Matrix.single a b 1) (by simp) (by
    intro i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const
      (Matrix.single a b (1 : ℂ) i j)).const_add ((1 : Matrix (Fin k) (Fin k) ℂ) i j))
  simp only [hfix] at h2
  rw [h1]
  exact h2.unique (hasDerivAt_const (0 : ℝ) x)
end UpperTheory.Lit.Bur.HWSpanType
