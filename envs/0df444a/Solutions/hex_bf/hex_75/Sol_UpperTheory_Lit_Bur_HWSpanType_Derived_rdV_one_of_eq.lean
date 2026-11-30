-- Prove2me | solution 1 for UpperTheory.Lit.Bur.HWSpanType.Derived.rdV_one_of_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T18:58:16.772602+00:00
-- url     : https://prove2.me/submissions/5d3098aa-dccc-4754-892e-5097800a0940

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
import Theorems.hex_89.hex_0b.Thm_UpperTheory_Lit_Bur_HWSpanType_Derived_hasDerivAt_rdV
import Theorems.hex_e9.hex_94.Thm_Formalism_REAL_exp_indefinite_unitary_holds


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
noncomputable section
open UpperTheory UpperTheory.Lit UpperTheory.Lit.Bur UpperTheory.Lit.Bur.HWSpanType UpperTheory.Lit.Bur.HWSpanType.Derived
open Formalism.REAL
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ} {ε : Fin n → Bool} {B : Type} [NormedRing B] [NormedAlgebra ℂ B]
  {σ : Matrix (Fin n) (Fin n) ℂ → B}
namespace UpperTheory.Lit.Bur.HWSpanType.Derived
theorem _root_.solution (hs : SmoothOnGV ε σ) {f : Matrix (Fin n) (Fin n) ℂ → B} {b : B}
    (hf : ∀ g, inUJ ε g → f g = σ g * b) {X : Matrix (Fin n) (Fin n) ℂ} (hX : inG ε X) :
    RdV X f 1 = RdV X σ 1 * b := by
  rw [← ((hasDerivAt_rdV hs hX).mul_const b).deriv, RdV]
  congr 1
  funext t
  rw [Matrix.one_mul]
  exact hf _ (exp_indefinite_unitary_holds n ε X hX t)
end UpperTheory.Lit.Bur.HWSpanType.Derived
