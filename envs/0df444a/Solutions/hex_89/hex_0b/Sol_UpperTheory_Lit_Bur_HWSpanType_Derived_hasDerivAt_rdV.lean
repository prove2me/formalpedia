-- Prove2me | solution 1 for UpperTheory.Lit.Bur.HWSpanType.Derived.hasDerivAt_rdV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T05:23:16.935+00:00
-- url     : https://prove2.me/submissions/4cab0e00-a84f-431f-a6b3-addac0027254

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
import Theorems.hex_19.hex_83.Thm_UpperTheory_Lit_Bur_HWSpanType_Derived_differentiableAt_exp_line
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
theorem _root_.solution {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : Matrix (Fin n) (Fin n) ℂ → E}
    (hf : SmoothOnGV ε f) {X : Matrix (Fin n) (Fin n) ℂ} (hX : inG ε X) :
    HasDerivAt (fun t : ℝ => f (NormedSpace.exp ((t : ℂ) • X))) (RdV X f 1) 0 := by
  have hone : inUJ ε (1 : Matrix (Fin n) (Fin n) ℂ) := by simpa using exp_indefinite_unitary_holds n ε X hX 0
  obtain ⟨U, F, hU, h1, hF, hfF⟩ := hf 1 hone
  have hd : DifferentiableAt ℝ (fun t : ℝ => NormedSpace.exp ((t : ℂ) • X)) 0 :=
    differentiableAt_pi.2 fun i => differentiableAt_pi.2 fun j => differentiableAt_exp_line X i j
  have h0 : NormedSpace.exp (((0 : ℝ) : ℂ) • X) = 1 := by simp
  have hFd : DifferentiableAt ℝ F (NormedSpace.exp (((0 : ℝ) : ℂ) • X)) := by
    rw [h0]
    exact (hF.contDiffAt (hU.mem_nhds h1)).differentiableAt (by simp)
  have hev : (fun t : ℝ => f (NormedSpace.exp ((t : ℂ) • X))) =ᶠ[𝓝 0]
      F ∘ fun t : ℝ => NormedSpace.exp ((t : ℂ) • X) := by
    filter_upwards [hd.continuousAt.preimage_mem_nhds (by rw [h0]; exact hU.mem_nhds h1)] with t ht
    exact hfF _ ht (exp_indefinite_unitary_holds n ε X hX t)
  have := ((hFd.comp 0 hd).congr_of_eventuallyEq hev).hasDerivAt
  simpa only [RdV, Matrix.one_mul] using this
end UpperTheory.Lit.Bur.HWSpanType.Derived
