-- Prove2me | solution 1 for PositivityTheory.Rg.Bc.ArchbcB.B.M4.twisted_orbital_integral_proportional
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T19:56:05.350836+00:00
-- url     : https://prove2.me/submissions/126ecd67-463b-4745-a259-6c5ef95c9dfb

import Mathlib
import Definitions.hex_cf.hex_de.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_TwistedConjugationNorms_OneCoset
import Definitions.hex_23.hex_fd.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_TwistedConjugationNorms_RelIndexNeZeroOfCompactOpen
import Definitions.hex_c7.hex_f0.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_TwistedConjugationNorms_HilbertNinetyNorms_TwistedOrbitalIntegralIndicatorInvIndex
import Theorems.hex_df.hex_09.Thm_PositivityTheory_Rg_Bc_ArchbcB_B_M4_finsum_const_mul_eq
import Theorems.hex_78.hex_43.Thm_PositivityTheory_Rg_Bc_ArchbcB_B_M4_avg_const_mul
import Theorems.hex_b6.hex_e1.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_M4
import Theorems.hex_ed.hex_87.Thm_GlobalTheory_BCT_StTwLevel_avg_const_mul
import Theorems.hex_6a.hex_06.Thm_GlobalTheory_LeviDesc_avg_const_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.BCT
open scoped Classical
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Bc PositivityTheory.Rg.Bc.ArchbcB PositivityTheory.Rg.Bc.ArchbcB.B PositivityTheory.Rg.Bc.ArchbcB.B.M4
variable {G : Type} [Group G] [TopologicalSpace G]
namespace PositivityTheory.Rg.Bc.ArchbcB.B.M4
theorem _root_.solution (θ : G →* G) (K : Subgroup G) (δ : G) (f₁ f₂ : G → ℂ) (c : ℂ)
    (h : ∀ p : G, f₁ (p⁻¹ * δ * θ p) = c * f₂ (p⁻¹ * δ * θ p)) : twOrb θ K δ f₁ = c * twOrb θ K δ f₂ := by
  unfold twOrb
  rw [← finsum_const_mul_eq]
  refine finsum_congr fun q => ?_
  have e : (fun k : K => f₁ ((Quotient.out q * k)⁻¹ * δ * θ (Quotient.out q * k))) =
      fun k : K => c * f₂ ((Quotient.out q * k)⁻¹ * δ * θ (Quotient.out q * k)) := funext fun k => h _
  rw [e, avg_const_mul]
  ring
end PositivityTheory.Rg.Bc.ArchbcB.B.M4
