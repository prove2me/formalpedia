-- Prove2me | solution 1 for GlobalTheory.DetInv.ringEquiv_tilt_theta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:09:12.568299+00:00
-- url     : https://prove2.me/submissions/7a79ddfe-add3-4a5b-8d10-913094a7e99f

import Mathlib
import Definitions.hex_6d.hex_8c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsDetEltOne
import Definitions.hex_e8.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FontaineThetaNatural
import Definitions.hex_41.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TiltLiftOfRingAutomorphism
import Theorems.hex_ad.hex_7e.Thm_GlobalTheory_DetInv_tiltEquiv_coeff
import Theorems.hex_1e.hex_e1.Thm_GlobalTheory_Per_fontaineTheta_natural
import Theorems.hex_30.hex_fa.Thm_GlobalTheory_Per_untilt_natural


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.DetInv
namespace GlobalTheory.DetInv
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (O : Type) [CommRing O] [Fact ¬IsUnit (p : O)]
    [IsAdicComplete (Ideal.span {(p : O)}) O] (γ : O ≃+* O), ∃ Γ : PreTilt O p ≃+* PreTilt O p,
    (∀ x, (Γ x).untilt = γ x.untilt) ∧ ∀ a : Ainf p O, WittVector.fontaineTheta O p
      (WittVector.map (Γ : PreTilt O p →+* PreTilt O p) a) = γ (WittVector.fontaineTheta O p a) := by
  intro p _ O _ _ _ γ
  refine ⟨tiltEquiv p γ, fun x => ?_, fun a => ?_⟩
  · exact GlobalTheory.Per.untilt_natural (γ : O →+* O) (tiltEquiv p γ : PreTilt O p →+* PreTilt O p)
      (fun x n y hy => tiltEquiv_coeff p γ x n y hy) x
  · exact GlobalTheory.Per.fontaineTheta_natural (γ : O →+* O) (tiltEquiv p γ : PreTilt O p →+* PreTilt O p)
      (fun x n y hy => tiltEquiv_coeff p γ x n y hy) a
end GlobalTheory.DetInv
