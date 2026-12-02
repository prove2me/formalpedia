-- Prove2me | solution 1 for LateralTheory.E.FPColimPf.colim_mkU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T15:49:32.519151+00:00
-- url     : https://prove2.me/submissions/c168decb-a8da-47d9-a3cf-adc9a703176a

import Definitions.hex_98.hex_2a.Def_Development_EtaleCohomology_EtaleSheaves_CompPf
import Definitions.hex_9a.hex_a5.Def_Development_EtaleCohomology_EtaleSheaves_FPColimPf
import Theorems.hex_a0.hex_89.Thm_LateralTheory_E_FPColimPf_fp_diag

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MvPolynomial
open LateralTheory LateralTheory.E LateralTheory.E.FPColimPf
attribute [local instance] Classical.propDecidable
variable (X : CommRingCat.{0}) (A : Type) [CommRing A] [Algebra X A]
variable {X}
namespace LateralTheory.E.FPColimPf
theorem _root_.solution : (FP X).colimitsOfShape (Idx X A) (mkU X A) :=
  ⟨{ diag := diag A, ι := (cocone A).ι, isColimit := isColimitCocone A, prop_diag_obj := fp_diag A }⟩
end LateralTheory.E.FPColimPf
