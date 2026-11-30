-- Prove2me | solution 1 for GlobalTheory.HeckeGal.Model.absPow_two_isAlgPos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:03:56.133185+00:00
-- url     : https://prove2.me/submissions/48ae0eae-0af7-403f-a303-94ca60dfd7ad

import Mathlib
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_41.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AbsCharNotUnitary
import Definitions.hex_de.hex_03.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__AbsPowOneNotIsAlgRat_164ae9f77981016f
import Theorems.hex_d1.hex_8c.Thm_GlobalTheory_HeckeGal_Model_absPow_two_isAlg
import Theorems.hex_08.hex_94.Thm_GlobalTheory_HeckeGal_isAlgPos_of_isAlg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host
open GlobalTheory GlobalTheory.HeckeGal GlobalTheory.HeckeGal.Model
variable (E : Type) [Field E] [NumberField E]
namespace GlobalTheory.HeckeGal.Model
theorem _root_.solution : IsAlgPos (absPow E 2) (fun _ => 2) := isAlgPos_of_isAlg (absPow_two_isAlg E)
end GlobalTheory.HeckeGal.Model
