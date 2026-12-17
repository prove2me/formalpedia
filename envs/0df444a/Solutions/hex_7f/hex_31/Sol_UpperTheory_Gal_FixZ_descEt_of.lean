-- Prove2me | solution 1 for UpperTheory.Gal.FixZ.descEt_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:45:38.273254+00:00
-- url     : https://prove2.me/submissions/18bde0e5-4ef7-4ffe-a926-bfccf6f755e7

import Mathlib
import Definitions.hex_4f.hex_9e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IsogenyEtaleTranslation_EtCancel
import Definitions.hex_7c.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FormallyUnramifiedOfCompOfEtaleOfSurjective
import Definitions.hex_f8.hex_1e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IsogenyEtaleTranslation_PDescEt
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_93.hex_6d.Thm_GlobalTheory_etale_of_comp_of_etale_of_surjective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open UpperTheory UpperTheory.Gal UpperTheory.Gal.FixZ
namespace UpperTheory.Gal.FixZ
theorem _root_.solution : DescEt := by
  intro A B C c f hc hs hf hcf
  exact GlobalTheory.etale_of_comp_of_etale_of_surjective c f
end UpperTheory.Gal.FixZ
