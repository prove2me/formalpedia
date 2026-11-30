-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.JN.product_unique_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:32:52.116834+00:00
-- url     : https://prove2.me/submissions/a4c89b07-e88d-4377-96f6-532bb8db9efc

import Definitions.hex_62.hex_c4.Def_Formalism_WachLatticeTwists_HerrComplexInjectivity_Statement
import Definitions.hex_b3.hex_46.Def_Formalism_WachLatticeTwists_WachProductBases_WachConsequencesFurther
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_4f.hex_25.Def_Formalism_WachLatticeTwists_HerrComplexInjectivity_HerrComplexProofs_ShortExactSequenceHolds
import Theorems.hex_c0.hex_3c.Thm_Formalism_RepresentationBoundsCohomology_JN_wach_ext

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.JN
open Formalism.CoboundaryTransfers Formalism.RepresentationBoundsCohomology.N1 Formalism.RepresentationBoundsCohomology.N2
namespace Formalism.RepresentationBoundsCohomology.JN
theorem _root_.solution : StatProdUnique := by
  intro O A _ _ _ S ι pr D _ _ _ _ W M₀ V V' hV hV'
  obtain ⟨a, b, c⟩ := hV
  obtain ⟨a', b', c'⟩ := hV'
  exact wach_ext V V' (a.trans a'.symm)
    (LinearMap.ext fun x => funext fun i => (b x i).trans (b' x i).symm)
    (LinearMap.ext fun x => funext fun i => (c x i).trans (c' x i).symm)
end Formalism.RepresentationBoundsCohomology.JN
