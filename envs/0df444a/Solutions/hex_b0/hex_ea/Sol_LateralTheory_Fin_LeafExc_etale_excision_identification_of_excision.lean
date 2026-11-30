-- Prove2me | solution 1 for LateralTheory.Fin.LeafExc.etale_excision_identification_of_excision
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T21:58:52.519216+00:00
-- url     : https://prove2.me/submissions/81db6cb1-c599-4ea3-8263-b568a4674a78

import Definitions.hex_0c.hex_d1.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcIdentPf
import Definitions.hex_d8.hex_3d.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcDegPf
import Definitions.hex_8a.hex_45.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcFormalPf
import Definitions.hex_fc.hex_56.Def_Development_EtaleCohomology_CohomologicalPurity_LeafFreeCokInjPf
import Definitions.hex_c0.hex_36.Def_Development_EtaleCohomology_CohomologicalPurity_LeafFreeCokPfSurj
import Definitions.hex_51.hex_3e.Def_Development_EtaleCohomology_CohomologicalPurity_LeafSurjGeoPf
import Definitions.hex_4e.hex_0f.Def_Development_EtaleCohomology_CohomologicalPurity_LeafInjGeoPf
import Definitions.hex_6a.hex_6f.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcSheafCut
import Definitions.hex_fc.hex_8f.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcPf
import Definitions.hex_14.hex_a6.Def_Development_EtaleCohomology_CohomologicalPurity_FinLeafExc
import Theorems.hex_3d.hex_ea.Thm_LateralTheory_CohomologicalPurity_EtaleExcIdent


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.Fin LateralTheory.Fin.LeafExc
namespace LateralTheory.Fin.LeafExc
theorem _root_.solution : LateralTheory.CohomologicalPurity.LeafExcIdent := by
  apply LateralTheory.CohomologicalPurity.EtaleExcIdent
end LateralTheory.Fin.LeafExc
