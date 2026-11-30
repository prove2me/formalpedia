-- Prove2me | solution 1 for LateralTheory.E.LeafOneExistsPf.CocycleOfSec.LeafOneExists_of_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T21:09:32.518028+00:00
-- url     : https://prove2.me/submissions/5cae4a7a-f30f-4edc-aaac-0d7efe715bda

import Definitions.hex_6f.hex_fa.Def_Development_EtaleCohomology_EtaleSheaves_UnitExistence
import Definitions.hex_c0.hex_ec.Def_Development_EtaleCohomology_EtaleSheaves_UnitExistence_CocycleOfSec
import Theorems.hex_ae.hex_28.Thm_LateralTheory_E_LeafOneExistsPf_CocycleOfSec_leafCocycleOfSec_pf
import Theorems.hex_50.hex_5e.Thm_LateralTheory_E_LeafOneExistsPf_LeafOneExists_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafOneExistsPf LateralTheory.E.LeafOneExistsPf.CocycleOfSec
namespace LateralTheory.E.LeafOneExistsPf.CocycleOfSec
theorem _root_.solution (hU : LeafUnitSec) : LateralTheory.E.LeafOneSpecPf.LeafOneExists :=
  LeafOneExists_of hU leafCocycleOfSec_pf
end LateralTheory.E.LeafOneExistsPf.CocycleOfSec
