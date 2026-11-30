-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.DictPf.LeafDict_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:59:03.752139+00:00
-- url     : https://prove2.me/submissions/6acc3be3-5cb7-4124-9c37-69f5ebff8476

import Definitions.hex_a6.hex_fe.Def_Development_EtaleCohomology_CohomologicalPurity_LeafClCut
import Definitions.hex_ac.hex_10.Def_Development_EtaleCohomology_KummerTheory_FlasquePf
import Definitions.hex_30.hex_de.Def_Development_EtaleCohomology_CohomologicalPurity_LeafDictPf
import Theorems.hex_d9.hex_3d.Thm_LateralTheory_CohomologicalPurity_DictPf_cls_surj
import Theorems.hex_54.hex_f0.Thm_LateralTheory_CohomologicalPurity_DictPf_cls_ker
import Theorems.hex_a0.hex_c3.Thm_LateralTheory_CohomologicalPurity_DictPf_cls_nat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.DictPf
namespace LateralTheory.CohomologicalPurity.DictPf
theorem _root_.solution (hD : Cl.LeafDisc) (hE : LeafEv) (hP : LeafPair) (hB : LeafDbl) : Cl.LeafDict := fun q n i =>
  ⟨fun U => cls hD hE hP hB q n i U, fun U => cls_surj hD hE hP hB q n i U, fun U a => cls_ker hD hE hP hB q n i U a,
    fun f U' U h a a' ha => cls_nat hD hE hP hB q n i f U' U h a a' ha⟩
end LateralTheory.CohomologicalPurity.DictPf
