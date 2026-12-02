-- Prove2me | solution 1 for GlobalTheory.KeyOriginNoeth.comap_originIdeal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T16:58:44.495155+00:00
-- url     : https://prove2.me/submissions/53422adc-3397-4073-9202-5a72067b294c

import Mathlib
import Definitions.hex_15.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsorsTrivial
import Definitions.hex_c0.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OriginIdeal
import Definitions.hex_82.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNoetherianNormalLocalApprox
import Definitions.hex_77.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorsorModelFilteredColimitStatement
import Definitions.hex_c8.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorsorDescentDirectedUnionSubringStatement
import Definitions.hex_fe.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNoetherianModelTorsorOrigin
import Theorems.hex_af.hex_dd.Thm_GlobalTheory_KeyOriginNoeth_mem_originIdeal_iff
import Theorems.hex_c7.hex_ef.Thm_GlobalTheory_GenFibMap_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
open GlobalTheory GlobalTheory.KeyOriginNoeth
namespace GlobalTheory.KeyOriginNoeth
theorem _root_.solution (A T : Type) [CommRing A] [IsLocalRing A] [CommRing T] [IsLocalRing T]
    (i : A →+* T) [IsLocalHom i] :
    (GlobalTheory.KeyOriginCut.originIdeal T).comap (Polynomial.mapRingHom i) = GlobalTheory.KeyOriginCut.originIdeal A := by
  ext f
  rw [Ideal.mem_comap, mem_originIdeal_iff, mem_originIdeal_iff, Polynomial.coe_mapRingHom,
    Polynomial.coeff_map, mem_maximalIdeal, mem_maximalIdeal, mem_nonunits_iff, mem_nonunits_iff,
    isUnit_map_iff]
end GlobalTheory.KeyOriginNoeth
