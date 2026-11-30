-- Prove2me | solution 1 for ReciprocityTheory.PGsh.bx_tangentPairing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:36:20.216136+00:00
-- url     : https://prove2.me/submissions/4c82672d-3ce5-43ff-b265-f6b93678b623

import Definitions.hex_30.hex_25.Def_ReciprocityTheory_DualLattices_IsPairingValueAddRight
import Definitions.hex_5b.hex_5a.Def_ReciprocityTheory_DualLattices_HeightFunctionalStatementOfPairingProperties
import Definitions.hex_c6.hex_59.Def_ReciprocityTheory_DualLattices_TangentPairingStatementOfHeightFunctional
import Definitions.hex_c8.hex_d6.Def_ReciprocityTheory_DualLattices_ThmAFull
import Definitions.hex_2d.hex_f0.Def_ReciprocityTheory_DualLattices_AinfTower
import Definitions.hex_ac.hex_67.Def_ReciprocityTheory_DualLattices_ThmAAll
import Theorems.hex_b7.hex_9d.Thm_ReciprocityTheory_PGsh_bx_heightFunctional
import Theorems.hex_e3.hex_b9.Thm_ReciprocityTheory_PGsh_BX_tangentPairingStatement_of_heightFunctional


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.PGsh
namespace ReciprocityTheory.PGsh
theorem _root_.solution {R₀ : Type*} [CommRing R₀] (B : BX R₀) : TangentPairingStatement B := B.tangentPairingStatement_of_heightFunctional (bx_heightFunctional B)
end ReciprocityTheory.PGsh
