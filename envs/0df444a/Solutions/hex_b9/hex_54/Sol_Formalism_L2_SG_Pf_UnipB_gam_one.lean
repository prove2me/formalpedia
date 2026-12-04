-- Prove2me | solution 1 for Formalism.L2.SG.Pf.UnipB.gam_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T14:56:25.827569+00:00
-- url     : https://prove2.me/submissions/992c5266-5265-4253-bd15-36e0a9941af3

import Mathlib
import Definitions.hex_09.hex_29.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipRat
import Definitions.hex_f7.hex_b2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipLatPf
import Definitions.hex_a8.hex_5c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipStmt
import Definitions.hex_6b.hex_d4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipLatStmt
import Definitions.hex_e5.hex_08.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsDifferentialLattice
import Definitions.hex_24.hex_21.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_PrincipalCongruenceMemLevel
import Theorems.hex_ee.hex_f7.Thm_Formalism_L2_SG_Pf_one_mem_Kg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open scoped Classical TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.UnipB
open Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.L2.SG.Pf.Unip
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
namespace Formalism.L2.SG.Pf.UnipB
theorem _root_.solution : (1 : X.B.I.Ginf) ∈ Gam X u :=
  ⟨1, (Formalism.MainNotions.LeviCoordinates.rr_GF X.B.I).one_mem, rfl, (NinfSub X.eR (X.zR u)).one_mem,
    (NfinSub X.eR (X.zR u)).one_mem, one_mem_Kg X.B.I X.B.g⟩
end Formalism.L2.SG.Pf.UnipB
