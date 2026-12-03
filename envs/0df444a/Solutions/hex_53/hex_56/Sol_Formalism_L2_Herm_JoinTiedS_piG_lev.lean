-- Prove2me | solution 1 for Formalism.L2.Herm.JoinTiedS.piG_lev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T07:49:08.988156+00:00
-- url     : https://prove2.me/submissions/30493ebb-7e37-4c01-8a31-7652b513d611

import Definitions.hex_f8.hex_85.Def_Formalism_LocalToGlobal_HermitianColumns_StarConj
import Definitions.hex_65.hex_98.Def_Formalism_LocalToGlobal_HermitianColumns_SymAll
import Definitions.hex_d8.hex_bc.Def_Formalism_LocalToGlobal_HermitianColumns_BaseModelLevelEq
import Definitions.hex_b0.hex_ea.Def_Formalism_LocalToGlobal_HermitianColumns_FullSym
import Theorems.hex_b4.hex_f7.Thm_Formalism_L2_Herm_piGLevelS

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.Herm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.Herm
namespace JoinTiedS
theorem _root_.solution {D : D7} {X : FullTiedS D} {lev : LevelData D} {eX : ErrX D} {Gt : GatTies D}
    (J : JoinTiedS X lev eX Gt) : PiGLevel D lev eX := by
  obtain ⟨rfl, rfl, _⟩ := J
  exact piGLevelS X
end JoinTiedS
end Formalism.L2.Herm
