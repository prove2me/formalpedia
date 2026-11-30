-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.RowTiePKeyEig.MT.sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T05:47:02.425716+00:00
-- url     : https://prove2.me/submissions/bb487d97-e576-4779-8dec-0ddaea169d1e

import Definitions.hex_aa.hex_98.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyDef
import Definitions.hex_34.hex_e7.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGmExLem
import Definitions.hex_55.hex_a2.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyEigA
import Theorems.hex_6c.hex_37.Thm_Formalism_BaseCaseIdentities_OrdGE_sub
import Theorems.hex_37.hex_4a.Thm_Formalism_L2_FormalSeriesBounds_RowTiePE0_TendsS_sub
import Theorems.hex_49.hex_85.Thm_Formalism_L2_FormalSeriesBounds_RowTiePE0_Tends_sub
import Theorems.hex_65.hex_f0.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_sub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.RowTiePKeyEig
open RowTiePE0 RowTiePKey RowTiePProj
variable {C : Type} [Field C] {V : VF C} {n : ℕ}
variable {A A' : ℕ → Matrix (Fin n) (Fin n) C} {B B' : Matrix (Fin n) (Fin n) C}
namespace Formalism.L2.FormalSeriesBounds.RowTiePKeyEig
namespace MT
theorem _root_.solution (h : MT V A B) (h' : MT V A' B') : MT V (fun k => A k - A' k) (B - B') :=
  fun i j => (h i j).sub (h' i j)
end MT
end Formalism.L2.FormalSeriesBounds.RowTiePKeyEig
