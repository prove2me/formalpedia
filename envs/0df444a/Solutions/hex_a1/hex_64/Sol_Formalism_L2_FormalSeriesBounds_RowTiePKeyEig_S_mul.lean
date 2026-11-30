-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.RowTiePKeyEig.S_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:22:26.795405+00:00
-- url     : https://prove2.me/submissions/1a64ee66-5af8-4cb8-9861-1d711d43a3aa

import Definitions.hex_aa.hex_98.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyDef
import Definitions.hex_34.hex_e7.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGmExLem
import Definitions.hex_55.hex_a2.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyEigA
import Theorems.hex_ba.hex_c4.Thm_Formalism_L2_FormalSeriesBounds_RowTiePKeyEig_P_comm
import Theorems.hex_d4.hex_d8.Thm_Formalism_L2_FormalSeriesBounds_RowTiePKeyEig_P_idem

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
variable {C : Type} [Field C] {V : VF C} {O : Type} [CommRing O] {n d : ℕ} (K : KeyData C V O n d)
namespace Formalism.L2.FormalSeriesBounds.RowTiePKeyEig
theorem _root_.solution (x y : O) : K.P * K.ρ x * (K.P * K.ρ y) = K.P * K.ρ (x * y) := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (K.ρ x), ← P_comm K x, Matrix.mul_assoc K.P (K.ρ x),
    ← Matrix.mul_assoc K.P K.P, P_idem K, ← map_mul]
end Formalism.L2.FormalSeriesBounds.RowTiePKeyEig
