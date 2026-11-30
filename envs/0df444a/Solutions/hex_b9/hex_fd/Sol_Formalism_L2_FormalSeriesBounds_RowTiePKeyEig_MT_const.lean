-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.RowTiePKeyEig.MT.const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T05:45:18.143477+00:00
-- url     : https://prove2.me/submissions/c18a786d-2116-4e46-be38-e4ab4b2e6cb3

import Definitions.hex_aa.hex_98.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyDef
import Definitions.hex_34.hex_e7.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGmExLem
import Definitions.hex_55.hex_a2.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyEigA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open scoped BigOperators
open Classical
namespace Formalism.L2.FormalSeriesBounds
namespace RowTiePKeyEig
open RowTiePE0 RowTiePKey RowTiePProj
section Lim
variable {C : Type} [Field C] {V : VF C} {n : ℕ}
private theorem tends_const' (x : C) : Tends V (fun _ => x) x := fun w => ⟨0, fun n _ => by
  show ((w : ℝ) : WithTop ℝ) ≤ V.v (x - x)
  rw [sub_self, AddValuation.map_zero]
  exact le_top⟩
variable {A A' : ℕ → Matrix (Fin n) (Fin n) C} {B B' : Matrix (Fin n) (Fin n) C}
end Lim
section Key
variable {C : Type} [Field C] {V : VF C} {O : Type} [CommRing O] {n d : ℕ} (K : KeyData C V O n d)
end Key
end RowTiePKeyEig
end Formalism.L2.FormalSeriesBounds
end
end

set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.RowTiePKeyEig
open RowTiePE0 RowTiePKey RowTiePProj
variable {C : Type} [Field C] {V : VF C} {n : ℕ}
namespace Formalism.L2.FormalSeriesBounds.RowTiePKeyEig
namespace MT
theorem _root_.solution (B : Matrix (Fin n) (Fin n) C) : MT V (fun _ => B) B :=
  fun i j => tends_const' _
end MT
end Formalism.L2.FormalSeriesBounds.RowTiePKeyEig
