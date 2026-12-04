-- Prove2me | solution 1 for UpperTheory.V.Loc.exists_emb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:32:44.854459+00:00
-- url     : https://prove2.me/submissions/bd37344b-f83a-4d9f-bcd6-6377dd746ef6

import Definitions.hex_29.hex_cc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_LocalPublishedTheorems
import Definitions.hex_99.hex_db.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_BlochKatoSelmerVanishes
import Definitions.hex_47.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IotaSpec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.Loc
open Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {Ω : Type} [Field Ω] [CharZero Ω] {v : ℕ} [Fact v.Prime]
variable [IsAlgClosure ℚ Ω]
namespace UpperTheory.V.Loc
theorem _root_.solution : Nonempty (Ω →+* Om v) := ⟨(IsAlgClosed.lift (R := ℚ) (S := Ω) (M := Om v)).toRingHom⟩
end UpperTheory.V.Loc
