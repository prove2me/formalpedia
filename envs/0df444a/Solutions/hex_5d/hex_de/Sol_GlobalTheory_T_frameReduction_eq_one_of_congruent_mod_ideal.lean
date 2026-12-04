-- Prove2me | solution 1 for GlobalTheory.T.frameReduction_eq_one_of_congruent_mod_ideal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T15:31:14.755454+00:00
-- url     : https://prove2.me/submissions/d22dea6f-518a-4aa0-9d8b-d00279b75bb3

import Mathlib
import Definitions.hex_27.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameReductionEqOneOfCongruentModIdeal
import Mathlib
import Definitions.hex_b8.hex_eb.Def_Formalism_LocalToGlobal_Divisibility_DefGroup
import Definitions.hex_23.hex_b7.Def_Formalism_LocalToGlobal_HermitianColumns_InLocalDiscriminantKernel
import Definitions.hex_b2.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameReductionEqOneOfCongruentModIdealStatement
import Theorems.hex_16.hex_15.Thm_GlobalTheory_FrameCong_redFn_eq_one_of_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2 Formalism.L2.DIV
open scoped TensorProduct Matrix
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ} (β x : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) (Λ : Submodule (𝓞 E) (Fin n → E)), Formalism.L2.DIV.IsFrame β Λ → x ∈ Formalism.L2.DIV.St β → ∀ (I : Ideal (𝓞 E)), (∀ z ∈ Formalism.L2.Herm.hatL (F := F) Λ, (x : Matrix (Fin n) (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) *ᵥ z - z ∈ Formalism.L2.Herm.hatL (F := F) (I • Λ)) → ∀ (PP : Formalism.L2.DIV.Pl E), I ≤ PP.asIdeal → Formalism.L2.DIV.redFn β PP x = 1 := by
  first | exact @GlobalTheory.FrameCong.redFn_eq_one_of_congr | exact GlobalTheory.FrameCong.redFn_eq_one_of_congr | (intros; apply GlobalTheory.FrameCong.redFn_eq_one_of_congr <;> assumption)
end _root_.GlobalTheory.T
