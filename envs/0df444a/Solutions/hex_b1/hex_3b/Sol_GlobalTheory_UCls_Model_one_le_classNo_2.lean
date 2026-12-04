-- Prove2me | solution 2 for GlobalTheory.UCls.Model.one_le_classNo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:59:54.633252+00:00
-- url     : https://prove2.me/submissions/1347f0f7-03ee-4cde-b406-e2b8a70e4a5a

import Mathlib
import Definitions.hex_26.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKMOne
import Definitions.hex_94.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorusNoLeClassNoRankOne
import Theorems.hex_9d.hex_05.Thm_GlobalTheory_UCls_isKM_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UCls GlobalTheory.UCls.Model
open NumberField IsDedekindDomain Matrix GlobalTheory.AdLat GlobalTheory.UCls
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] {n : ℕ}
variable (c : E ≃ₐ[F] E) (G : Matrix (Fin n) (Fin n) E) (L : Set (Fin n → E)) (M : ℕ)
namespace GlobalTheory.UCls.Model
theorem _root_.solution : 1 ≤ classNo c G L M := by
  unfold classNo
  haveI : Nonempty (Quot fun a b : {g // IsUA c G g} => UEquiv c G L M a.1 b.1) :=
    ⟨Quot.mk _ ⟨1, (isKM_one c G L M).1⟩⟩
  exact ENat.one_le_card_iff_nonempty _ |>.2 this
end GlobalTheory.UCls.Model
