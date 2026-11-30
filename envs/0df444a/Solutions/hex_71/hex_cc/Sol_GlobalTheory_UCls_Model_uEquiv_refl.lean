-- Prove2me | solution 1 for GlobalTheory.UCls.Model.uEquiv_refl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T18:22:04.90728+00:00
-- url     : https://prove2.me/submissions/2fe518ec-0f56-45a5-a40b-d7dbe2bad2d0

import Mathlib
import Definitions.hex_26.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKMOne
import Definitions.hex_94.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorusNoLeClassNoRankOne
import Theorems.hex_e0.hex_8c.Thm_GlobalTheory_UCls_Model_ratM_one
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
theorem _root_.solution (g : Matrix (Fin n) (Fin n) (RA F E)) : UEquiv c G L M g g :=
  ⟨1, by rw [ratM_one]; exact (isKM_one c G L M).1, 1, isKM_one c G L M, by rw [ratM_one]; simp⟩
end GlobalTheory.UCls.Model
