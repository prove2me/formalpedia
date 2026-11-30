-- Prove2me | solution 1 for GlobalTheory.UCls.isKM_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T03:51:58.963066+00:00
-- url     : https://prove2.me/submissions/29f54179-246c-4cf5-ab40-83a9f177368a

import Mathlib
import Definitions.hex_12.hex_99.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_Hat1
import Definitions.hex_26.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKMOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UCls
open NumberField IsDedekindDomain Matrix GlobalTheory.AdLat
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] {n : ℕ}
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] {n : ℕ}
namespace GlobalTheory.UCls
namespace _root_.GlobalTheory.UCls
theorem _root_.solution (c : E ≃ₐ[F] E) (G : Matrix (Fin n) (Fin n) E)
    (L : Set (Fin n → E)) (M : ℕ) :
    _root_.GlobalTheory.UCls.IsKM c G L M 1 := by
  refine ⟨⟨by simp, fun x y => by simp only [one_mulVec]⟩, fun x _ => ⟨0, ?_, ?_⟩,
    fun x hx => ⟨x, hx, one_mulVec x⟩⟩
  · exact (_root_.GlobalTheory.AdLat.hat F L).zero_mem
  · simp
end _root_.GlobalTheory.UCls
end GlobalTheory.UCls
