-- Prove2me | solution 1 for GlobalTheory.UCls.Model.isKM_of_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T02:21:15.65023+00:00
-- url     : https://prove2.me/submissions/e54209d7-6bea-4c8c-99bf-5fd77e4aaafe

import Mathlib
import Definitions.hex_26.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKMOne
import Definitions.hex_94.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorusNoLeClassNoRankOne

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
theorem _root_.solution {M' : ℕ} (h : M ∣ M') {k : Matrix (Fin n) (Fin n) (RA F E)} (hk : IsKM c G L M' k) :
    IsKM c G L M k := by
  obtain ⟨d, rfl⟩ := h
  refine ⟨hk.1, fun x hx => ?_, hk.2.2⟩
  obtain ⟨y, hy, e⟩ := hk.2.1 x hx
  exact ⟨d • y, nsmul_mem hy d, by rw [e, mul_smul]⟩
end GlobalTheory.UCls.Model
