-- Prove2me | solution 1 for GlobalTheory.LKTrip.hermStar_mul_eq_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:10:38.775806+00:00
-- url     : https://prove2.me/submissions/0a1bd1f1-0cba-4f49-826f-109cc4e24293

import Mathlib
import Definitions.hex_64.hex_99.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCyclotomicExtensionQI
import Theorems.hex_5a.hex_6d.Thm_GlobalTheory_LKTrip_mul_eq_smul_one_comm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix IsDedekindDomain
open scoped TensorProduct RestrictedProduct
open GlobalTheory GlobalTheory.LKTrip
attribute [instance] HTGroup.fieldF HTGroup.numF HTGroup.cmF HTGroup.ringC HTGroup.algC HTGroup.algQC
  HTGroup.towerC HTGroup.finC HTGroup.centralC HTGroup.simpleC
variable {F : Type} [Field F] [NumberField F] [IsCMField F] {n : ℕ}
namespace GlobalTheory.LKTrip
theorem _root_.solution {H : Matrix (Fin n) (Fin n) F}
    (hH : (H.map (IsCMField.complexConj F : F →+* F))ᵀ = H) (hdet : H.det ≠ 0) {c : F} (hc : c ≠ 0)
    (g : Matrix (Fin n) (Fin n) F) :
    g * (hermStar H hdet g).unop = c • 1 ↔ gᵀ * H * g.map (IsCMField.complexConj F : F →+* F) = c • H := by
  have hT : H.map (IsCMField.complexConj F : F →+* F) = Hᵀ := by
    rw [← Matrix.transpose_transpose (H.map _), hH]
  have hu : IsUnit (H.map (IsCMField.complexConj F : F →+* F)).det := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact (map_ne_zero _).2 hdet |>.isUnit
  have e : ∀ M : Matrix (Fin n) (Fin n) F, (H.map (IsCMField.complexConj F : F →+* F))⁻¹ * M = c • 1 ↔
      M = c • H.map (IsCMField.complexConj F : F →+* F) := fun M =>
    ⟨fun h => by rw [← Matrix.mul_nonsing_inv_cancel_left _ M hu, h, Matrix.mul_smul, Matrix.mul_one],
     fun h => by rw [h, Matrix.mul_smul, Matrix.nonsing_inv_mul _ hu]⟩
  rw [hermStar_apply, mul_eq_smul_one_comm hc, Matrix.mul_assoc, Matrix.mul_assoc, e, hT]
  constructor
  · intro h
    have := congrArg Matrix.transpose h
    simpa [Matrix.transpose_mul, Matrix.mul_assoc] using this
  · intro h
    have := congrArg Matrix.transpose h
    simpa [Matrix.transpose_mul, Matrix.mul_assoc] using this
end GlobalTheory.LKTrip
