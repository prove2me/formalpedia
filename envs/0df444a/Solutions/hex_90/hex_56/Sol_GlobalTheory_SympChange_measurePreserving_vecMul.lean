-- Prove2me | solution 1 for GlobalTheory.SympChange.measurePreserving_vecMul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T17:53:52.813831+00:00
-- url     : https://prove2.me/submissions/2d64c839-1bc8-4739-a45d-0a850e8f30c3

import Mathlib
import Definitions.hex_eb.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapApply
import Definitions.hex_1e.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralSymplecticPreimageEq
import Theorems.hex_7d.hex_24.Thm_GlobalTheory_SympChange_det_sq_eq_one
import Theorems.hex_c2.hex_f4.Thm_P2M_GlobalTheory_SympChange_vecMulLinear_eq_toLin__868cdb37a256

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped ContDiff
open GlobalTheory GlobalTheory.SympChange
namespace GlobalTheory.SympChange
theorem _root_.solution {g : ℕ} (γ : Sp g) :
    MeasurePreserving (fun x : Fl g => x ᵥ* γ.mat) volume volume := by
  have hd : (LinearMap.toMatrix' (Matrix.vecMulLinear γ.mat)).det ^ 2 = 1 := by
    rw [vecMulLinear_eq_toLin', LinearMap.toMatrix'_toLin', Matrix.det_transpose]
    exact det_sq_eq_one γ
  have hdet : LinearMap.det (Matrix.vecMulLinear γ.mat) ^ 2 = 1 := by
    rw [← LinearMap.det_toMatrix']; exact hd
  have hne : LinearMap.det (Matrix.vecMulLinear γ.mat) ≠ 0 := by
    intro h0; rw [h0] at hdet; simp at hdet
  have habs : |(LinearMap.det (Matrix.vecMulLinear γ.mat))⁻¹| = 1 := by
    rw [abs_inv]
    have : |LinearMap.det (Matrix.vecMulLinear γ.mat)| = 1 := by
      have := sq_abs (LinearMap.det (Matrix.vecMulLinear γ.mat))
      rw [hdet] at this
      have h0 : 0 ≤ |LinearMap.det (Matrix.vecMulLinear γ.mat)| := abs_nonneg _
      nlinarith [sq_nonneg (|LinearMap.det (Matrix.vecMulLinear γ.mat)| - 1)]
    rw [this, inv_one]
  refine ⟨(Matrix.vecMulLinear γ.mat).continuous_of_finiteDimensional.measurable, ?_⟩
  have := Real.map_linearMap_volume_pi_eq_smul_volume_pi hne
  rw [habs, ENNReal.ofReal_one, one_smul] at this
  exact this
end GlobalTheory.SympChange
