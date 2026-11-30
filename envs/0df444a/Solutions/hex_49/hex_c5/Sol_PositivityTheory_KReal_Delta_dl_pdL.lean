-- Prove2me | solution 1 for PositivityTheory.KReal.Delta.dl_pdL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T07:11:11.513049+00:00
-- url     : https://prove2.me/submissions/d5091328-ff22-4183-82e3-27311cdc8dcd

import Definitions.hex_d0.hex_af.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreDefs
import Definitions.hex_99.hex_52.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreDelta
import Theorems.hex_19.hex_4a.Thm_PositivityTheory_KReal_Delta_derL
import Theorems.hex_65.hex_ca.Thm_PositivityTheory_KReal_Delta_dl_XL
import Theorems.hex_58.hex_e8.Thm_PositivityTheory_KReal_Delta_dl_XR
import Theorems.hex_3c.hex_e1.Thm_PositivityTheory_KReal_Delta_dl_C
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open ReciprocityTheory.ThetaSummability.Real ReciprocityTheory.ChartRestriction.G.ThK.Real FockH1Action MvPolynomial Matrix
open scoped InnerProductSpace TensorProduct
namespace PositivityTheory.KReal
namespace Delta
section Gen
variable {A B : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
end Gen
variable {p q r s : ℕ}
private theorem dl_pderiv_inl_X_eq_rTensor (a : Ix p q) (k : Fin r) (i : Ln p q r s) :
    dl p q r s (pderiv (a, Sum.inl k) (X i)) =
      (pderiv ((a, Sum.inl k) : Ln p q r 0)).toLinearMap.rTensor _ (dl p q r s (X i)) := by
  obtain ⟨b, m | m⟩ := i
  · rw [dl_XL, LinearMap.rTensor_tmul]
    by_cases h : b = a ∧ m = k
    · obtain ⟨rfl, rfl⟩ := h
      simp [Algebra.TensorProduct.one_def]
    · have h1 : ((b, Sum.inl m) : Ln p q r s) ≠ (a, Sum.inl k) := by simpa using h
      have h2 : ((b, Sum.inl m) : Ln p q r 0) ≠ (a, Sum.inl k) := by simpa using h
      simp [pderiv_X, Pi.single_apply, h1, h2]
  · rw [dl_XR, LinearMap.rTensor_tmul]
    simp [pderiv_X, Pi.single_apply]
section Form
variable (b : Pol p q r 0 →ₗ[ℂ] Pol p q 0 s →ₗ[ℂ] ℂ)
end Form
end Delta
end PositivityTheory.KReal
end
end

set_option autoImplicit false
noncomputable section
open ReciprocityTheory.ThetaSummability.Real ReciprocityTheory.ChartRestriction.G.ThK.Real FockH1Action MvPolynomial Matrix
open scoped InnerProductSpace TensorProduct
open PositivityTheory PositivityTheory.KReal
open PositivityTheory.KReal.Delta
variable {p q r s : ℕ}
namespace PositivityTheory.KReal.Delta
theorem _root_.solution (a : Ix p q) (k : Fin r) (f : Pol p q r s) :
    dl p q r s (pderiv (a, Sum.inl k) f) =
      (pderiv ((a, Sum.inl k) : Ln p q r 0)).toLinearMap.rTensor _ (dl p q r s f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [dl_C]
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f i hf =>
    have h1 : pderiv (a, Sum.inl k) (f * X i) =
        pderiv (a, Sum.inl k) f * X i + f * pderiv (a, Sum.inl k) (X i) := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      ring
    simp only [h1, map_add, map_mul, hf, dl_pderiv_inl_X_eq_rTensor]
    obtain ⟨b, m | m⟩ := i
    · rw [dl_XL, derL, LinearMap.rTensor_tmul]
      rfl
    · rw [dl_XR, derL, LinearMap.rTensor_tmul]
      rfl
end PositivityTheory.KReal.Delta
