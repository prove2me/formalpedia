-- Prove2me | solution 1 for UnitaryProducts.spectrum_evol_image
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:24:10.876381+00:00
-- url     : https://prove2.me/submissions/424dd3ca-e9a3-45c1-8dcd-d98b8aa6a2b9

module
public import Definitions.hex_2b.hex_e1.Def_UnitaryProducts_Walks_LogarithmBranch
public import Definitions.hex_d7.hex_0a.Def_UnitaryProducts_Spectral_TrackedCircularBand

set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Pointwise
open Complex Set Real NormedSpace Filter
noncomputable section
open UnitaryProducts
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts
theorem _root_.solution {A : 𝕄} (hA : A.IsHermitian) :
    spectrum ℂ (evol A 1) = (fun θ : ℝ ↦ Complex.exp (-I*(θ:ℂ))) '' spectrum ℝ A := by
  have hsa := Matrix.isHermitian_iff_isSelfAdjoint.mp hA
  have hn : IsStarNormal A := hsa.isStarNormal
  have he : evol A 1 = cfc (fun z : ℂ ↦ Complex.exp (-I*z)) A := by
    have hh : cfc (fun z : ℂ ↦ Complex.exp (-I*z)) A =
        cfc Complex.exp (cfc (fun z : ℂ ↦ -I*z) A) :=
      cfc_comp (R := ℂ) Complex.exp (fun z : ℂ ↦ -I*z) A hn
        Complex.continuous_exp.continuousOn (continuousOn_const.mul continuousOn_id)
    rw [evol,one_smul,hh,cfc_const_mul_id (-I) A,CFC.complex_exp_eq_normedSpace_exp]
  rw [he, cfc_map_spectrum (fun z : ℂ ↦ Complex.exp (-I*z)) A hn
    (Complex.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn]
  rw [← hsa.spectrumRestricts.algebraMap_image,Set.image_image]
  rfl
end UnitaryProducts
