-- Prove2me | solution 1 for UnitaryProducts.norm_comp_sub_comm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:12:04.846968+00:00
-- url     : https://prove2.me/submissions/72a3f932-2b0d-40d6-aa59-1364dced7314

module
public import Definitions.hex_13.hex_5e.Def_UnitaryProducts_Approximation_Sparse
public import Definitions.hex_43.hex_71.Def_UnitaryProducts_Spectral_SinTheta

set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator InnerProductSpace
open NormedSpace Set Finset Matrix
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
local notation "𝒯" => Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)
open Classical
namespace UnitaryProducts
theorem _root_.solution (Q P T T' : (EuclideanSpace ℂ (Fin d)) →L[ℂ]
    (EuclideanSpace ℂ (Fin d))) :
    ‖Q.comp ((T' - T).comp P)‖ = ‖Q.comp ((T - T').comp P)‖ := by
  rw [← norm_neg]
  congr 1; exact ContinuousLinearMap.ext fun x ↦ by simp
end UnitaryProducts
