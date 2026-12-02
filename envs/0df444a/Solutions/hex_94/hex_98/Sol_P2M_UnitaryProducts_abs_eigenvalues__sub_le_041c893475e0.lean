-- Prove2me | solution 1 for P2M_UnitaryProducts_abs_eigenvalues__sub_le_041c893475e0
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:21:01.457503+00:00
-- url     : https://prove2.me/submissions/69cb6eb2-0c30-487c-ab0d-1551e551e607

module
public import Definitions.hex_43.hex_71.Def_UnitaryProducts_Spectral_SinTheta
public import Definitions.hex_40.hex_43.Def_UnitaryProducts_Spectral_Weyl
public import Theorems.hex_84.hex_3c.Thm_P2M_UnitaryProducts_eigenvalues__sub_le_4729fbe85892

set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator InnerProductSpace
open Finset Matrix Module
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
local notation "𝒯" => Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)
local notation "𝔼" => EuclideanSpace ℂ (Fin d)
namespace UnitaryProducts
theorem _root_.solution {A B : 𝕄} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (k : Fin (Fintype.card (Fin d))) :
    |hA.eigenvalues₀ k - hB.eigenvalues₀ k| ≤ ‖A - B‖ :=
  abs_sub_le_iff.mpr ⟨eigenvalues₀_sub_le hA hB k,
    (eigenvalues₀_sub_le hB hA k).trans_eq (norm_sub_rev B A)⟩
end UnitaryProducts
