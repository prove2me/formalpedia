-- Prove2me | solution 1 for UnitaryProducts.norm_compression_sub_comm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:12:28.286802+00:00
-- url     : https://prove2.me/submissions/ecd11809-f129-4b2a-a792-3a7a61dc81df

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
theorem _root_.solution (Q X Y P : 𝕄) : ‖Q * (X - Y) * P‖ = ‖Q * (Y - X) * P‖ := by
  rw [← norm_neg]; congr 1; noncomm_ring
end UnitaryProducts
