-- Prove2me | solution 1 for UnitaryProducts.endpoint_complement_separation
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:23:44.293526+00:00
-- url     : https://prove2.me/submissions/3d4480b6-dca7-461d-b3dc-6950ee15b4bb

module
public import Definitions.hex_63.hex_64.Def_UnitaryProducts_Spectral_ProjectionGeometry
public import Definitions.hex_40.hex_43.Def_UnitaryProducts_Spectral_Weyl
public import Definitions.hex_65.hex_f8.Def_UnitaryProducts_Comparison_EndpointGap
public import Theorems.hex_fe.hex_73.Thm_UnitaryProducts_hasGap_of_norm_sub_le


set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator
open Finset
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts
theorem _root_.solution {A D : 𝕄}
    (hA : A.IsHermitian) (hD : D.IsHermitian) {m r γ : ℝ}
    (hg : HasGap hA m r γ) (hsmall : ‖A - D‖ < γ / 2)
    (i : Fin d) (hi : i ∈ endpointComplement hD m r γ) :
    r + (γ - ‖A-D‖) ≤ |hD.eigenvalues i-m| := by
  have hout : r+γ/2 < |hD.eigenvalues i-m| := (Finset.mem_filter.mp hi).2
  rcases hasGap_of_norm_sub_le hA hD hg (le_refl ‖A-D‖) i with hin | hex <;> linarith
end UnitaryProducts
