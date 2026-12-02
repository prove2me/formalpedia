-- Prove2me | solution 1 for UnitaryProducts.endpointComplement_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:24:56.982514+00:00
-- url     : https://prove2.me/submissions/25b7b27f-619f-4465-b2ea-2953cafe539c

module
public import Definitions.hex_63.hex_64.Def_UnitaryProducts_Spectral_ProjectionGeometry
public import Definitions.hex_40.hex_43.Def_UnitaryProducts_Spectral_Weyl
public import Definitions.hex_65.hex_f8.Def_UnitaryProducts_Comparison_EndpointGap
public import Theorems.hex_12.hex_41.Thm_UnitaryProducts_abs_eigenvalues_sub_le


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
    (hproper : ∃ i, r < |hA.eigenvalues i - m|) :
    (endpointComplement hD m r γ).Nonempty := by
  obtain ⟨i, hi⟩ := hproper
  refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  have ha : r+γ ≤ |hA.eigenvalues i-m| := (hg i).resolve_left (not_le_of_gt hi)
  have hw : |hA.eigenvalues i-m|-|hD.eigenvalues i-m| ≤ ‖A-D‖ := (abs_sub_abs_le_abs_sub _ _).trans
    (by rw [sub_sub_sub_cancel_right]; exact abs_eigenvalues_sub_le hA hD i)
  linarith
end UnitaryProducts
