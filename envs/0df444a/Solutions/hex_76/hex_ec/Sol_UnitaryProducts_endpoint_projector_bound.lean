-- Prove2me | solution 1 for UnitaryProducts.endpoint_projector_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:25:01.059153+00:00
-- url     : https://prove2.me/submissions/3d80b465-b190-4797-ad19-a71a528ed3c4

module
public import Definitions.hex_63.hex_64.Def_UnitaryProducts_Spectral_ProjectionGeometry
public import Definitions.hex_40.hex_43.Def_UnitaryProducts_Spectral_Weyl
public import Definitions.hex_65.hex_f8.Def_UnitaryProducts_Comparison_EndpointGap
public import Theorems.hex_78.hex_35.Thm_UnitaryProducts_endpoint_complement_separation
public import Theorems.hex_59.hex_05.Thm_UnitaryProducts_isStarProjection_specProj
public import Theorems.hex_1d.hex_a5.Thm_UnitaryProducts_norm_leak_le_norm
public import Theorems.hex_50.hex_eb.Thm_UnitaryProducts_norm_one_sub_specProj_mul_specProj_le
public import Theorems.hex_48.hex_a9.Thm_UnitaryProducts_norm_specProj_sub_le_widened
public import Theorems.hex_eb.hex_de.Thm_UnitaryProducts_norm_sub_le_directed_of_lt_one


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
    (hr : 0 ≤ r) (hg : HasGap hA m r γ)
    (hsmall : ‖A - D‖ < γ / 2) (hne : (endpointComplement hD m r γ).Nonempty) :
    let δ := endpointSeparation hD m r γ hne
    (1-‖A-D‖/γ)*γ ≤ δ ∧ γ/2 < δ ∧
      ‖windowProj m r A-windowProj m (r+γ/2) D‖ ≤ ‖A-D‖/δ := by
  have hγ : 0 < γ := by linarith [norm_nonneg (A - D)]
  dsimp only
  let δ := endpointSeparation hD m r γ hne
  have hrel : γ-‖A-D‖ ≤ δ := Finset.le_inf' hne _ fun i hi ↦ by
    linarith [endpoint_complement_separation hA hD hg hsmall i hi]
  have hδ : 0 < δ := (half_pos hγ).trans (by linarith)
  have hclose : ‖windowProj m r A-windowProj m (r+γ/2) D‖ < 1 := by
    simp only [windowProj, dif_pos hA, dif_pos hD]
    exact (norm_specProj_sub_le_widened hA hD hr hγ hg).trans_lt ((div_lt_iff₀ hγ).mpr (by
      linarith))
  have hdir : ‖(1-windowProj m (r+γ/2) D)*windowProj m r A‖ ≤ ‖A-D‖/δ := by
    simp only [windowProj, dif_pos hA, dif_pos hD]
    refine (norm_one_sub_specProj_mul_specProj_le hA hD hr hδ
      (fun i hi ↦ hi) (fun i hi ↦ ?_)).trans
      (div_le_div_of_nonneg_right (norm_leak_le_norm
        (isStarProjection_specProj hA _) (isStarProjection_specProj hD _) _) hδ.le)
    have hi' : i ∈ endpointComplement hD m r γ :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_not_ge hi⟩
    have hb : δ ≤ |hD.eigenvalues i-m|-r := Finset.inf'_le (fun j ↦ |hD.eigenvalues j-m|-r) hi'
    linarith
  refine ⟨?_, by linarith, ?_⟩
  · convert hrel using 1; field_simp
  · exact (norm_sub_le_directed_of_lt_one
      (by unfold windowProj; rw [dif_pos hA]; exact isStarProjection_specProj hA _)
      (by unfold windowProj; rw [dif_pos hD]; exact isStarProjection_specProj hD _) hclose).trans
        hdir
end UnitaryProducts
