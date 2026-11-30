-- Prove2me | solution 1 for PolyaBridge.SpectralMinmax.lower_rayleigh_of_orthogonality
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:36:45.776562+00:00
-- url     : https://prove2.me/submissions/5520a5f8-e89d-4308-9b7b-e6cec78c726b

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_4c.hex_54.Thm_PolyaBridge_CoerciveForm_solution_form
public import Theorems.hex_05.hex_c9.Thm_PolyaBridge_CoerciveForm_formInverse_inner
public import Theorems.hex_c9.hex_23.Thm_PolyaBridge_CoerciveForm_form_self_nonneg
public import Theorems.hex_64.hex_8d.Thm_PolyaBridge_SpectralMinmax_form_cauchy_schwarz

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
noncomputable section
open scoped Topology
noncomputable section
noncomputable section
noncomputable section
open PolyaBridge PolyaBridge.SpectralMinmax
open Set
open scoped InnerProductSpace
variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
namespace PolyaBridge.SpectralMinmax
theorem _root_.solution (J : V →L[ℝ] H)
    (hJ : Function.Injective J) (B : V →L[ℝ] V →L[ℝ] ℝ)
    (hB : IsCoercive B) (hSym : ∀ u v, B u v = B v u)
    {j : ℕ} (hj : 0 < j)
    (f : CompactSpectral.PositiveEigenFamily (CoerciveForm.formInverse J B hB) j)
    {u : V} (hu : u ≠ 0)
    (hOrth : ∀ l < j - 1, ⟪f.vectors l, J u⟫_ℝ = 0) :
    ENNReal.ofReal (1 / f.values (j - 1)) ≤ CoreMinmax.formRayleigh B J u := by
  have hJu : J u ≠ 0 := by
    intro h
    exact hu (hJ (by simpa using h))
  have hMassPos : 0 < ‖J u‖ ^ 2 := by positivity
  have hMuPos : 0 < f.values (j - 1) := f.positive (j - 1) (by omega)
  let v : V := CoerciveForm.solution J B hB (J u)
  have hvu : B v u = ‖J u‖ ^ 2 := by
    rw [CoerciveForm.solution_form, real_inner_self_eq_norm_sq]
  have hvv : B v v = ⟪CoerciveForm.formInverse J B hB (J u), J u⟫_ℝ :=
    (CoerciveForm.formInverse_inner J B hB (J u) (J u)).symm
  have hCS := form_cauchy_schwarz B hB hSym v u
  rw [hvu, hvv] at hCS
  have hUpper := f.maximal (j - 1) (by omega) (J u) hOrth
  have hEnergyNonneg : 0 ≤ B u u := CoerciveForm.form_self_nonneg B hB u
  have hScaled := hCS.trans (mul_le_mul_of_nonneg_right hUpper hEnergyNonneg)
  have hScaled' : ‖J u‖ ^ 2 * ‖J u‖ ^ 2 ≤
      ‖J u‖ ^ 2 * (f.values (j - 1) * B u u) := by
    simpa only [pow_two, mul_assoc, mul_left_comm] using hScaled
  have hMassBound : ‖J u‖ ^ 2 ≤ f.values (j - 1) * B u u :=
    (mul_le_mul_iff_right₀ hMassPos).mp hScaled'
  have hEnergyBound : (1 / f.values (j - 1)) * ‖J u‖ ^ 2 ≤ B u u := by
    rw [one_div]
    exact (inv_mul_le_iff₀ hMuPos).mpr hMassBound
  have hMass0 : ENNReal.ofReal (‖J u‖ ^ 2) ≠ 0 :=
    ne_of_gt (ENNReal.ofReal_pos.mpr hMassPos)
  unfold CoreMinmax.formRayleigh
  apply (ENNReal.le_div_iff_mul_le (Or.inl hMass0) (Or.inl ENNReal.ofReal_ne_top)).mpr
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 / f.values (j - 1))]
  exact ENNReal.ofReal_le_ofReal hEnergyBound
end PolyaBridge.SpectralMinmax
