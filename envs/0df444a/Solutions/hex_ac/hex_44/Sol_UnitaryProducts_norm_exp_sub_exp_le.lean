-- Prove2me | solution 1 for UnitaryProducts.norm_exp_sub_exp_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:16:57.563078+00:00
-- url     : https://prove2.me/submissions/3d58e956-0bf6-4ab2-9e8a-b8d4dbc1f9ec

module
public import Definitions.hex_73.hex_71.Def_UnitaryProducts_Evolution_Simulation
public import Definitions.hex_95.hex_c1.Def_UnitaryProducts_Evolution_Exponential
public import Theorems.hex_39.hex_09.Thm_UnitaryProducts_norm_exp_smul_le

set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator
open NormedSpace Set Finset Matrix
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts
theorem _root_.solution (A B : 𝕄) :
    ‖exp A - exp B‖ ≤ ‖A - B‖ * Real.exp (max ‖A‖ ‖B‖) := by
  set φ : ℝ → 𝕄 := fun v ↦ exp (v • A) * exp ((1 - v) • B)
  have hderiv : ∀ v ∈ Icc (0 : ℝ) 1, HasDerivWithinAt φ
      (exp (v • A) * (A - B) * exp ((1 - v) • B)) (Icc 0 1) v := by
    intro v _
    have hB : HasDerivAt (fun v : ℝ ↦ exp ((1 - v) • B)) (-(B * exp ((1 - v) • B))) v := by
      simpa [Function.comp_def] using
        (hasDerivAt_exp_smul_const' (𝕂 := ℝ) B (1 - v)).scomp v ((hasDerivAt_id v).const_sub 1)
    have hder : A * exp (v • A) * exp ((1 - v) • B) + exp (v • A) * -(B * exp ((1 - v) • B)) =
        exp (v • A) * (A - B) * exp ((1 - v) • B) := by
      rw [((Commute.refl A).smul_right v).exp_right.eq]
      noncomm_ring
    rw [← hder]
    exact ((hasDerivAt_exp_smul_const' (𝕂 := ℝ) A v).mul hB).hasDerivWithinAt
  have hbound : ∀ v ∈ Ico (0 : ℝ) 1, ‖exp (v • A) * (A - B) * exp ((1 - v) • B)‖
      ≤ ‖A - B‖ * Real.exp (max ‖A‖ ‖B‖) := by
    intro v hv
    have h1 := norm_exp_smul_le A hv.1
    have h2 := norm_exp_smul_le B (by linarith [hv.2] : 0 ≤ 1 - v)
    have hexp : Real.exp (v * ‖A‖) * Real.exp ((1 - v) * ‖B‖) ≤ Real.exp (max ‖A‖ ‖B‖) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      linarith [mul_le_mul_of_nonneg_left (le_max_left ‖A‖ ‖B‖) hv.1,
        mul_le_mul_of_nonneg_left (le_max_right ‖A‖ ‖B‖) (sub_nonneg.mpr hv.2.le)]
    calc _ ≤ Real.exp (v * ‖A‖) * ‖A - B‖ * Real.exp ((1 - v) * ‖B‖) :=
          norm_mul_le_of_le (norm_mul_le_of_le h1 le_rfl) h2
      _ = ‖A - B‖ * (Real.exp (v * ‖A‖) * Real.exp ((1 - v) * ‖B‖)) := by ring
      _ ≤ _ := by gcongr
  simpa [φ] using norm_image_sub_le_of_norm_deriv_le_segment' hderiv hbound 1 ⟨zero_le_one, le_rfl⟩
end UnitaryProducts
