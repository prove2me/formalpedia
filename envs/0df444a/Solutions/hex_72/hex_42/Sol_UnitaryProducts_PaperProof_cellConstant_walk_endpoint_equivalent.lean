-- Prove2me | solution 1 for UnitaryProducts.PaperProof.cellConstant_walk_endpoint_equivalent
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:33:25.156507+00:00
-- url     : https://prove2.me/submissions/b7f9312c-6304-4db3-856b-3ce1cc86f355

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_5d.hex_ce.Def_UnitaryProducts_PaperProof_UnifiedProducts
public import Definitions.hex_d7.hex_0a.Def_UnitaryProducts_Spectral_TrackedCircularBand
public import Definitions.hex_a9.hex_8c.Def_UnitaryProducts_PaperProof_CorProducts
public import Theorems.hex_5a.hex_5d.Thm_UnitaryProducts_PaperProof_free_arc_sine_equivalent
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
public import Theorems.hex_c5.hex_7d.Thm_UnitaryProducts_walkLogSlope_closed
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open Real Complex Set Filter MeasureTheory
open UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.Paper.UnitStepsProse
open scoped Topology Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution :
    Asymptotics.IsEquivalent (𝓝[>] 0)
      (fun θ ↦ cellConstant (2 * π - θ) * walkLogSlope (2 * π - θ))
      (fun θ ↦ 1 / θ ^ 2) := by
  have hid : Tendsto (fun θ : ℝ ↦ θ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hev : ∀ᶠ θ in 𝓝[>] (0 : ℝ), θ ∈ Ioo 0 π := Ioo_mem_nhdsGT pi_pos
  obtain ⟨hreflect, hsine⟩ := free_arc_sine_equivalent
  have hsin_ne : ∀ᶠ θ in 𝓝[>] (0 : ℝ), Real.sin (θ / 2) ≠ 0 := by
    filter_upwards [hev] with θ hθ
    exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1])
      (by linarith [hθ.2, pi_pos])).ne'
  have hratio := (Asymptotics.isEquivalent_iff_tendsto_one hsin_ne).mp hsine.symm
  have hscaled : Tendsto (fun θ : ℝ ↦ θ / Real.sin (θ / 2))
      (𝓝[>] 0) (𝓝 2) := by
    have hh := hratio.const_mul 2
    norm_num only [mul_one] at hh
    apply hh.congr'
    filter_upwards [] with θ
    simp only [Pi.div_apply]
    ring
  have hwidth : Tendsto (fun θ : ℝ ↦ 2 * π - θ) (𝓝[>] 0) (𝓝 (2 * π)) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hid
  have hmain := ((hscaled.pow 2).div_const 4).sub
    ((hscaled.mul hid).div (hwidth.const_mul 2) (by positivity : 2 * (2 * π) ≠ 0))
  have hlimit : Tendsto
      (fun θ ↦ (cellConstant (2 * π - θ) * walkLogSlope (2 * π - θ)) * θ ^ 2)
      (𝓝[>] 0) (𝓝 1) := by
    norm_num at hmain
    apply hmain.congr'
    filter_upwards [hev] with θ hθ
    have hw0 : 0 ≤ 2 * π - θ := by linarith [hθ.2, pi_pos]
    have hw : 2 * π - θ < 2 * π := by linarith [hθ.1]
    have hwn : 2 * π - θ ≠ 0 := by linarith [hθ.2, pi_pos]
    have hsn : Real.sin (θ / 2) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1])
        (by linarith [hθ.2, pi_pos])).ne'
    rw [cellConstant, if_neg hwn, ← walkLogSlope_closed hw0 hw, if_neg hwn, hreflect]
    field_simp
    ring
  apply Asymptotics.isEquivalent_of_tendsto_one
  simpa only [Pi.div_def, div_div_eq_mul_div, div_one] using hlimit
end UnitaryProducts.PaperProof
