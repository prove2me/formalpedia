-- Prove2me | solution 1 for UnitaryProducts.PaperProof.spectralWindowGap_eq_circularGap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T20:40:17.458984+00:00
-- url     : https://prove2.me/submissions/83769c53-8fb9-41ea-a251-581e7f34e824

module
public import Definitions.hex_78.hex_83.Def_UnitaryProducts_Paper_SpectralWindow
public import Definitions.hex_fc.hex_d3.Def_UnitaryProducts_Paper_FineStepBounds
public import Definitions.hex_29.hex_4d.Def_UnitaryProducts_PaperProof_WalkBandGap
public import Theorems.hex_21.hex_43.Thm_UnitaryProducts_PaperProof_angularDistance_eq_of_phase_eq
public import Theorems.hex_a3.hex_11.Thm_UnitaryProducts_Paper_angularDistance_eq_min
public import Theorems.hex_13.hex_05.Thm_UnitaryProducts_Paper_norm_of_mem_spectrum
public import Theorems.hex_78.hex_f3.Thm_UnitaryProducts_Paper_phase_inj
public import Theorems.hex_24.hex_31.Thm_UnitaryProducts_Paper_phase_of_unit
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open Complex Real Set
open UnitaryProducts UnitaryProducts.Paper
open scoped Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution {U : 𝕄} {α β : ℝ}
    (hU : star U * U = 1) (hαβ : α < β) (hβ2 : β < α + 2 * π)
    (hα : Complex.exp (-I * (α : ℂ)) ∉ spectrum ℂ U)
    (hβ : Complex.exp (-I * (β : ℂ)) ∉ spectrum ℂ U) :
    spectralWindowGap true U α β = circularGap U α β := by
  simp only [spectralWindowGap, circularGap, ↓reduceIte]
  congr 1
  ext r
  constructor
  · rintro ⟨θ, φ, hθ, hφ, rfl⟩
    obtain ⟨x, hx, hex⟩ := hθ.2
    change Complex.exp (-I * (x : ℂ)) = Complex.exp (-I * (θ : ℂ)) at hex
    obtain ⟨y, hy, hey⟩ := phase_of_unit (norm_of_mem_spectrum hU hφ.1) α
    have hxs : Complex.exp (-I * (x : ℂ)) ∈ spectrum ℂ U := by
      rw [hex]
      exact hθ.1
    have hys : Complex.exp (-I * (y : ℂ)) ∈ spectrum ℂ U := by
      rw [← hey]
      exact hφ.1
    have hya : α < y := by
      apply lt_of_le_of_ne hy.1
      intro he
      exact hα (he ▸ hys)
    have hny : y ∉ Ioo α β := by
      intro hi
      exact hφ.2 ⟨y, hi, hey.symm⟩
    have hyb : β < y := by
      apply lt_of_le_of_ne (le_of_not_gt (fun h ↦ hny ⟨hya, h⟩))
      intro he
      exact hβ (he ▸ hys)
    refine ⟨x, y, hx, ⟨hyb, hy.2⟩, hxs, hys, ?_⟩
    calc
      angularDistance θ φ = angularDistance x y :=
        angularDistance_eq_of_phase_eq hex.symm hey
      _ = min (y - x) (2 * π - (y - x)) :=
        angularDistance_eq_min (by linarith [hx.2]) (by linarith [hx.1, hy.2])
  · rintro ⟨x, y, hx, hy, hxs, hys, rfl⟩
    refine ⟨x, y, ⟨hxs, ⟨x, hx, rfl⟩⟩, ⟨hys, ?_⟩, ?_⟩
    · rintro ⟨z, hz, he⟩
      have hzy := phase_inj ⟨hz.1, hz.2.trans hβ2⟩
        ⟨hαβ.trans hy.1, hy.2⟩ he
      linarith [hz.2, hy.1]
    · exact (angularDistance_eq_min (by linarith [hx.2, hy.1])
        (by linarith [hx.1, hy.2])).symm
end UnitaryProducts.PaperProof
