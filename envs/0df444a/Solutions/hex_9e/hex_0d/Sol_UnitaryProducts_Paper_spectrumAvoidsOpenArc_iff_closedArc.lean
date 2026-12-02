-- Prove2me | solution 1 for UnitaryProducts.Paper.spectrumAvoidsOpenArc_iff_closedArc
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T20:33:26.010336+00:00
-- url     : https://prove2.me/submissions/acc9b76a-42fa-4e2b-a16e-4b5a7df43926

module
public import Definitions.hex_8b.hex_e5.Def_UnitaryProducts_Corrector_PowerDerivative
public import Definitions.hex_a6.hex_2c.Def_UnitaryProducts_Comparison_EndpointConstants
public import Definitions.hex_80.hex_9e.Def_UnitaryProducts_Corrector_FrameOperator
public import Definitions.hex_2f.hex_86.Def_UnitaryProducts_Walks_LogHessian
public import Definitions.hex_0f.hex_87.Def_UnitaryProducts_Walks_LogMoving
public import Definitions.hex_4d.hex_8f.Def_UnitaryProducts_Comparison_UnitSteps
public import Definitions.hex_47.hex_1f.Def_UnitaryProducts_Walks_TrackedBands
public import Definitions.hex_4f.hex_63.Def_UnitaryProducts_Walks_BandMultiplicity
public import Theorems.hex_78.hex_f3.Thm_UnitaryProducts_Paper_phase_inj
public import Theorems.hex_24.hex_31.Thm_UnitaryProducts_Paper_phase_of_unit
public import Theorems.hex_13.hex_05.Thm_UnitaryProducts_Paper_norm_of_mem_spectrum

set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Pointwise
open Complex Set Real Filter
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Paper
theorem _root_.solution (W : ℝ → 𝕄) (ϑ : ℝ) (a : ℝ → ℝ)
    (hW : (walk W 1).1) (hϑ : ϑ ≤ 2 * π) :
    spectrumAvoidsOpenArc W ϑ a ↔ 0 < ϑ ∧ ContinuousOn a (Icc (0 : ℝ) 1) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ spectrum ℂ (W s),
        ∃ θ ∈ Icc (a s) (a s+(2*π-ϑ)), z=Complex.exp (-Complex.I*(θ:ℂ)) := by
  constructor
  · rintro ⟨h0,hc,h⟩
    refine ⟨h0,hc,fun s hs z hz ↦ ?_⟩
    obtain ⟨θ,hθ,rfl⟩ := phase_of_unit (norm_of_mem_spectrum (hW s hs) hz) (a s)
    refine ⟨θ,⟨hθ.1,?_⟩,rfl⟩
    by_contra hlt
    push_neg at hlt
    exact h s hs θ ⟨by linarith,by linarith [hθ.2]⟩ hz
  · rintro ⟨h0,hc,h⟩
    refine ⟨h0,hc,fun s hs θ hθ hz ↦ ?_⟩
    obtain ⟨θ',hθ',he⟩ := h s hs _ hz
    have hpos : 0 < a s+2*π-θ := by linarith [hθ.2]
    have hθθ := phase_inj (α := a s-(a s+2*π-θ)/2) (x := θ) (y := θ')
      ⟨by linarith [hθ.1],by linarith⟩ ⟨by linarith [hθ'.1],by linarith [hθ'.2,hθ.1]⟩ he
    linarith [hθ'.2,hθ.1]
end UnitaryProducts.Paper
