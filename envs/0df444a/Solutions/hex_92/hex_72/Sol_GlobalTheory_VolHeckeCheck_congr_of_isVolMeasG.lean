-- Prove2me | solution 1 for GlobalTheory.VolHeckeCheck.congr_of_isVolMeasG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:34:42.62894+00:00
-- url     : https://prove2.me/submissions/f7f16066-6f90-4536-932c-33c6a80094ff

import Mathlib
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_05.hex_9d.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_NotHasInfExpThird

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.VolHeckeCheck
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.VolHeckeCheck
theorem _root_.solution (D : D7) (W : HSp D) (P Q : D.what₂.Tau → ℕ) (μ : Measure (GA D W))
    (h : IsVolMeasG D W P Q μ) (ρ : D.what₂.Tau) :
    ∃ A : Matrix (Fin (P ρ) ⊕ Fin (Q ρ)) (Fin W.rank) ℂ, Aᴴ * Formalism.UG.Jpq (P ρ) (Q ρ) * A = gramAt D W ρ := by
  obtain ⟨-, ⟨θ, hθ⟩, h2⟩ := h
  obtain ⟨⟨A, hA⟩, -⟩ := h2 θ hθ
  exact ⟨A ρ, hA ρ⟩
end GlobalTheory.VolHeckeCheck
