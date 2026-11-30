-- Prove2me | solution 1 for GlobalTheory.SmChart.smV_iff_smoothOnH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T04:52:43.811456+00:00
-- url     : https://prove2.me/submissions/48578384-4441-47a3-88bc-ca3c33c4e0ac

import Mathlib
import Definitions.hex_f6.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LinMulti
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_46.hex_84.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ISmulOneMemUnitaryLie
import Definitions.hex_e8.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SmoothVectorsLieIff
import Theorems.hex_82.hex_96.Thm_GlobalTheory_SmChart_isUnit_of_mem_UH
import Theorems.hex_12.hex_1f.Thm_GlobalTheory_SmChart_mul_mem_UH
import Theorems.hex_52.hex_37.Thm_GlobalTheory_SmChart_inv_mem_UH
import Theorems.hex_74.hex_e8.Thm_GlobalTheory_SmChart_oneProd_mem
import Theorems.hex_fd.hex_9f.Thm_GlobalTheory_SmChart_chart
import Theorems.hex_15.hex_05.Thm_GlobalTheory_SmChart_contDiffOn_of_op
import Theorems.hex_0a.hex_49.Thm_GlobalTheory_SmChart_contDiff_oneProd_sup

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.MainNotions.S GlobalTheory.Ell Filter
open scoped InnerProductSpace ContDiff Topology
open GlobalTheory GlobalTheory.SmChart
variable {n : ℕ}
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
namespace GlobalTheory.SmChart
theorem _root_.solution {G : Matrix (Fin n) (Fin n) ℂ} (hG : IsUnit G)
    {ρ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} (hρ : Formalism.QuantumDeterminants.IsCRepOn (Formalism.QuantumDeterminants.UH G) ρ) (x : H) :
    SmV (lieOf G) ρ x ↔ Formalism.QuantumDeterminants.SmoothOnH G (fun g => ρ g x) := by
  have hmul : ∀ a ∈ Formalism.QuantumDeterminants.UH G, ∀ b ∈ Formalism.QuantumDeterminants.UH G, ρ (a * b) x = ρ a (ρ b x) := by
    intro a ha b hb
    rw [hρ.2 a ha b hb]
    rfl
  constructor
  · intro hx g₀ hg₀
    obtain ⟨d, Y, hY, U, φ, hU, h1U, hφ, hφg⟩ := chart G hG
    have hΦ : ContDiff ℝ ∞ fun t : Fin d → ℝ => ρ (oneProd Y t) x := hx d Y hY
    have hφ' : ContDiffOn ℝ ∞ φ U := contDiffOn_of_op hφ
    have hg₀' : g₀ ∈ Formalism.QuantumDeterminants.UH G := hg₀
    have hd : IsUnit g₀.det := (Matrix.isUnit_iff_isUnit_det g₀).1 (isUnit_of_mem_UH hG hg₀')
    let Lm : Matrix (Fin n) (Fin n) ℂ →L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
      LinearMap.toContinuousLinearMap (LinearMap.mulLeft ℝ g₀⁻¹)
    have hLm : ∀ g, Lm g = g₀⁻¹ * g := fun g => rfl
    refine ⟨Lm ⁻¹' U, fun g => ρ g₀ (ρ (oneProd Y (φ (Lm g))) x), hU.preimage Lm.continuous, ?_, ?_, ?_⟩
    · show Lm g₀ ∈ U
      rw [hLm, Matrix.nonsing_inv_mul _ hd]
      exact h1U
    · have h1 : ContDiffOn ℝ ∞ (φ ∘ Lm) (Lm ⁻¹' U) := hφ'.comp_continuousLinearMap Lm
      have h2 := hΦ.comp_contDiffOn h1
      exact ((ρ g₀).restrictScalars ℝ).contDiff.comp_contDiffOn h2
    · intro g hgU hgG
      have hgG' : g ∈ Formalism.QuantumDeterminants.UH G := hgG
      have hm : Lm g ∈ Formalism.QuantumDeterminants.UH G := by
        rw [hLm]; exact mul_mem_UH (inv_mem_UH hG hg₀') hgG'
      show ρ g x = ρ g₀ (ρ (oneProd Y (φ (Lm g))) x)
      rw [hφg _ hgU hm, ← hmul _ hg₀' _ hm, hLm, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hd, Matrix.one_mul]
  · intro hx m Xs hXs
    have hP : ContDiff ℝ ∞ (oneProd Xs) := contDiff_oneProd_sup Xs
    show ContDiff ℝ ∞ fun t => ρ (oneProd Xs t) x
    rw [contDiff_iff_contDiffAt]
    intro t₀
    obtain ⟨U, F, hU, hgU, hF, hfF⟩ := hx (oneProd Xs t₀) (oneProd_mem hG Xs hXs t₀)
    have hev : (fun t => ρ (oneProd Xs t) x) =ᶠ[𝓝 t₀] fun t => F (oneProd Xs t) := by
      filter_upwards [hP.continuous.continuousAt.preimage_mem_nhds (hU.mem_nhds hgU)] with t ht
      exact hfF _ ht (oneProd_mem hG Xs hXs t)
    exact ((hF.contDiffAt (hU.mem_nhds hgU)).comp t₀ hP.contDiffAt).congr_of_eventuallyEq hev
end GlobalTheory.SmChart
