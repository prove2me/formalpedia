-- Prove2me | solution 1 for GlobalTheory.MetricUniq.metric_eq_of_ddc_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T17:12:32.868326+00:00
-- url     : https://prove2.me/submissions/f9f568e1-507e-470c-89ba-6e14a995219e

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_4f.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusFundamentalDomainCoversStatement
import Definitions.hex_58.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PluriharmonicHolomorphicDerivativeStatement
import Definitions.hex_ba.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PluriharmonicPeriodicConstantStatement
import Definitions.hex_39.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcEqualDifferencePluriharmonicStatement
import Definitions.hex_89.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MetricDeterminedByCurvatureZeroSection
import Theorems.hex_e2.hex_2c.Thm_GlobalTheory_T_ddc_equal_difference_pluriharmonic
import Theorems.hex_47.hex_4e.Thm_GlobalTheory_T_pluriharmonic_holomorphic_derivative
import Theorems.hex_8b.hex_6f.Thm_GlobalTheory_T_pluriharmonic_periodic_constant
import Theorems.hex_4c.hex_84.Thm_GlobalTheory_T_torus_fundamental_domain_covers


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
open GlobalTheory GlobalTheory.MetricUniq
namespace GlobalTheory.MetricUniq
theorem _root_.solution : ∀ {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}, IsPeriodMap B τ → ∀ (j : Fl g → Pt E g → ℂ) (h₁ h₂ : Pt E g → ℝ), IsMetric B τ (stdLat g) j h₁ → IsMetric B τ (stdLat g) j h₂ → (∀ P ∈ cov B g, ∀ v w : Pt E g, ddc (fun Q => Real.log (h₁ Q)) P v w = ddc (fun Q => Real.log (h₂ Q)) P v w) → (∀ b ∈ B, h₁ (zeroSec g b) = h₂ (zeroSec g b)) → Set.EqOn h₁ h₂ (cov B g) := by
  intro g E _ _ _ B τ hτ j h₁ h₂ hm₁ hm₂ hdd h0 P hP
  obtain ⟨b, z⟩ := P
  have hb : b ∈ B := hP.1
  have hpos₁ := hm₁.2.1
  have hpos₂ := hm₂.2.1
  have hmemc : ∀ z : Fin g → ℂ, ((b, z) : Pt E g) ∈ cov B g := fun z => ⟨hb, Set.mem_univ _⟩
  have hcd₁ : ContDiffOn ℝ ∞ (fun Q => Real.log (h₁ Q)) (cov B g) :=
    hm₁.1.log fun Q hQ => (hpos₁ Q hQ).ne'
  have hcd₂ : ContDiffOn ℝ ∞ (fun Q => Real.log (h₂ Q)) (cov B g) :=
    hm₂.1.log fun Q hQ => (hpos₂ Q hQ).ne'
  obtain ⟨hcf, hH⟩ := GlobalTheory.T.ddc_equal_difference_pluriharmonic B hτ.1 b hb _ _ hcd₁ hcd₂ hdd
  set f : (Fin g → ℂ) → ℝ := fun z => Real.log (h₁ (b, z)) - Real.log (h₂ (b, z)) with hf
  have hper : ∀ l ∈ stdLat g, ∀ z, f (z + per (τ b) l) = f z := by
    intro l hl z
    have e₁ := hm₁.2.2 l hl (b, z) (hmemc z)
    have e₂ := hm₂.2.2 l hl (b, z) (hmemc z)
    simp only [transl] at e₁ e₂
    have hj : ‖j l (b, z)‖ ^ 2 ≠ 0 := by
      intro h0'
      rw [h0', mul_zero] at e₁
      exact (hpos₁ _ (hmemc z)).ne' e₁.symm
    have p₁ := hpos₁ _ (hmemc (z + per (τ b) l))
    have p₂ := hpos₂ _ (hmemc (z + per (τ b) l))
    simp only [hf]
    rw [← e₁, ← e₂, Real.log_mul p₁.ne' hj, Real.log_mul p₂.ne' hj]
    ring
  have hdet : ((τ b).map Complex.im).det ≠ 0 := (hτ.2.2 b hb).2.det_pos.ne'
  have hcont : Continuous (per (τ b)) := by
    unfold per
    fun_prop
  have key := GlobalTheory.T.pluriharmonic_periodic_constant f (per (τ b) '' Set.Icc 0 1) (per (τ b) '' (stdLat g : Set (Fl g)))
    (hcf.of_le (by simp)) (GlobalTheory.T.pluriharmonic_holomorphic_derivative f hcf hH) (isCompact_Icc.image hcont)
    (by rintro _ ⟨l, hl, rfl⟩ z; exact hper l hl z)
    (by
      intro z
      obtain ⟨x, hx, l, hl, rfl⟩ := GlobalTheory.T.torus_fundamental_domain_covers (τ b) hdet z
      exact ⟨_, ⟨x, hx, rfl⟩, _, ⟨l, hl, rfl⟩, rfl⟩)
  have h00 : f 0 = 0 := by
    have := h0 b hb
    simp only [zeroSec] at this
    simp only [hf, this, sub_self]
  have hz := key z
  rw [h00] at hz
  have hl : Real.log (h₁ (b, z)) = Real.log (h₂ (b, z)) := by
    simp only [hf] at hz
    linarith
  exact Real.log_injOn_pos (Set.mem_Ioi.2 (hpos₁ _ (hmemc z))) (Set.mem_Ioi.2 (hpos₂ _ (hmemc z))) hl
end GlobalTheory.MetricUniq
