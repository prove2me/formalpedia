-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.fcHolo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T00:54:57.974381+00:00
-- url     : https://prove2.me/submissions/9907ac5e-beb9-44e7-b2de-b6f22cf6d0c8

import Mathlib
import Definitions.hex_50.hex_01.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FcIndepDetNeZeroOfRank
import Definitions.hex_79.hex_06.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FcHoloDetDifferentiableAt
import Theorems.hex_ef.hex_bb.Thm_GlobalTheory_CompanionTheory_Ar_Flat_fcHolo_det_differentiableAt
import Theorems.hex_65.hex_1c.Thm_GlobalTheory_CompanionTheory_Ar_Flat_fcIndep


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
namespace GlobalTheory.CompanionTheory.Ar.Flat
theorem _root_.solution : ∀ (m p q : ℕ) (B : Set (Fin m → ℂ)), IsOpen B → ∀ (A : (Fin m → ℂ) → Matrix (Fin p) (Fin q ⊕ Fin p) ℂ) (Φ : (Fin m → ℂ) → Matrix (Fin q ⊕ Fin p) (Fin q) ℂ), (∀ i j, DifferentiableOn ℂ (fun b => A b i j) B) → (∀ i j, DifferentiableOn ℂ (fun b => Φ b i j) B) → (∀ b ∈ B, A b * Φ b = 0 ∧ (A b).rank = p ∧ (Φ b).rank = q) → DifferentiableOn ℂ (fun b => (fromRows (Φ b)ᴴ (A b)).det / ((Φ b)ᴴ * Φ b).det) B := by
  intro m p q B hB A Φ hA hΦ hex b₀ hb₀
  have hn : B ∈ nhds b₀ := hB.mem_nhds hb₀
  have hnum : DifferentiableAt ℂ (fun b => (fromRows (Φ b₀)ᴴ (A b)).det) b₀ := by
    apply fcHolo_det_differentiableAt
    intro i j
    rcases i with i | i
    · simp
    · simpa using (hA i j).differentiableAt hn
  have hden : DifferentiableAt ℂ (fun b => ((Φ b₀)ᴴ * Φ b).det) b₀ := by
    apply fcHolo_det_differentiableAt
    intro i j
    simp only [Matrix.mul_apply]
    exact DifferentiableAt.fun_sum fun k _ => ((hΦ k j).differentiableAt hn).const_mul _
  obtain ⟨e1, e2, e3⟩ := hex b₀ hb₀
  have h0 : ((Φ b₀)ᴴ * Φ b₀).det ≠ 0 := (fcIndep p q _ _ e1 e2 e3).1
  have hq : DifferentiableAt ℂ
      (fun b => (fromRows (Φ b₀)ᴴ (A b)).det / ((Φ b₀)ᴴ * Φ b).det) b₀ := by
    simp only [div_eq_mul_inv]
    exact hnum.fun_mul (hden.fun_inv h0)
  refine (hq.congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [hn, hden.continuousAt.eventually_ne h0] with b hb hne
  obtain ⟨f1, f2, f3⟩ := hex b hb
  obtain ⟨g1, -, g3⟩ := fcIndep p q _ _ f1 f2 f3
  rw [div_eq_div_iff g1 hne]
  exact (g3 _).symm
end GlobalTheory.CompanionTheory.Ar.Flat
