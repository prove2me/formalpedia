-- Prove2me | solution 1 for GlobalTheory.landau_hasSum_of_analyticAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T17:11:14.148928+00:00
-- url     : https://prove2.me/submissions/a6f4cda0-8f6e-4f37-985a-63733a89f91b

import Mathlib
import Definitions.hex_5f.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_LandauSummableOfExpDirichletSeriesEntire
import Definitions.hex_dd.hex_70.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GenDirichletHasSumIteratedDeriv
import Theorems.hex_ce.hex_49.Thm_GlobalTheory_genDirichlet_landau_step

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Complex Classical Filter Topology
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution (ι : Type) (a l : ι → ℝ) (x₀ x₁ : ℝ) (F : ℂ → ℂ)
    (ha : ∀ i, 0 ≤ a i) (hl : ∀ i, 0 ≤ l i) (hx : x₀ < x₁)
    (hF : ∀ x : ℝ, x₀ < x → AnalyticAt ℂ F (x : ℂ))
    (h : ∀ x : ℝ, x₁ < x → HasSum (fun i => (a i : ℂ) * Complex.exp (-(l i : ℂ) * x)) (F x)) :
    ∀ x : ℝ, x₀ < x → HasSum (fun i => (a i : ℂ) * Complex.exp (-(l i : ℂ) * x)) (F x) := by
  let S : Set ℝ := {t | x₀ ≤ t ∧ ∀ y : ℝ, t < y →
    HasSum (fun i => (a i : ℂ) * Complex.exp (-(l i : ℂ) * y)) (F y)}
  have hne : S.Nonempty := ⟨x₁, hx.le, h⟩
  have hbdd : BddBelow S := ⟨x₀, fun t ht => ht.1⟩
  have hT0 : x₀ ≤ sInf S := le_csInf hne (fun t ht => ht.1)
  have hPT : ∀ y : ℝ, sInf S < y →
      HasSum (fun i => (a i : ℂ) * Complex.exp (-(l i : ℂ) * y)) (F y) := by
    intro y hy
    obtain ⟨t, ht, hty⟩ := exists_lt_of_csInf_lt hne hy
    exact ht.2 y hty
  rcases eq_or_lt_of_le hT0 with hE | hlt
  · intro x hx0
    exact hPT x (by rw [← hE]; exact hx0)
  · obtain ⟨t, ht0, htT, hPt⟩ :=
      genDirichlet_landau_step a l ha hl F x₀ (sInf S) hlt (hF _ hlt) hPT
    exact absurd (csInf_le hbdd ⟨ht0, hPt⟩) (not_le.2 htT)
end GlobalTheory
