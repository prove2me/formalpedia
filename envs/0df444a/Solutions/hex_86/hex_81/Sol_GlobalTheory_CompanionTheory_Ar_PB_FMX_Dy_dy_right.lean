-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.FMX.Dy.dy_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:34:20.510808+00:00
-- url     : https://prove2.me/submissions/80c1f3a7-8ee5-439c-ac2d-89a6fda30590

import Mathlib
import Definitions.hex_8b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ColFlags
import Definitions.hex_2f.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ModelDyWeights
import Theorems.hex_cc.hex_5f.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_Dy_blkF_eq_inr
import Theorems.hex_70.hex_92.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_Dy_stepOf_eq_right
import Theorems.hex_5c.hex_c5.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_Dy_dy_apply
import Theorems.hex_a5.hex_cd.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_Dy_twist_right
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.FlagBun
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.PB.FMX.Dy
variable {Ψ : Type} [Fintype Ψ] {p q : ℕ} {Ω : Type} [Field Ω] [CharZero Ω] {n : Ψ ⊕ Ψ → ℕ}
  {A : ∀ s, Matrix (Fin (n s)) (Fin (rk Ψ p q s)) Ω}
  {K₀ : Type} [Fintype K₀] {J₀ : K₀ → Type} [∀ k, Fintype (J₀ k)] {x₀ : (Σ k, J₀ k) → Ω} {m : Ψ ⊕ Ψ → ℕ}
open Classical
namespace GlobalTheory.CompanionTheory.Ar.PB.FMX.Dy
theorem _root_.solution (h : ModelOK A x₀ m) (τ τ' : Ψ) (i : Fin (p + q)) (a : Fin (rk Ψ p q (.inr τ'))) :
    (model A x₀ m h).dy (τ, i) (.inr ⟨.inr τ', a⟩) = if τ = τ' ∧ (i : ℕ) = p + a then 1 else 0 := by
  have ha : (a : ℕ) < q := a.2
  have key : ∀ r' : Ψ × Fin (p + q), blkF Ψ p q K₀ r' = some (.inr ⟨.inr τ', a⟩) ↔
      r'.1 = τ' ∧ (r'.2 : ℕ) = p + a ∧ (a : ℕ) + 1 ≠ q := by
    rintro ⟨σ', j⟩
    rw [blkF_eq_inr, stepOf_eq_right]
    dsimp only
    delta IsProperStep
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨h3, h4, by omega⟩
    · rintro ⟨h3, h4, h5⟩
      exact ⟨⟨by omega, by omega⟩, h3, h4⟩
  by_cases hq : (a : ℕ) + 1 = q
  · rw [dy_apply h, if_pos (fun r' e => ((key r').1 e).2.2 hq), twist_right τ τ' i a hq, neg_neg]
    rcases eq_or_ne τ' τ with rfl | hne
    · simp only [eq_self_iff_true, true_and]
      split_ifs <;> omega
    · simp [hne, hne.symm]
  · rw [dy_apply h, if_neg (fun H => H (τ', ⟨p + (a : ℕ), by omega⟩) ((key _).2 ⟨rfl, rfl, hq⟩))]
    simp only [key]
    rcases eq_or_ne τ τ' with rfl | hne
    · simp only [eq_self_iff_true, true_and]
      split_ifs <;> omega
    · simp [hne]
end GlobalTheory.CompanionTheory.Ar.PB.FMX.Dy
