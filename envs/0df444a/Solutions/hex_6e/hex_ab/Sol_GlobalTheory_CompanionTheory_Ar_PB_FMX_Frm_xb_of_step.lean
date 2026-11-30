-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.FMX.Frm.xb_of_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:49:21.148313+00:00
-- url     : https://prove2.me/submissions/f9aa6f35-187a-48ed-9091-608d9a6e8433

import Mathlib
import Definitions.hex_8d.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_DetMemSubring
import Definitions.hex_75.hex_43.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsNonzeroXbOfLeftInverse
import Definitions.hex_28.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ProdXbPowEqXcOfPow
import Theorems.hex_33.hex_12.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_Frm_eq_baseFull
import Theorems.hex_6c.hex_44.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_Frm_xb_rowsOf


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
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.FlagBun GlobalTheory.CompanionTheory.Ar.PB.FMX.Frm
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.PB.FMX.Frm
variable {Ψ : Type} {p q : ℕ} {Ω : Type} [Field Ω] {n : Ψ ⊕ Ψ → ℕ} {K₀ : Type} {J₀ : K₀ → Type}
namespace GlobalTheory.CompanionTheory.Ar.PB.FMX.Frm
theorem _root_.solution [Fintype Ψ] [Fintype K₀] [∀ k, Fintype (J₀ k)]
    (A : ∀ s, Matrix (Fin (n s)) (Fin (rk Ψ p q s)) Ω) (x₀ : (Σ k, J₀ k) → Ω)
    (c : ∀ k : NonPluckerBlocks (blkF Ψ p q K₀), baseIdx (idx (p := p) (q := q) J₀ n) (blkF Ψ p q K₀) k)
    (k' : NonPluckerBlocks (blkF Ψ p q K₀)) {s : Ψ ⊕ Ψ} {a : Fin (rk Ψ p q s)} (hk : k'.1 = .inr ⟨s, a⟩) :
    xb A x₀ ⟨k', c k'⟩ = zOf A c s := by
  have h : 0 < rk Ψ p q s := by have := a.2; omega
  obtain rfl := eq_baseFull k' hk h
  exact xb_rowsOf A x₀ c s h
end GlobalTheory.CompanionTheory.Ar.PB.FMX.Frm
