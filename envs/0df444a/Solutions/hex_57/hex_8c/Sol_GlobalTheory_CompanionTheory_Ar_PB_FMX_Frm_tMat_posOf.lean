-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.FMX.Frm.tMat_posOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:46:14.987313+00:00
-- url     : https://prove2.me/submissions/428eb52d-3017-4f7c-975c-94fc635419e7

import Mathlib
import Definitions.hex_8d.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_DetMemSubring
import Definitions.hex_b7.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MinorExpansionOfScaledProduct
import Theorems.hex_fa.hex_f1.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_BlockEmbeddings_blocks_omEmb
import Theorems.hex_60.hex_7b.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_BlockEmbeddings_blocks_wEmb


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
variable {Ψ : Type} {p q : ℕ} {Ω : Type} [Field Ω] {n : Ψ ⊕ Ψ → ℕ}
namespace GlobalTheory.CompanionTheory.Ar.PB.FMX.Frm
theorem _root_.solution (Ts : ∀ s, Matrix (Fin (rk Ψ p q s)) (Fin (rk Ψ p q s)) Ω) (τ : Ψ) (s : Ψ ⊕ Ψ)
    (hs : s = .inl τ ∨ s = .inr τ) (l l' : Fin (rk Ψ p q s)) :
    tMat Ts τ (posOf p q s l) (posOf p q s l') = Ts s l l' := by
  rcases hs with rfl | rfl
  · exact BlockEmbeddings.blocks_wEmb _ _ l l'
  · exact BlockEmbeddings.blocks_omEmb _ _ l l'
end GlobalTheory.CompanionTheory.Ar.PB.FMX.Frm
