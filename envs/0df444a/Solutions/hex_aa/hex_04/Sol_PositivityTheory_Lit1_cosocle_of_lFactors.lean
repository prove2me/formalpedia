-- Prove2me | solution 1 for PositivityTheory.Lit1.cosocle_of_lFactors
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:58:06.112835+00:00
-- url     : https://prove2.me/submissions/daa191d6-0841-4a62-b8f7-7d44c106360c

import Definitions.hex_95.hex_19.Def_Development_WeilBound_CoreStatements_PublishedTheorems_LanglandsClassification_LanglandsClassification2
import Definitions.hex_8b.hex_b1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LanglandsExhaustionGL_80d5d41743c10de7
import Definitions.hex_84.hex_bd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LanglandsMultisegments_3817ea712472a9cc
import Definitions.hex_bb.hex_07.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StandardCosocleGL_b40d423be58a90da
import Definitions.hex_ba.hex_63.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsListPairwiseNotRel
import Definitions.hex_08.hex_fd.Def_Development_WeilBound_CoreStatements_PublishedTheorems_LanglandsClassification_Bridge
import Theorems.hex_74.hex_c2.Thm_PositivityTheory_Lit1_eq_of_isLSeg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.JHMult ValuativeRel
open PositivityTheory PositivityTheory.Lit1
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {Lseg : Segment k → IrrGL k} {L : Multiset (Segment k) → IrrGL k} (h1 : ∀ Δ, IsLSeg Δ (Lseg Δ).rep)
  (h3 : ∀ (𝔪 : Multiset (Segment k)) (h : ℕ) (Δ : Fin h → Segment k), IsOrderedForm Δ 𝔪 →
    ∃ hd : ∑ a, (Lseg (Δ a)).1 = (L 𝔪).1, IsCosocle (L 𝔪).rep (prodIrr (fun a => Lseg (Δ a)) hd))
include h1 h3
namespace PositivityTheory.Lit1
theorem _root_.solution {𝔪 : Multiset (Segment k)} {h : ℕ} {x : Fin h → IrrGL k} (hx : LFactors 𝔪 x) :
    ∃ hd : ∑ a, (x a).1 = (L 𝔪).1, IsCosocle (L 𝔪).rep (prodIrr x hd) := by
  obtain ⟨Δ, ho, hΔ⟩ := hx
  obtain rfl : x = fun a => Lseg (Δ a) := funext fun a => eq_of_isLSeg (hΔ a) (h1 _)
  exact h3 𝔪 h Δ ho
end PositivityTheory.Lit1
