-- Prove2me | solution 1 for PositivityTheory.Lit1.eq_of_isL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:47:54.50556+00:00
-- url     : https://prove2.me/submissions/38f80d24-3a05-45b4-ab23-1128c6f5411b

import Definitions.hex_95.hex_19.Def_Development_WeilBound_CoreStatements_PublishedTheorems_LanglandsClassification_LanglandsClassification2
import Definitions.hex_8b.hex_b1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LanglandsExhaustionGL_80d5d41743c10de7
import Definitions.hex_84.hex_bd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LanglandsMultisegments_3817ea712472a9cc
import Definitions.hex_bb.hex_07.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StandardCosocleGL_b40d423be58a90da
import Definitions.hex_ba.hex_63.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsListPairwiseNotRel
import Definitions.hex_08.hex_fd.Def_Development_WeilBound_CoreStatements_PublishedTheorems_LanglandsClassification_Bridge
import Theorems.hex_83.hex_be.Thm_PositivityTheory_Lit1_eq_of_isCosocle
import Theorems.hex_aa.hex_04.Thm_PositivityTheory_Lit1_cosocle_of_lFactors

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
theorem _root_.solution {𝔪 : Multiset (Segment k)} {x : IrrGL k} (hx : IsL 𝔪 x.rep) : x = L 𝔪 := by
  obtain ⟨h, z, hd, hz, hc⟩ := hx
  obtain ⟨hd', hc'⟩ := cosocle_of_lFactors h1 h3 hz
  exact eq_of_isCosocle hc hc'
end PositivityTheory.Lit1
