-- Prove2me | solution 1 for GlobalTheory.HTW.pageWord_inert_dichotomy
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:03:31.672602+00:00
-- url     : https://prove2.me/submissions/225e3ec7-9b33-46a6-a21e-0b2fb4364069

import Mathlib
import Definitions.hex_a8.hex_32.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Alternates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_f8.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwistedDualOrbitPageWordBoxStatement
import Definitions.hex_44.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertPrimeNonthickLetterNoThreeThickStatement
import Definitions.hex_71.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EmbeddingSignAlternateOfSignNegStatement
import Definitions.hex_25.hex_39.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwistedDualOrbitPageWordThickIffThickEmbeddingStatement
import Definitions.hex_24.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwistedDualOrbitPageWordConjHypATAllThickStatement
import Definitions.hex_cb.hex_58.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwistedDualPageWordInertPrimeDichotomy
import Theorems.hex_3b.hex_c2.Thm_GlobalTheory_T_embeddingSign_alternate_of_sign_neg
import Theorems.hex_3b.hex_f0.Thm_GlobalTheory_T_inertPrime_nonthick_letter_no_three_thick
import Theorems.hex_3f.hex_ce.Thm_GlobalTheory_T_twistedDualOrbitPageWord_box
import Theorems.hex_6d.hex_93.Thm_GlobalTheory_T_twistedDualOrbitPageWord_conj_hypAT_allThick
import Theorems.hex_69.hex_fc.Thm_GlobalTheory_T_twistedDualOrbitPageWord_thick_iff_thickEmbedding


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HTW Formalism.BasicNotions Formalism.FrobeniusOrbits
open GlobalTheory GlobalTheory.HTW
namespace GlobalTheory.HTW
theorem _root_.solution : ∀ {D : D7} (L : SizeData₂ D) (C : ℝ) (j : Fin D.R.m) (ε : ℤˣ)
    (τ φ : D.R.GG) (l : ℕ), Roomy L C → 11 ≤ l → φ.1.2 = -1 →
    (pageWord L j ε τ φ).Box ∧ ((pageWord L j ε τ φ).HypNT ∨
      (φ = D.R.cc ∧ (pageWord L j ε τ φ).HypAT l ∧ ∀ i, (pageWord L j ε τ φ).thick i)) := by
  intro D L C j ε τ φ l hR hl hφ
  refine ⟨GlobalTheory.T.twistedDualOrbitPageWord_box L C j ε τ φ hR, ?_⟩
  by_cases h : φ = D.R.cc ∧ Thick D.host τ
  · obtain ⟨rfl, hτ⟩ := h
    exact Or.inr ⟨rfl, GlobalTheory.T.twistedDualOrbitPageWord_conj_hypAT_allThick L C j ε τ l hR hl hτ⟩
  · left
    have hLw : 3 ≤ D.host.Lw := by
      have := L.weightLength_ge_depth
      omega
    obtain ⟨h3, i, hi⟩ := GlobalTheory.T.inertPrime_nonthick_letter_no_three_thick D.host τ φ hLw hφ h
    have hth := GlobalTheory.T.twistedDualOrbitPageWord_thick_iff_thickEmbedding L C j ε τ φ hR
    refine ⟨(GlobalTheory.T.embeddingSign_alternate_of_sign_neg ε τ φ hφ).2, ⟨i, fun h' => hi ((hth i).1 h')⟩, ?_⟩
    intro k hk
    exact h3 k ⟨(hth _).1 hk.1, (hth _).1 hk.2.1, (hth _).1 hk.2.2⟩
end GlobalTheory.HTW
