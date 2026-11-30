-- Prove2me | solution 1 for GlobalTheory.StdGrid.cut_gap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T04:37:40.645578+00:00
-- url     : https://prove2.me/submissions/f923a5ab-705e-47d3-a5ff-c5b1c4384128

import Mathlib
import Definitions.hex_03.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Jets_SupWOfSup
import Definitions.hex_83.hex_ba.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeadMinorK
import Definitions.hex_ca.hex_08.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_InterlaceHalf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BpJoin Formalism.FourierDecayAlt Formalism.MainNotions.S.ThB
open GlobalTheory GlobalTheory.StdGrid
namespace GlobalTheory.StdGrid
theorem _root_.solution {k : ℕ} {u u' : Fin k → ℝ} {L : ℝ} (hL : 0 ≤ L) (h : HasCut u u' L) : ∃ l, L ≤ |u l - u' l| := by
  obtain ⟨a, b, ⟨l, a', b', _, hab, hI, h1, h2, _⟩, hLb⟩ := h
  have ha : a ∈ Set.Icc a' b' := hI ▸ (⟨le_rfl, by linarith⟩ : a ∈ Set.Icc a b)
  have hb : b ∈ Set.Icc a' b' := hI ▸ (⟨by linarith, le_rfl⟩ : b ∈ Set.Icc a b)
  refine ⟨l, ?_⟩
  have h3 : max (-u l) (-u' l) - min (-u l) (-u' l) = |u l - u' l| := by
    rw [max_sub_min_eq_abs]
    congr 1; ring
  linarith [ha.1, hb.2]
end GlobalTheory.StdGrid
