-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.nongeneric_loop_sum_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:49:45.632447+00:00
-- url     : https://prove2.me/submissions/6b69cd0e-9d80-4a1f-9cba-9241b051cbe9

import Definitions.hex_9e.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NcardPrimesOverOfSplitsCompl
import Definitions.hex_9e.hex_a8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UniformConstantsAndStatements
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_30.hex_23.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FirstPacketUnfoldedOfNongenericUnit
import Theorems.hex_21.hex_39.Thm_Formalism_MainNotions_BridgeLemma_loop_pair_of_nongeneric_loop
import Theorems.hex_4f.hex_40.Thm_Formalism_MainNotions_BridgeLemma_gamma_factor_pos

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S
variable (D : D7)
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (h0 : SplitsE D (D.host.g 0)) (h1 : SplitsE D (D.host.g 1)) {u u' : D.what₂.Word} {c : ℝ}
    (hB : UnitaryVolumeMass.LoopPairSumBound D u u' c) :
    Summable (fun p : ngLoop D u u' => ‖D.s.pval p.1‖) ∧
    gaG D * ∑' p : ngLoop D u u', ‖D.s.pval p.1‖ ≤
      Real.exp (-(c * (D.R.k : ℝ) * (D.R.f : ℝ) * Real.log (D.R.k : ℝ))) *
        ((D.duS u : ℝ) * (D.duS u' : ℝ)) / D.what₂.Dstar := by
  have hg := gamma_factor_pos D h0 h1
  set R : ℝ := Real.exp (-(c * (D.R.k : ℝ) * (D.R.f : ℝ) * Real.log (D.R.k : ℝ))) *
        ((D.duS u : ℝ) * (D.duS u' : ℝ)) / D.what₂.Dstar with hR
  have hfin : ∀ s : Finset (ngLoop D u u'), ∑ p ∈ s, ‖D.s.pval p.1‖ ≤ R / gaG D := by
    intro s
    have h := hB (s.map (Function.Embedding.subtype _)) (by
      intro p hp
      obtain ⟨q, _, rfl⟩ := Finset.mem_map.1 hp
      exact loop_pair_of_nongeneric_loop D q.2)
    rw [Finset.sum_map] at h
    rw [le_div_iff₀ hg, mul_comm]
    exact h
  have hs : Summable (fun p : ngLoop D u u' => ‖D.s.pval p.1‖) :=
    summable_of_sum_le (fun _ => norm_nonneg _) hfin
  refine ⟨hs, ?_⟩
  have := hs.tsum_le_of_sum_le hfin
  rw [le_div_iff₀ hg, mul_comm] at this
  exact this
end Formalism.MainNotions.BridgeLemma
