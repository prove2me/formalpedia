-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.level_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T11:45:07.86462+00:00
-- url     : https://prove2.me/submissions/d7924e03-ceb2-4632-81fb-78ccfe260bd2

import Definitions.hex_4f.hex_9c.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_KLettersDegEven
import Definitions.hex_83.hex_24.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SegmentChainDegreeEven
import Theorems.hex_61.hex_66.Thm_Formalism_MainNotions_ColumnSystems_Pf_segment_chain_degree_even
import Theorems.hex_25.hex_8f.Thm_Formalism_MainNotions_ColumnSystems_Pf_chain_deg_E
import Theorems.hex_4a.hex_39.Thm_Formalism_MainNotions_ColumnSystems_Pf_chain_deg_U

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Function
variable {s r : ℕ}
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (p : ℕ) (S : SegData s) (aTop : Fin s → ℕ) (aPlus : ℕ) (m : ℝ) (b : SegBlock s r)
    (jl : Fin S.t → ℕ) (jp : ℕ) (h : (blockData p S aTop aPlus m b).LevelOK jl jp) :
    (∀ i : Fin s, S.sigma ≤ i.val → jE S jl i.val ≤ b.o i ∧ jE S jl i.val ≤ coarseC p S aTop b i) ∧ jp ≤ b.oPlus := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun i hi => ?_, ?_⟩
  · have hit : i.val - S.sigma < S.t := by unfold SegData.t; have := i.2; omega
    have hl := h1 ⟨i.val - S.sigma, hit⟩
    have eA : jE S jl i.val = jl ⟨i.val - S.sigma, hit⟩ := by
      unfold jE
      rw [dif_pos ⟨hi, i.2⟩]
    have k1 : (blockData p S aTop aPlus m b).LL.deg ((blockData p S aTop aPlus m b).letterAt
        ((blockData p S aTop aPlus m b).T.pos ⟨i.val - S.sigma, hit⟩)) = b.o i := by
      have e : (blockData p S aTop aPlus m b).letterAt ((blockData p S aTop aPlus m b).T.pos
          ⟨i.val - S.sigma, hit⟩) = ⟨2 * i.val, by omega⟩ := by
        apply Fin.ext
        show min (2 * (S.sigma + (i.val - S.sigma))) (2 * s + 1 - 1) = 2 * i.val
        omega
      rw [e]
      exact (segment_chain_degree_even p S aTop b ⟨2 * i.val, by omega⟩ i rfl).trans (if_neg (by omega))
    have k2 : (blockData p S aTop aPlus m b).LL.deg ((blockData p S aTop aPlus m b).letterAt
        ((blockData p S aTop aPlus m b).T.pos ⟨i.val - S.sigma, hit⟩ + 1)) = coarseC p S aTop b i := by
      have e : (blockData p S aTop aPlus m b).letterAt ((blockData p S aTop aPlus m b).T.pos
          ⟨i.val - S.sigma, hit⟩ + 1) = ⟨2 * i.val + 1, by omega⟩ := by
        apply Fin.ext
        show min (2 * (S.sigma + (i.val - S.sigma)) + 1) (2 * s + 1 - 1) = 2 * i.val + 1
        omega
      rw [e]
      exact (chain_deg_E p S aTop b ⟨2 * i.val + 1, by omega⟩ i rfl).trans (if_neg (by omega))
    rw [eA]
    exact ⟨hl.1.trans (le_of_eq k1), hl.2.trans (le_of_eq k2)⟩
  · exact h2.trans ((min_le_left _ _).trans (le_of_eq (chain_deg_U p S aTop b ⟨2 * s, by omega⟩ rfl)))
end Formalism.MainNotions.ColumnSystems.Pf
