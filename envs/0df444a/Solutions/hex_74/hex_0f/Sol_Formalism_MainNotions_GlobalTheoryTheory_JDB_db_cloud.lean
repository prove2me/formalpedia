-- Prove2me | solution 1 for Formalism.MainNotions.GlobalTheoryTheory.JDB.db_cloud
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:00:57.161224+00:00
-- url     : https://prove2.me/submissions/ca5311b3-7113-4e50-b8ea-8751d65b531b

import Definitions.hex_e2.hex_92.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsF
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Definitions.hex_9c.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_Chosen
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_de.hex_f6.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsL
import Theorems.hex_c2.hex_d1.Thm_Formalism_MainNotions_GlobalTheoryTheory_JDB_db_vN
import Theorems.hex_96.hex_5e.Thm_Formalism_MainNotions_GlobalTheoryTheory_JDB_db_uN

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory
open Formalism.BasicNotions Formalism.MainNotions
open Formalism.MainNotions.GlobalTheoryTheory.JDB
open Formalism.FrobeniusOrbits
namespace Formalism.MainNotions.GlobalTheoryTheory.JDB
theorem _root_.solution {D : D7} (L : SizeData₂ D) (P : ParameterChoice' D L) :
    (∀ ρ i, i < D.R.k - 1 → 0 ≤ StandardLattice.vN D ρ i ∧ StandardLattice.vN D ρ i ≤ (D.R.k : ℝ) * (4 * ((D.s.Del : ℚ) : ℝ))) ∧
    (∀ ρ i, i + 1 < D.R.k - 1 → StandardLattice.vN D ρ i - StandardLattice.vN D ρ (i + 1) = 4 * ((D.s.Del : ℚ) : ℝ)) ∧
    (∀ u ρ l, 1 ≤ l → l ≤ D.R.k - 2 →
      StandardLattice.uN D u ρ l = StandardLattice.vN D ρ (l - 1) - 1 / 2 ∨
        StandardLattice.uN D u ρ l = StandardLattice.vN D ρ (l - 1) - 1 / 2 - ((D.s.Del : ℚ) : ℝ)) ∧
    (∀ u ρ, ¬ StandardLattice.IsTop D ρ →
      (D.R.k : ℝ) * (4 * ((D.s.Del : ℚ) : ℝ)) ≤ StandardLattice.uN D u ρ 0 - StandardLattice.vN D ρ 0 ∧
      StandardLattice.uN D u ρ 0 - StandardLattice.vN D ρ 0 ≤ 2 * D.R.k * (4 * ((D.s.Del : ℚ) : ℝ)) ∧
      StandardLattice.uN D u ρ (D.R.k - 1) = StandardLattice.vN D ρ (D.R.k - 2) - 1 / 2) := by
  have hk := D.R.m_add_three_le_k
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ρ i h
    rw [db_vN ρ i h]
    have h1 := L.cloud_v ρ ⟨i, h⟩
    rw [L.Sc_eq] at h1
    exact h1
  · intro ρ i h
    rw [db_vN ρ i (by omega), db_vN ρ (i + 1) h]
    have h1 := D.s.cloud_gap D.u₀ ρ i h
    rw [D.hcW_v D.u₀ ρ] at h1
    have h2 := congrArg (fun q : ℚ => (q : ℝ)) h1
    push_cast at h2
    exact h2
  · intro u ρ l h1 h2
    obtain ⟨l', rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
    have h3 := D.s.u_letter u ρ l' (by omega)
    rw [D.hcW_v u ρ] at h3
    rw [db_uN u ρ (l' + 1) (by omega), Nat.add_sub_cancel, db_vN ρ l' (by omega), h3]
    split_ifs
    · right; push_cast; ring
    · left; push_cast; ring
  · intro u ρ hnt
    have hk0 : 0 < D.R.k := by omega
    have h0 : 0 < D.R.k - 1 := by omega
    have h1 := L.cloud_gap ρ h0 hnt
    have h2 := P.cloud_place_bound ρ h0 hnt
    rw [L.Sc_eq] at h1 h2
    push_cast at h1 h2
    refine ⟨?_, ?_, ?_⟩
    · rw [db_uN u ρ 0 hk0, db_vN ρ 0 h0, D.hcW_first u ρ hk0]
      exact h1.1
    · rw [db_uN u ρ 0 hk0, db_vN ρ 0 h0, D.hcW_first u ρ hk0]
      linarith
    · rw [db_uN u ρ (D.R.k - 1) (by omega), db_vN ρ (D.R.k - 2) (by omega), D.hcW_last u ρ hk0,
        P.uk_extreme ρ (by omega) hnt]
      push_cast
      ring
end Formalism.MainNotions.GlobalTheoryTheory.JDB
