-- Prove2me | solution 1 for Formalism.BasicNotions.RowWeightLemmas.nuRow_anti
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T16:46:31.344119+00:00
-- url     : https://prove2.me/submissions/ef98fba1-3d4c-418c-9ce4-0bd8ae3abfff

import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Definitions.hex_42.hex_d5.Def_Formalism_LocalRingCardinality_DataParamsT
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_2f.hex_54.Def_Formalism_LocalToGlobal_Columns_LocWLemmas
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Theorems.hex_92.hex_65.Thm_Formalism_BasicNotions_RowWeightLemmas_nuRow_head
import Theorems.hex_97.hex_e6.Thm_Formalism_BasicNotions_RowWeightLemmas_nuRow_block
import Theorems.hex_4f.hex_e9.Thm_Formalism_BasicNotions_RowWeightLemmas_block_decomp
import Theorems.hex_bb.hex_48.Thm_Formalism_BasicNotions_RowWeightLemmas_e_step
import Theorems.hex_c1.hex_d0.Thm_Formalism_BasicNotions_RowWeightLemmas_u_step

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions
open Formalism.BasicNotions.RowWeightLemmas
namespace Formalism.BasicNotions.RowWeightLemmas
theorem _root_.solution (D : D7) (u : D.what₂.Word) (i : ℕ) (hi : i < D.R.m) (τ : D.what₂.Tau) (r : ℕ) (hr : r + 1 < D.R.N i) :
    DV.nuRow D u (i + 1) τ (r + 1) ≤ DV.nuRow D u (i + 1) τ r := by
  by_cases hk : r + 1 < D.R.k
  · rw [nuRow_head D u i hi τ r (by omega), nuRow_head D u i hi τ (r + 1) hk]
    have := u_step (D.hcW u τ) r hk
    have h2 : (D.hcW u τ).u ⟨r + 1, hk⟩ + (D.hcW u τ).e ⟨i, hi⟩ - (2 * (D.R.N i : ℚ) + D.R.t - 2 * ((r + 1 : ℕ) : ℚ)) / 2 ≤
        (D.hcW u τ).u ⟨r, by omega⟩ + (D.hcW u τ).e ⟨i, hi⟩ - (2 * (D.R.N i : ℚ) + D.R.t - 2 * (r : ℚ)) / 2 := by
      push_cast
      linarith
    exact_mod_cast h2
  · by_cases hk' : r < D.R.k
    ·
      have hrk : r = D.R.k - 1 := by omega
      have hi0 : 0 < i := by
        rcases Nat.eq_zero_or_pos i with h | h
        · subst h; unfold Ranks.N at hr; omega
        · exact h
      have hr1 : r + 1 = D.R.k + 0 * (D.R.t + 1) + 0 := by omega
      rw [hr1, nuRow_block D u i hi τ 0 0 hi0 (by omega), nuRow_head D u i hi τ r hk']
      have h1 := (D.hcW u τ).u_last_gt (by omega) (by omega)
      have h2 := (D.hcW u τ).gap_be ⟨0, by omega⟩
      have hu : (D.hcW u τ).u ⟨r, hk'⟩ = (D.hcW u τ).u ⟨D.R.k - 1, by omega⟩ := by
        congr 1; exact Fin.ext hrk
      have hrq : (r : ℚ) = (D.R.k : ℚ) - 1 := by
        have : r + 1 = D.R.k := by omega
        have h' : ((r + 1 : ℕ) : ℚ) = D.R.k := by rw [this]
        push_cast at h'
        linarith
      have h3 : (D.hcW u τ).e ⟨i, hi⟩ - (D.hcW u τ).e ⟨0, by omega⟩ - ((i : ℚ) - (0 : ℕ)) * ((D.R.t : ℚ) + 1) ≤
          (D.hcW u τ).u ⟨r, hk'⟩ + (D.hcW u τ).e ⟨i, hi⟩ - (2 * (D.R.N i : ℚ) + D.R.t - 2 * (r : ℚ)) / 2 := by
        rw [hu, hrq]
        unfold Ranks.N
        push_cast
        linarith
      exact_mod_cast h3
    · obtain ⟨q, s, hq, hs, rfl⟩ := block_decomp D.R i r (by omega) (by omega)
      by_cases hs' : s + 1 < D.R.t + 1
      · rw [Nat.add_assoc, nuRow_block D u i hi τ q (s + 1) hq hs', nuRow_block D u i hi τ q s hq hs]
      · have hs1 : s = D.R.t := by omega
        have hq1 : q + 1 < i := by
          by_contra hcon
          have : q + 1 = i := by omega
          subst this
          unfold Ranks.N at hr
          rw [Nat.add_mul] at hr
          omega
        have hr1 : D.R.k + q * (D.R.t + 1) + s + 1 = D.R.k + (q + 1) * (D.R.t + 1) + 0 := by
          rw [Nat.add_mul]; omega
        rw [hr1, nuRow_block D u i hi τ (q + 1) 0 hq1 (by omega), nuRow_block D u i hi τ q s hq hs]
        have h1 := e_step (D.hcW u τ) q (by omega)
        have h3 : (D.hcW u τ).e ⟨i, hi⟩ - (D.hcW u τ).e ⟨q + 1, by omega⟩ - ((i : ℚ) - ((q + 1 : ℕ) : ℚ)) * ((D.R.t : ℚ) + 1) ≤
            (D.hcW u τ).e ⟨i, hi⟩ - (D.hcW u τ).e ⟨q, by omega⟩ - ((i : ℚ) - (q : ℚ)) * ((D.R.t : ℚ) + 1) := by
          push_cast
          linarith
        exact_mod_cast h3
end Formalism.BasicNotions.RowWeightLemmas
