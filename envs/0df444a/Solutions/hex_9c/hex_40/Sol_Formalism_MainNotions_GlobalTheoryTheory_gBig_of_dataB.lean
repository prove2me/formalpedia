-- Prove2me | solution 1 for Formalism.MainNotions.GlobalTheoryTheory.gBig_of_dataB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:31:51.739567+00:00
-- url     : https://prove2.me/submissions/678cb632-02cd-4e13-b05c-ef5b922936f6

import Definitions.hex_e2.hex_92.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsF
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Definitions.hex_9c.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_Chosen
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_de.hex_f6.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsL
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le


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
namespace Formalism.MainNotions.GlobalTheoryTheory
theorem _root_.solution (D : D7) (sc : Scale) (C0 Δ : ℝ) (w : ℕ → D.what₂.Tau → ℝ)
    (h : StandardLattice.DataB D sc C0 Δ w) : StandardLattice.GBig D := by
  obtain ⟨-, -, -, -, -, hg, -⟩ := h
  have h0 := (hg 0).1
  have hk3 : (3 : ℝ) ≤ D.R.k := by
    have := D.R.m_add_three_le_k
    exact_mod_cast (by omega : 3 ≤ D.R.k)
  have hfk : (D.R.f : ℝ) ≤ D.R.k := by
    have := D.R.f_le_k
    unfold Ranks.f Ranks.n
    exact_mod_cast this
  have hb : (1 : ℝ) ≤ sc.b := by
    have hL : 0 ≤ sc.L := (Real.rpow_pos_of_pos (by linarith [sc.one_lt_alt]) _).le
    exact Real.one_le_exp hL
  have hkb : (D.R.k : ℝ) ≤ (D.R.k : ℝ) * sc.b := le_mul_of_one_le_right (by linarith) hb
  have h1 : (D.R.k : ℝ) ^ 8 ≤ ((D.R.k : ℝ) * sc.b) ^ 8 := pow_le_pow_left₀ (by linarith) hkb 8
  have hy : (9 : ℝ) ≤ (D.R.k : ℝ) ^ 2 := by nlinarith
  have hy3 : (729 : ℝ) ≤ ((D.R.k : ℝ) ^ 2) ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 9) hy 3
    norm_num at this
    exact this
  have h2 : 729 * (D.R.k : ℝ) ^ 2 ≤ (D.R.k : ℝ) ^ 8 := by
    have : (D.R.k : ℝ) ^ 8 = ((D.R.k : ℝ) ^ 2) ^ 3 * (D.R.k : ℝ) ^ 2 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hy3 (by positivity)
  have h3 : 2 * (D.R.f : ℝ) * D.R.k + 1 < (D.host.g 0 : ℝ) := by
    have : 2 * (D.R.f : ℝ) * D.R.k ≤ 2 * (D.R.k : ℝ) ^ 2 := by nlinarith
    nlinarith
  have h4 : 2 * D.R.f * D.R.k + 1 < D.host.g 0 := by exact_mod_cast h3
  exact ⟨0, by omega⟩
end Formalism.MainNotions.GlobalTheoryTheory
