-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__rows_nd_count_26eb5aa868a3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:23:16.813918+00:00
-- url     : https://prove2.me/submissions/1949e434-cbd8-498c-99a4-7cf54f904d5f

import Definitions.hex_f4.hex_60.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsLab
import Definitions.hex_07.hex_1f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsND
import Theorems.hex_68.hex_0e.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_thmA_nd_890c1cb01cdb
import Theorems.hex_b5.hex_72.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_DeZ_nonneg_1f823e78f332
import Theorems.hex_25.hex_78.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_massRows_nonneg_a164b255232d
import Theorems.hex_ce.hex_d8.Thm_Formalism_HermitianLatticeCounting_Final_LatticeSumBounds_deNonDegBound
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_8e.hex_17.Thm_P2M_Formalism_MainNotions_BridgeLemma__gramProductG0_equiv_invariant_48b8da2a4125
import Theorems.hex_68.hex_f2.Thm_P2M_Formalism_MainNotions_BridgeLemma__gramProductG0_le_height_41702daac88f
import Theorems.hex_d0.hex_d3.Thm_P2M_Formalism_MainNotions_BridgeLemma__gramProductG0_pos_436500dd4bb1
import Theorems.hex_2f.hex_42.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_DetGeOne_of_91babdfb0e1b
import Theorems.hex_f0.hex_bf.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_RelZ_inv_58a101ef5301
import Theorems.hex_fb.hex_25.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_RelZ_term_439abeb07ed6
import Theorems.hex_f5.hex_1e.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_c3B_nonneg_cbb37232d753
import Theorems.hex_7a.hex_45.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_count_f72e42390387
import Theorems.hex_23.hex_dc.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_one_le_HHZ_b7a3e2a78e25
import Theorems.hex_52.hex_fb.Thm_P2M_Formalism_MainNotions_BridgeLemma__two_le_gg_of_count_hypotheses_42c126c4a580


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticeCounting Formalism.MainNotions.BridgeLemma
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {large₂ : SizeData₂ D} {X : TermTie D} {u u' : D.what₂.Word} {C1 : ℝ} (Y : LoopTie D large₂ X u u' C1)
variable {C' Cl Cg cb Cu cT CT C0 A c Cpr Ca C2 Ch δ δm : ℝ} {q : ℕ}
namespace Formalism.MainNotions.BridgeLemma₂
theorem _root_.solution (h : rows_Hyps Y C' Cl Cg cb Cu cT CT C0 A c Cpr Ca C2 Ch δ δm q) (s : ℕ) (hs : 2 ≤ s)
    (hsk : s ≤ D.R.k) (x y : GramM D) (gx : wordPairGramGood X u u' large₂ c x) (gy : wordPairGramGood X u u' large₂ c y)
    (S' : Finset (D.s.Pair u u'))
    (hS : ∀ p ∈ S', clsND X s p ∧ ZEquiv (termGramMatrix X (D.s.pfst p)) x ∧ ZEquiv (termGramMatrix X (D.s.psnd p)) y) :
    ∑ p ∈ S', X.wRow p ≤ massRows D Y.F0 Y.what₂ * wordSublatticeTripleBound D large₂ u c x y s (rows_DeZ D u u' s x y) := by
  have hg2 := two_le_gg_of_count_hypotheses h.hH.1
  have hDe0 := rows_DeZ_nonneg D (by linarith) u u' s x y
  by_cases hne : S'.Nonempty
  · obtain ⟨p₀, hp₀⟩ := hne
    have hDe_of : ∀ p ∈ S', pairDeterminant X p ≤ rows_DeZ D u u' s x y := by
      intro p hp
      obtain ⟨⟨hG1, hG2, hs0, hnd⟩, e1, e2⟩ := hS p hp
      have h' := rows_thmA_nd Y h.hThA h.hH.2.1 h.hG0 p hG1 hG2 (by rw [hs0]; exact hs) hnd
      rw [hs0, ← gramProductG0_equiv_invariant e1, ← gramProductG0_equiv_invariant e2] at h'
      exact h'
    have h1 : 1 ≤ rows_DeZ D u u' s x y :=
      le_trans (rows_DetGeOne_of h.hH.2.1 p₀ (hS p₀ hp₀).1.1 (hS p₀ hp₀).1.2.1) (hDe_of p₀ hp₀)
    have h2 : rows_DeZ D u u' s x y ≤ (HHZ D large₂.sc.b c x * HHZ D large₂.sc.b c y) ^ (3 : ℝ) := by
      have := (Formalism.HermitianLatticeCounting.Final.LatticeSumBounds.deNonDegBound D.R.f s (gg D) (wordPairGramProduct D u u' x) (wordPairGramProduct D u u' y)
        (HHZ D large₂.sc.b c x) (HHZ D large₂.sc.b c y) hg2 (gramProductG0_pos Y h.hH.1 h.hT gx).le
        (gramProductG0_pos Y h.hH.1 h.hT gy).le (gramProductG0_le_height Y h.hH h.hHH h.hT gx)
        (gramProductG0_le_height Y h.hH h.hHH h.hT gy) (rows_one_le_HHZ D large₂ h.hc x) (rows_one_le_HHZ D large₂ h.hc y)).2
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact this
    obtain ⟨t1, hG1, hr1, hE1, _⟩ := gx
    obtain ⟨t2, hG2, hr2, hE2, _⟩ := gy
    refine rows_count Y h.hH h.hC3 x y (rows_RelZ_inv hE1 (rows_RelZ_term X t1 hG1 hr1))
      (rows_RelZ_inv hE2 (rows_RelZ_term X t2 hG2 hr2)) s hs hsk _ h1 h2
      (rows_c3B_nonneg D large₂ u h.hc x y s hDe0) _ ?_
    intro p hp
    exact ⟨(hS p hp).1.1, (hS p hp).1.2.1, (hS p hp).2.1, (hS p hp).2.2, (hS p hp).1.2.2.1, hDe_of p hp⟩
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.sum_empty]
    exact mul_nonneg (rows_massRows_nonneg Y) (rows_c3B_nonneg D large₂ u h.hc x y s hDe0)
end Formalism.MainNotions.BridgeLemma₂
