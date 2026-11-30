-- Prove2me | solution 1 for Formalism.MainNotions.Lnk.size_windows_of_thick_set
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:32:22.850216+00:00
-- url     : https://prove2.me/submissions/9a16a4f7-a55a-4eb4-9569-be5e1b49e9a4

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_48.hex_95.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_GaloisMapComplexConjugation
import Definitions.hex_7d.hex_4e.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_JointDModelAppliesUnitLattice
import Definitions.hex_e4.hex_41.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_SubThreeMulLogTwoLe
import Definitions.hex_1f.hex_c1.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SumLogPrimeFactorsLe
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Theorems.hex_6c.hex_8a.Thm_Formalism_MainNotions_Lnk_numN_at
import Theorems.hex_32.hex_f8.Thm_Formalism_MainNotions_Lnk_ev_pow_le_exp
import Theorems.hex_7e.hex_e6.Thm_Formalism_MainNotions_Lnk_ev_two_le_rpow
import Theorems.hex_a9.hex_b0.Thm_Formalism_MainNotions_Lnk_winP
import Theorems.hex_4a.hex_4c.Thm_Formalism_MainNotions_Lnk_winE
import Theorems.hex_72.hex_7d.Thm_Formalism_MainNotions_Lnk_fam_eps_pos
import Theorems.hex_95.hex_0c.Thm_Formalism_MainNotions_Lnk_ev_loglog
import Theorems.hex_f3.hex_d2.Thm_P2M_Formalism_MainNotions_Lnk_winN__e65a12d6d9ec
import Theorems.hex_76.hex_4b.Thm_Formalism_MainNotions_Lnk_size_window_at_five

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Lnk
open Formalism.BasicNotions
namespace Formalism.MainNotions.Lnk
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) (hT2 : ThickSetEventually Fm) : WinF Fm := by
  intro c6 hc6
  have h0 : 0 < eps := fam_eps_pos Fm
  obtain ⟨aT, hT2⟩ := hT2
  set CT : ℝ := max Fm.CT2 0 + 1 with hCTdef
  have hCT0 : 0 < CT := by have := le_max_right Fm.CT2 0; linarith
  have hCTle : Fm.CT2 ≤ CT := by have := le_max_left Fm.CT2 0; linarith
  set ka : ℝ := min (eps / 2) (eps ^ 2 / (12 * CT ^ 2)) with hkadef
  have hka0 : 0 < ka := lt_min (by positivity) (by positivity)
  have hka1 : ka ≤ eps / 2 := min_le_left _ _
  have hka2 : 12 * ka * CT ^ 2 ≤ eps ^ 2 := by
    have h := min_le_right (eps / 2) (eps ^ 2 / (12 * CT ^ 2))
    rw [← hkadef, le_div_iff₀ (by positivity)] at h
    linarith
  obtain ⟨a1, h1⟩ := ev_pow_le_exp 1 (eps / 3) 5 one_pos (by positivity)
  obtain ⟨a3, h3⟩ := ev_pow_le_exp c6 (eps / 8) 7 hc6 (by positivity)
  obtain ⟨a4, h4⟩ := ev_pow_le_exp 1 eps 9 one_pos h0
  obtain ⟨a5, h5⟩ := ev_pow_le_exp (1 / 2) eps 5 (by norm_num) h0
  obtain ⟨a6, h6⟩ := ev_two_le_rpow (eps - (eps / 5 + eps / 100)) (by linarith)
  obtain ⟨a7, h7⟩ := ev_loglog ka hka0
  refine ⟨5, Fm.x1 + 3 + |a1| + |a3| + |a4| + |a5| + |a6| + |a7| + |aT|, by norm_num, fun x hx i => ?_⟩
  have hpos := Fm.one_lt_family_threshold
  have n1 := abs_nonneg a1
  have n3 := abs_nonneg a3
  have n4 := abs_nonneg a4
  have n5 := abs_nonneg a5
  have n6 := abs_nonneg a6
  have n7 := abs_nonneg a7
  have nT := abs_nonneg aT
  have hx1 : Fm.x1 < x := by linarith
  have hx3 : 3 ≤ x := by linarith
  have hone : 1 ≤ x := by linarith
  have b1 : x ≥ a1 := by linarith [le_abs_self a1]
  have b3 : x ≥ a3 := by linarith [le_abs_self a3]
  have b4 : x ≥ a4 := by linarith [le_abs_self a4]
  have b5 : x ≥ a5 := by linarith [le_abs_self a5]
  have b6 : x ≥ a6 := by linarith [le_abs_self a6]
  have b7 : x ≥ a7 := by linarith [le_abs_self a7]
  have bT : x ≥ aT := by linarith [le_abs_self aT]
  have hsx := Fm.L_x x i hx1
  have hse := Fm.L_eps x i
  have hX : XL (Fm.L x i).sc c6 := by
    unfold XL
    rw [hsx, hse]
    exact ⟨hx3, h1 x b1 hone, h3 x b3 hone, h4 x b4 hone, h5 x b5 hone, h6 x b6⟩
  have hS := Fm.sizes x hx1 i
  have hNum := numN_at (Fm.params x hx1 i) hS (by rw [hsx]; exact hx3)
  obtain ⟨sN, sM, sK, -, -, -, sQD, -, -, -, -, -, sLw, -⟩ := hS
  have hLa := winE sN sQD hX.1 hX.2.2.2.2.1 hX.2.2.2.2.2
  refine size_window_at_five (Fm.params x hx1 i) sN sM sK hLa (winP sQD) hNum.1 ?_ c6 hX
  exact winN' (hT2 x bT i) sN sLw CT ka (by rw [Fm.secondConstant_eq x i]; exact hCTle) hCT0 (by rw [hse]; exact hka1)
    (by rw [hse]; exact hka2) hX.1 (by rw [hsx]; exact h7 x b7)
end Formalism.MainNotions.Lnk
