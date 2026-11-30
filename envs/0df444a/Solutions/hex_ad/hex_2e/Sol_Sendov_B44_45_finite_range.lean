-- Prove2me | solution 1 for Sendov.B44_45.finite_range
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T19:13:00.097723+00:00
-- url     : https://prove2.me/submissions/2bc0a812-8c7a-4473-815d-816f56539b8c

import Definitions.hex_06.hex_5c.Def_Sendov_FiniteRange_Batch
import Definitions.hex_c8.hex_8b.Def_Sendov_FiniteRange_PackBridge
import Definitions.hex_35.hex_67.Def_Sendov_FiniteRange_Degree44_45
import Theorems.hex_88.hex_9f.Thm_Sendov_B44_45_M_lo
import Theorems.hex_75.hex_04.Thm_Sendov_B44_45_M_hi
import Theorems.hex_fe.hex_b0.Thm_Sendov_B44_45_A_hi
import Theorems.hex_ef.hex_18.Thm_Sendov_B44_45_c_lo_nonneg
import Theorems.hex_4b.hex_fd.Thm_Sendov_B44_45_integral_lo
import Theorems.hex_00.hex_bd.Thm_Sendov_B44_45_P_pos
import Theorems.hex_62.hex_43.Thm_Sendov_R_le_batch
import Theorems.hex_51.hex_39.Thm_Sendov_alpha_le_half_M
import Theorems.hex_57.hex_a6.Thm_Sendov_gg0_length
import Theorems.hex_f1.hex_57.Thm_Sendov_gg1_length
import Theorems.hex_a7.hex_c1.Thm_Sendov_gg2_length
import Theorems.hex_19.hex_63.Thm_Sendov_l1_cons
import Theorems.hex_fb.hex_e2.Thm_Sendov_l1_nil
import Theorems.hex_0d.hex_06.Thm_Sendov_l1row_cons
import Theorems.hex_e9.hex_a8.Thm_Sendov_l1row_nil
import Theorems.hex_bb.hex_54.Thm_Sendov_npev_cons
import Theorems.hex_f8.hex_af.Thm_Sendov_npev_nil
import Theorems.hex_5a.hex_68.Thm_Sendov_pevZ_cons
import Theorems.hex_11.hex_cc.Thm_Sendov_pevZ_nil
import Theorems.hex_21.hex_34.Thm_Sendov_pev_cons
import Theorems.hex_12.hex_13.Thm_Sendov_pev_nil
import Theorems.hex_70.hex_88.Thm_Sendov_qrow_length
import Theorems.hex_a6.hex_ef.Thm_Sendov_rev_cons
import Theorems.hex_0a.hex_90.Thm_Sendov_rev_nil
import Theorems.hex_de.hex_19.Thm_Sendov_rowZ_cons
import Theorems.hex_d7.hex_11.Thm_Sendov_rowZ_length
import Theorems.hex_07.hex_c8.Thm_Sendov_rowZ_nil
import Theorems.hex_e4.hex_c8.Thm_Sendov_rscale_length
import Theorems.hex_a5.hex_31.Thm_Sendov_three_add_pos
import Theorems.hex_3a.hex_b0.Thm_Sendov_unpackN_succ
import Theorems.hex_5f.hex_ae.Thm_Sendov_unpackN_zero
import Theorems.hex_f8.hex_7a.Thm_Sendov_unpackZ_succ
import Theorems.hex_81.hex_f4.Thm_Sendov_unpackZ_zero
import Theorems.hex_17.hex_f4.Thm_Sendov_wsumZ_cons
import Theorems.hex_ea.hex_b1.Thm_Sendov_wsumZ_nil
import Theorems.hex_af.hex_e3.Thm_Sendov_wsum_cons
import Theorems.hex_af.hex_6b.Thm_Sendov_wsum_nil
attribute [local simp] Sendov.gg0_length
attribute [local simp] Sendov.gg1_length
attribute [local simp] Sendov.gg2_length
attribute [local simp] Sendov.l1_cons
attribute [local simp] Sendov.l1_nil
attribute [local simp] Sendov.l1row_cons
attribute [local simp] Sendov.l1row_nil
attribute [local simp] Sendov.npev_cons
attribute [local simp] Sendov.npev_nil
attribute [local simp] Sendov.pevZ_cons
attribute [local simp] Sendov.pevZ_nil
attribute [local simp] Sendov.pev_cons
attribute [local simp] Sendov.pev_nil
attribute [local simp] Sendov.qrow_length
attribute [local simp] Sendov.rev_cons
attribute [local simp] Sendov.rev_nil
attribute [local simp] Sendov.rowZ_cons
attribute [local simp] Sendov.rowZ_length
attribute [local simp] Sendov.rowZ_nil
attribute [local simp] Sendov.rscale_length
attribute [local simp] Sendov.unpackN_succ
attribute [local simp] Sendov.unpackN_zero
attribute [local simp] Sendov.unpackZ_succ
attribute [local simp] Sendov.unpackZ_zero
attribute [local simp] Sendov.wsumZ_cons
attribute [local simp] Sendov.wsumZ_nil
attribute [local simp] Sendov.wsum_cons
attribute [local simp] Sendov.wsum_nil



set_option autoImplicit false
set_option linter.style.longLine false
set_option maxRecDepth 4000000
open Sendov
open Sendov.B44_45
set_option maxHeartbeats 2000000
namespace Sendov.B44_45
theorem _root_.solution {n : ℕ} (h0 : 44 ≤ n) (h1 : n ≤ 45) {α : ℝ}
    (hα : 0 ≤ α) (_hα' : α ≤ 17) (hfeas : c n α ^ 2 ≤ A n α) : R n α < 1 := by
  have h3 : (0 : ℝ) < 3 + α := three_add_pos hα
  have hMn := alpha_le_half_M (n := n) (by omega) hfeas
  -- feasibility caps α at M n / 2, which for a low batch is sharper than the ambient α ≤ 17
  have hUn : α ≤ 17 := by
    have hcast : ((n : ℕ) : ℝ) ≤ (45 : ℝ) := by exact_mod_cast h1
    have hMle : M n ≤ (45 : ℝ) - 1 := by simp only [M]; linarith
    linarith [_hα']
  have hb := R_le_batch (n₀ := 44) (n := n) (n₁ := 45) (by norm_num) h0 h1 hα
    (c_lo_nonneg hα hUn) hfeas
  rw [show ((44 : ℕ) : ℝ) - 4 = 40 by norm_num] at hb
  rw [show (40 : ℝ) / 2 = ((20 : ℕ) : ℝ) by norm_num] at hb
  simp only [Real.rpow_natCast] at hb
  rw [integral_lo α hα, M_lo, M_hi, A_hi] at hb
  push_cast at hb
  have hid : (1 : ℝ) / 6 + 1 / (4 * (3 + α)) + 1 / (2 * 43) + 1 / (4 * 43 * (3 + α))
      + (1 - 2 * α / 44) ^ 2 * 45 * 44 * (45 - 2) / (4 * (3 + α))
        * (pev Nmomc α / ((Lc : ℝ) * (2 * 43 * (3 + α)) ^ 20))
      = 1 - (234355849074955263951049856572420428528087559257217338000 + 1647917825991745087828090979449220009324402935342213794192 * α + 5517259206635462357799308151379743852022400880405143709300 * α ^ 2 + 11697286850057325472448884282596125036178461096427071180160 * α ^ 3 + 17618194225546020573784427664650585416610740635319786403400 * α ^ 4 + 20046068608053045224231426681510601856273741292025591141480 * α ^ 5 + 17885461556571898483672892064956643539473640662999345701666 * α ^ 6 + 12820152657712533249363000294926617606868677915971896670240 * α ^ 7 + 7502523555651917287805352494007861019866814933742609160696 * α ^ 8 + 3622686298843516098851206612510488687148684155393129482472 * α ^ 9 + 1452571052316260978855070270500133585694231422375833061090 * α ^ 10 + 485064610274304784360415817487598469472479148412401415808 * α ^ 11 + 134868827326575807784515799657395435527619954194004227748 * α ^ 12 + 31113923159253038634767916248106358904477281041358348956 * α ^ 13 + 5912609861703141760519754094833940739302488844248812479 * α ^ 14 + 914297729950293095944937323513702712183136890515661088 * α ^ 15 + 112786258002906693411402876201621614411462995639363644 * α ^ 16 + 10715561597079704979556413609803278787797162405942296 * α ^ 17 + 719193622230655390355126847425184862615908011115060 * α ^ 18 + 14657836127065470780938993503699490899434597229512 * α ^ 19 - 34950338977013178639767569738567864677193896372240 * α ^ 20 + 1366801847725067991778952117668601561839569590900 * α ^ 21 + 4959220152208557382027853908303681091859164175 * α ^ 22 + 615471404273198116343750989411396892897296680 * α ^ 23 + 34101039377472481958974903669374217452733632 * α ^ 24 + 1034386808344405409707750019488517511355008 * α ^ 25 + 5291527796743143896670464285156657893296 * α ^ 26 - 1219504316386418556368987826914293621248 * α ^ 27 - 75185184777106907253176174218461272832 * α ^ 28 - 2739147805326680629369630717760523264 * α ^ 29 - 73210280752772515350101169959614464 * α ^ 30 - 1531828473996677645738094611644416 * α ^ 31 - 25792432980458262033466819153920 * α ^ 32 - 353823743440056079889063264256 * α ^ 33 - 3970096169377863374039531520 * α ^ 34 - 36356947826301657371639808 * α ^ 35 - 269616704004970519658496 * α ^ 36 - 1596209219881105096704 * α ^ 37 - 7373431975900938240 * α ^ 38 - 25626639771107328 * α ^ 39 - 63065268682752 * α ^ 40 - 98008301568 * α ^ 41 - 72351744 * α ^ 42) / (30972068525792759965739480222844093512456083008 * (3 + α) ^ 21) := by
    simp only [pev, Lc, Nmomc]
    push_cast
    field_simp
    ring
  rw [hid] at hb
  have hP := P_pos hα hUn
  have hq : 0 < (234355849074955263951049856572420428528087559257217338000 + 1647917825991745087828090979449220009324402935342213794192 * α + 5517259206635462357799308151379743852022400880405143709300 * α ^ 2 + 11697286850057325472448884282596125036178461096427071180160 * α ^ 3 + 17618194225546020573784427664650585416610740635319786403400 * α ^ 4 + 20046068608053045224231426681510601856273741292025591141480 * α ^ 5 + 17885461556571898483672892064956643539473640662999345701666 * α ^ 6 + 12820152657712533249363000294926617606868677915971896670240 * α ^ 7 + 7502523555651917287805352494007861019866814933742609160696 * α ^ 8 + 3622686298843516098851206612510488687148684155393129482472 * α ^ 9 + 1452571052316260978855070270500133585694231422375833061090 * α ^ 10 + 485064610274304784360415817487598469472479148412401415808 * α ^ 11 + 134868827326575807784515799657395435527619954194004227748 * α ^ 12 + 31113923159253038634767916248106358904477281041358348956 * α ^ 13 + 5912609861703141760519754094833940739302488844248812479 * α ^ 14 + 914297729950293095944937323513702712183136890515661088 * α ^ 15 + 112786258002906693411402876201621614411462995639363644 * α ^ 16 + 10715561597079704979556413609803278787797162405942296 * α ^ 17 + 719193622230655390355126847425184862615908011115060 * α ^ 18 + 14657836127065470780938993503699490899434597229512 * α ^ 19 - 34950338977013178639767569738567864677193896372240 * α ^ 20 + 1366801847725067991778952117668601561839569590900 * α ^ 21 + 4959220152208557382027853908303681091859164175 * α ^ 22 + 615471404273198116343750989411396892897296680 * α ^ 23 + 34101039377472481958974903669374217452733632 * α ^ 24 + 1034386808344405409707750019488517511355008 * α ^ 25 + 5291527796743143896670464285156657893296 * α ^ 26 - 1219504316386418556368987826914293621248 * α ^ 27 - 75185184777106907253176174218461272832 * α ^ 28 - 2739147805326680629369630717760523264 * α ^ 29 - 73210280752772515350101169959614464 * α ^ 30 - 1531828473996677645738094611644416 * α ^ 31 - 25792432980458262033466819153920 * α ^ 32 - 353823743440056079889063264256 * α ^ 33 - 3970096169377863374039531520 * α ^ 34 - 36356947826301657371639808 * α ^ 35 - 269616704004970519658496 * α ^ 36 - 1596209219881105096704 * α ^ 37 - 7373431975900938240 * α ^ 38 - 25626639771107328 * α ^ 39 - 63065268682752 * α ^ 40 - 98008301568 * α ^ 41 - 72351744 * α ^ 42) / (30972068525792759965739480222844093512456083008 * (3 + α) ^ 21) := div_pos hP (by positivity)
  linarith
end Sendov.B44_45
