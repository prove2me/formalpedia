-- Prove2me | solution 1 for Formalism.MainNotions.TwistedPlaces.point_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T18:14:42.589162+00:00
-- url     : https://prove2.me/submissions/05509573-ffa6-484a-ba96-808acac97cb4

import Definitions.hex_cb.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_NEqRZeroMulXPow
import Definitions.hex_c0.hex_d0.Def_Development_AutomorphicArithmetic_CyclotomicBounds_SmallSum
import Definitions.hex_37.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExportBoundOfAdmissible
import Theorems.hex_e3.hex_f4.Thm_Formalism_MainNotions_TwistedPlaces_sum_small
import Theorems.hex_af.hex_e9.Thm_Formalism_MainNotions_TwistedPlaces_one_le_U
import Theorems.hex_43.hex_99.Thm_Formalism_MainNotions_TwistedPlaces_big_le_b
import Theorems.hex_f2.hex_08.Thm_Formalism_MainNotions_TwistedPlaces_lenB_nonneg
import Theorems.hex_cb.hex_6d.Thm_Formalism_MainNotions_TwistedPlaces_bbB_nonneg
import Theorems.hex_95.hex_12.Thm_Formalism_MainNotions_TwistedPlaces_sum_exc
import Theorems.hex_4f.hex_10.Thm_Formalism_MainNotions_TwistedPlaces_sum_g
import Theorems.hex_a4.hex_07.Thm_Formalism_MainNotions_TwistedPlaces_sum_23
import Theorems.hex_11.hex_d1.Thm_Formalism_MainNotions_TwistedPlaces_sum_qd
import Theorems.hex_22.hex_a8.Thm_Formalism_MainNotions_TwistedPlaces_glob_le
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_a1.hex_5f.Thm_Formalism_HC_HostRaw_two_mem_small
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_d8.hex_2a.Thm_Formalism_MainNotions_TwistedPlaces_L_ge_one
import Theorems.hex_2a.hex_09.Thm_Formalism_MainNotions_TwistedPlaces_m_ge_one
import Theorems.hex_86.hex_49.Thm_Formalism_MainNotions_TwistedPlaces_m_le_f
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TwistedPlaces
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
variable {D : D7} (L : SizeData₂ D)
variable {C : ℝ} (hC : 0 < C) (P : ParameterChoice' D L) (hPar : ParametersPolynomiallyBounded L C P) (hL : Large L.sc.x L.sc.eps C)
include hC P hPar hL
set_option maxHeartbeats 1000000
open Classical
namespace Formalism.MainNotions.TwistedPlaces
theorem _root_.solution (tb : Tab L) (hA : AdmT L tb C P) (S : Finset ℕ) (hS : ∀ l ∈ S, l.Prime) :
    6 + UpperTheory.KStar.nuBudget D + Real.log (Formalism.MainNotions.N.hE D.host : ℝ) + Real.log (D.what₂.restRowsFiniteGroupCard : ℝ) +
      ∑ l ∈ S, Real.log l * lamG L tb C l ≤ 2000 * (C + 1) ^ 3 * (D.R.f * D.R.m * L.sc.b * large₂ L ^ 2) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hRe, hExc, -, -, -, -⟩ := hA
  have hlog0 : ∀ l : ℕ, 0 ≤ Real.log (l : ℝ) := fun l => Real.log_natCast_nonneg l
  have hRf0 : 0 ≤ C * D.R.f * D.R.m * L.sc.b * Real.log L.sc.x + C * L.sc.x ^ C * (large₂ L) ^ 2 := by
    have := Real.log_nonneg L.sc.one_lt_alt.le; have := one_le_b L
    have := Real.rpow_nonneg (x_pos L).le C; positivity
  have hG0 : 0 ≤ C * L.sc.x ^ C * L.etaSz := by
    have := Real.rpow_nonneg (x_pos L).le C; have := L.etaSz_pos; positivity
  have hqd0 : 0 ≤ 2 * C * D.R.f * D.R.m * L.sc.b := by have := one_le_b L; positivity
  have hbb0 := bbB_nonneg L hC (C := C)
  have hpt : ∀ l ∈ S, Real.log l * lamG L tb C l ≤
      (if l ∈ gset D then Real.log l * (C * L.sc.x ^ C * L.etaSz) else 0) +
      (if l ∈ D.host.small ∨ l = 3 then Real.log l * (C * D.R.f * D.R.m * L.sc.b * Real.log L.sc.x + C * L.sc.x ^ C * (large₂ L) ^ 2) else 0) +
      (if l = D.host.q ∨ l = D.host.d then Real.log l * (2 * C * D.R.f * D.R.m * L.sc.b) else 0) +
      (if l ≠ 2 ∧ l ≠ 3 ∧ (l : ℝ) ≤ lStar L then Real.log l * (bbB L C + lenB L C l) else 0) +
      (if l ∈ tb.exc ∧ lStar L < l then Real.log l * (bbB L C + lenB L C l) else 0) := by
    intro l hl
    have hp := hS l hl
    have hl2 := hp.two_le
    have hlen0 := lenB_nonneg L hC hl2 (C := C)
    have a1 : 0 ≤ (if l ∈ gset D then Real.log l * (C * L.sc.x ^ C * L.etaSz) else 0) := by
      split_ifs; exact mul_nonneg (hlog0 l) hG0; exact le_rfl
    have a2 : 0 ≤ (if l ∈ D.host.small ∨ l = 3 then Real.log l * (C * D.R.f * D.R.m * L.sc.b * Real.log L.sc.x + C * L.sc.x ^ C * (large₂ L) ^ 2) else 0) := by
      split_ifs; exact mul_nonneg (hlog0 l) hRf0; exact le_rfl
    have a3 : 0 ≤ (if l = D.host.q ∨ l = D.host.d then Real.log l * (2 * C * D.R.f * D.R.m * L.sc.b) else 0) := by
      split_ifs; exact mul_nonneg (hlog0 l) hqd0; exact le_rfl
    have a4 : 0 ≤ (if l ≠ 2 ∧ l ≠ 3 ∧ (l : ℝ) ≤ lStar L then Real.log l * (bbB L C + lenB L C l) else 0) := by
      split_ifs; exact mul_nonneg (hlog0 l) (by linarith); exact le_rfl
    have a5 : 0 ≤ (if l ∈ tb.exc ∧ lStar L < l then Real.log l * (bbB L C + lenB L C l) else 0) := by
      split_ifs; exact mul_nonneg (hlog0 l) (by linarith); exact le_rfl
    unfold lamG
    by_cases hg : l ∈ gset D
    · rw [if_pos hg, if_pos hg]; linarith
    rw [if_neg hg]
    unfold lamB
    by_cases h23 : l ∈ D.host.small ∨ l = 3
    · rw [if_pos h23, if_pos h23]; linarith
    rw [if_neg h23]
    by_cases hqd : l = D.host.q ∨ l = D.host.d
    · rw [if_pos hqd, if_pos hqd]
      have : Real.log l * (2 * C * D.R.f * D.R.m * L.sc.b) = Real.log l * (2 * C * ↑D.R.f * ↑D.R.m * L.sc.b) := rfl
      linarith
    rw [if_neg hqd]
    by_cases he : lStar L < l ∧ l ∉ tb.exc
    · rw [if_pos he, mul_zero]; linarith
    rw [if_neg he]
    have h2 : l ≠ 2 := fun h => h23 (Or.inl (by rw [h]; exact two_mem_small D))
    have h3 : l ≠ 3 := fun h => h23 (Or.inr h)
    by_cases hs : (l : ℝ) ≤ lStar L
    · have e : (if l ≠ 2 ∧ l ≠ 3 ∧ (l : ℝ) ≤ lStar L then Real.log l * (bbB L C + lenB L C l) else 0) =
          Real.log l * (bbB L C + lenB L C l) := if_pos ⟨h2, h3, hs⟩
      linarith
    · push_neg at hs
      have hx : l ∈ tb.exc := by
        by_contra hx; exact he ⟨hs, hx⟩
      have e : (if l ∈ tb.exc ∧ lStar L < l then Real.log l * (bbB L C + lenB L C l) else 0) =
          Real.log l * (bbB L C + lenB L C l) := if_pos ⟨hx, hs⟩
      linarith
  have hsumle := Finset.sum_le_sum hpt
  simp only [Finset.sum_add_distrib] at hsumle
  rw [← Finset.sum_filter, ← Finset.sum_filter, ← Finset.sum_filter, ← Finset.sum_filter, ← Finset.sum_filter] at hsumle
  have s1 := sum_g L hC P hPar hL (S.filter (fun l => l ∈ gset D)) (fun l hl => (Finset.mem_filter.1 hl).2)
  have s2 := sum_23 L hC P hPar hL (S.filter (fun l => l ∈ D.host.small ∨ l = 3)) (fun l hl => (Finset.mem_filter.1 hl).2)
  have s3 := sum_qd L hC P hPar hL (S.filter (fun l => l = D.host.q ∨ l = D.host.d)) (fun l hl => (Finset.mem_filter.1 hl).2)
  have s4 := sum_small L hC P hPar hL (S.filter (fun l => l ≠ 2 ∧ l ≠ 3 ∧ (l : ℝ) ≤ lStar L)) (fun l hl => by
    obtain ⟨hlS, h⟩ := Finset.mem_filter.1 hl
    exact ⟨hS l hlS, h.1, h.2.1, h.2.2⟩)
  have s5 := sum_exc L hC P hPar hL tb hRe hExc (S.filter (fun l => l ∈ tb.exc ∧ lStar L < l)) (fun l hl => (Finset.mem_filter.1 hl).2)
  have gl := glob_le L hC P hPar hL
  have hbig := big_le_b L hC P hPar hL
  have hm := m_ge_one D
  have hf1 : (1 : ℝ) ≤ D.R.f := (m_ge_one D).trans (m_le_f D)
  have hL1 := L_ge_one L
  have hb := one_le_b L
  set X := (D.R.f : ℝ) * D.R.m * L.sc.b * large₂ L ^ 2 with hX
  have hbX : L.sc.b ≤ X := by
    have : (1 : ℝ) ≤ D.R.f * D.R.m * large₂ L ^ 2 := by
      have : (1 : ℝ) ≤ large₂ L ^ 2 := by nlinarith
      have : (1 : ℝ) ≤ D.R.f * D.R.m := by nlinarith
      nlinarith
    rw [hX]; nlinarith
  have hU0 : 0 ≤ Ub L C ^ 18 := by have := one_le_U L hC P hPar hL; positivity
  have e2 : 8 * C * D.R.f * D.R.m * L.sc.b * large₂ L ^ 2 = 8 * C * X := by rw [hX]; ring
  have e3 : 4 * C * D.R.f * D.R.m * L.sc.b * large₂ L ^ 2 = 4 * C * X := by rw [hX]; ring
  have e4 : 1000 * (C + 1) ^ 3 * D.R.f * D.R.m * L.sc.b * large₂ L ^ 2 = 1000 * (C + 1) ^ 3 * X := by rw [hX]; ring
  have hU : (20 + 2 + 1164000) * (C + 1) ^ 2 * Ub L C ^ 18 ≤ X := by
    have : (20 + 2 + 1164000) * (C + 1) ^ 2 * Ub L C ^ 18 ≤ 4 * 10 ^ 6 * (C + 1) ^ 2 * Ub L C ^ 18 := by
      have : 0 ≤ (C + 1) ^ 2 * Ub L C ^ 18 := by positivity
      nlinarith
    linarith
  have hX0 : 0 ≤ X := by positivity
  have hK : 1000 * (C + 1) ^ 3 * X + 8 * C * X + 4 * C * X + X ≤ 2000 * (C + 1) ^ 3 * X := by
    have h1 : 1000 * (C + 1) ^ 3 + 8 * C + 4 * C + 1 ≤ 2000 * (C + 1) ^ 3 := by
      have e : (C + 1) ^ 3 = C ^ 3 + 3 * C ^ 2 + 3 * C + 1 := by ring
      have : 0 ≤ C ^ 3 := by positivity
      have : 0 ≤ C ^ 2 := by positivity
      linarith
    have h2 := mul_le_mul_of_nonneg_right h1 hX0
    linarith only [h2]
  have hsplit : (20 + 2 + 1164000) * (C + 1) ^ 2 * Ub L C ^ 18 = 20 * (C + 1) ^ 2 * Ub L C ^ 18 +
      2 * (C + 1) ^ 2 * Ub L C ^ 18 + 1164000 * (C + 1) ^ 2 * Ub L C ^ 18 := by ring
  linarith only [gl, hsumle, s1, s2, s3, s4, s5, e2, e3, e4, hU, hK, hsplit]
end Formalism.MainNotions.TwistedPlaces
