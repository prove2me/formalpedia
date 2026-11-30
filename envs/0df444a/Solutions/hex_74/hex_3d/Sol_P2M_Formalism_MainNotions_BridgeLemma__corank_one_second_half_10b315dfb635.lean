-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__corank_one_second_half_10b315dfb635
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:30:26.103509+00:00
-- url     : https://prove2.me/submissions/07a71b95-b543-4b84-ac24-1c4414398f57

import Definitions.hex_1d.hex_d8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsOneC
import Definitions.hex_a0.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsOneD
import Theorems.hex_f2.hex_20.Thm_P2M_Formalism_MainNotions_BridgeLemma__corank_one_pair_count_733aec08f042
import Theorems.hex_ac.hex_51.Thm_P2M_Formalism_MainNotions_BridgeLemma__twoLabelCount_mul_amplitude_le_60c95be9eb2a
import Theorems.hex_67.hex_5d.Thm_P2M_Formalism_MainNotions_BridgeLemma__labelPairConstant_nonneg_18f0a2c2f7de
import Theorems.hex_a6.hex_67.Thm_P2M_Formalism_MainNotions_BridgeLemma__twoLabelCount_comm_8124ff102f0c
import Theorems.hex_1c.hex_10.Thm_Formalism_MainNotions_BridgeLemma_aT_nonneg
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_4e.hex_89.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_Zr_spec_642ea893f120
import Theorems.hex_25.hex_78.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_massRows_nonneg_a164b255232d
import Theorems.hex_4d.hex_d5.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_nd_size_212fce02eee5
import Theorems.hex_a2.hex_07.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_nd_term_474af3d632a3
import Theorems.hex_3f.hex_a8.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_one_le_sizeZ_6d1e12115eed
import Theorems.hex_50.hex_95.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_wP_sum_f489c667fdf1
import Theorems.hex_55.hex_13.Thm_P2M_Formalism_MainNotions_BridgeLemma__small_term_amplitude_le_03f274c49ebe
import Theorems.hex_d1.hex_a3.Thm_P2M_Formalism_MainNotions_BridgeLemma__weighted_sum_le_of_fibre_counts_870b3d973adf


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
theorem _root_.solution (h : rows_Hyps Y C' Cl Cg cb Cu cT CT C0 A c Cpr Ca C2 Ch δ δm q)
    (hSW : UnitaryVolumeMass.stSW D large₂ u u' C' Cl Cg cb Cu cT CT C0 A c) (hC4 : UnitaryVolumeMass.PartnerCountBound D large₂ u u' C' Cl Cg cb Cu cT CT C0 A c)
    (hF : rowsSingleFibre X Y) (hF' : wordPairTermSingleFibre X Y) (h7 : VanishingOnXAndXPlus.adm7 D large₂ C' Cl Cg cb Cu cT CT C0)
    (hδ2 : δ ≤ 1 / 2) (hδm0 : 0 ≤ δm) (hδm : δm ≤ 1 / 4) (hCa : 0 ≤ Ca) (hCak : (max Ca 1) ^ 3 ≤ D.R.k)
    (hq1 : 12 * (c * (D.R.rS : ℝ) ^ 2) + C2 * (D.R.m : ℝ) ^ 2 / 2 + |C2 * (D.R.m : ℝ) ^ 4| +
      12 * ((D.R.rS : ℝ) + 1) ^ 2 ≤ (q : ℝ) / ((D.R.rS : ℝ) + 1))
    (S : Finset (D.s.Pair u u'))
    (hS : ∀ p ∈ S, (clsOne p ∧ D.s.relevant (D.s.pfst p) ∧ D.s.relevant (D.s.psnd p)) ∧ IsSmallTerm Y (D.s.psnd p)) :
    ∑ p ∈ S, wP X p ≤ massRows D Y.F0 Y.what₂ * dimPi (hc := D.hcW) u *
      (labelPairConstant D large₂ u u' c C2 Ch δ C0 * rows_Phi D large₂ c Ch ^ 2) := by
  have sp1 : ∀ p ∈ S, ZEquiv (termGramMatrix X (D.s.pfst p)) (termReducedGramMatrix Y h.hH h.hHH (D.s.pfst p)) ∧
      wordPairGramGood X u u' large₂ c (termReducedGramMatrix Y h.hH h.hHH (D.s.pfst p)) := fun p hp =>
    rows_Zr_spec Y h.hH h.hHH _ (hS p hp).1.1.1 (hS p hp).1.2.1
  have sp2 : ∀ p ∈ S, ZEquiv (termGramMatrix X (D.s.psnd p)) (termReducedGramMatrix Y h.hH h.hHH (D.s.psnd p)) ∧
      wordPairGramGood X u u' large₂ c (termReducedGramMatrix Y h.hH h.hHH (D.s.psnd p)) := fun p hp =>
    rows_Zr_spec Y h.hH h.hHH _ (hS p hp).1.1.2.1 (hS p hp).1.2.2
  have key := weighted_sum_le_of_fibre_counts S (fun p => X.wRow p) (fun p => aT X (D.s.pfst p) / Real.sqrt (dimPi (hc := D.hcW) u))
    (fun p => aT X (D.s.psnd p) / Real.sqrt (dimPi (hc := D.hcW) u)) (fun p => termReducedGramMatrix Y h.hH h.hHH (D.s.pfst p))
    (fun p => termReducedGramMatrix Y h.hH h.hHH (D.s.psnd p)) (massRows D Y.F0 Y.what₂) (labelPairConstant D large₂ u u' c C2 Ch δ C0)
    (rows_Phi D large₂ c Ch) (fun x y => twoLabelCount D large₂ u u' c x y)
    (rows_al D large₂ u u' c C2 Ch δ q) (smallTermAmplitude D large₂ u u' c C2 Ch δ C0 q)
    (fun Z => sizeZ D large₂.sc.b Ch Z ^ (-(12 * ((D.R.rS : ℝ) + 1) ^ 2)))
    (rows_massRows_nonneg Y) (labelPairConstant_nonneg Y h)
    (fun p _ => (X.wRow_pos p).le) (fun p _ => div_nonneg (aT_nonneg _ _) (Real.sqrt_nonneg _))
    (fun p hp => rows_nd_term Y h _ (hS p hp).1.1.1 (hS p hp).1.2.1)
    (fun p hp => small_term_amplitude_le Y h h7 hδ2 hδm0 hδm hCa hCak _ (hS p hp).1.1.2.1 (hS p hp).1.2.2 (hS p hp).2)
    (by
      rintro x y ⟨p1, hp1, rfl⟩ ⟨p2, hp2, rfl⟩ S' hS' hl
      refine corank_one_pair_count Y h hSW hC4 hF hF' _ _ (sp1 p1 hp1).2 (sp2 p2 hp2).2 S' fun p hp => ?_
      refine ⟨(hS p (hS' hp)).1.1, (hS p (hS' hp)).1.2.1, (hS p (hS' hp)).1.2.2, ?_, ?_⟩
      · rw [← (hl p hp).1]; exact (sp1 p (hS' hp)).1
      · rw [← (hl p hp).2]; exact (sp2 p (hS' hp)).1)
    (by
      rintro x y ⟨p1, hp1, rfl⟩ ⟨p2, hp2, rfl⟩
      have := twoLabelCount_mul_amplitude_le Y h hq1 _ _ (sp2 p2 hp2).2 (sp1 p1 hp1).2
      rw [twoLabelCount_comm] at this
      rw [mul_comm (rows_al D large₂ u u' c C2 Ch δ q _), mul_comm (sizeZ D large₂.sc.b Ch (termReducedGramMatrix Y h.hH h.hHH (D.s.pfst p1)) ^ _)]
      exact this)
    (fun x => Real.sqrt_nonneg _) (fun x => Real.sqrt_nonneg _)
    (fun x => Real.rpow_nonneg (le_trans zero_le_one (rows_one_le_sizeZ _ _ _)) _)
    (fun 𝒵 h𝒵 => rows_nd_size Y h 𝒵 fun Z hZ => by obtain ⟨p, hp, rfl⟩ := h𝒵 Z hZ; exact (sp1 p hp).2)
    (fun 𝒵 h𝒵 => rows_nd_size Y h 𝒵 fun Z hZ => by obtain ⟨p, hp, rfl⟩ := h𝒵 Z hZ; exact (sp2 p hp).2)
  rw [rows_wP_sum h.hdim S]
  calc dimPi (hc := D.hcW) u * _
      ≤ dimPi (hc := D.hcW) u * (massRows D Y.F0 Y.what₂ * (labelPairConstant D large₂ u u' c C2 Ch δ C0 * rows_Phi D large₂ c Ch ^ 2)) :=
        mul_le_mul_of_nonneg_left key h.hdim.le
    _ = _ := by ring
end Formalism.MainNotions.BridgeLemma₂
