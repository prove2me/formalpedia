-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ForSecondHalf_FSSmallCountBound_proof_7d73c7aebdde
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T02:25:27.291621+00:00
-- url     : https://prove2.me/submissions/e3262472-a4fd-4618-9166-67eb43314921

import Mathlib
import Definitions.hex_15.hex_8f.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_StFSSmallCountBound
import Definitions.hex_e7.hex_57.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_FSScaled
import Definitions.hex_63.hex_df.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PScaledFSTopPos
import Definitions.hex_3d.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPerturbSemipos
import Definitions.hex_a6.hex_de.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ZcombIsConjInvariantH
import Definitions.hex_94.hex_25.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SmallSectionCountLeOfInjOn
import Definitions.hex_7f.hex_1f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PNefOnGenericOfSemipos
import Definitions.hex_a6.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PSmallGenHeightsNonneg
import Definitions.hex_3e.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PThmIUnique
import Definitions.hex_4a.hex_3a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_MoriwakiSt
import Definitions.hex_52.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_PFSSmallCountBound
import Theorems.hex_f5.hex_60.Thm_P2M_GroundTheory_Heights__Heights_ForSecondHalf_fsScaled_semipos_ad9b177cb184
import Theorems.hex_45.hex_f8.Thm_P2M_GroundTheory_Heights__Heights_ForSecondHalf_fsScaled_heightsNonneg_1a6032eed122
import Theorems.hex_af.hex_c5.Thm_P2M_GroundTheory_Heights__Heights_FSInv_AmbChart_proof_b67838553dfb
import Theorems.hex_b1.hex_6d.Thm_P2M_GroundTheory_Heights__Heights_FSInv_AmbEq_proof_db68670721ab
import Theorems.hex_5a.hex_52.Thm_P2M_GroundTheory_Heights__Heights_FSInv_AmbUnitary_proof_8be33862c49f
import Theorems.hex_e0.hex_3b.Thm_P2M_GroundTheory_Heights__Heights_FSInv_ChartIndep_proof_729208691835
import Theorems.hex_a6.hex_10.Thm_P2M_GroundTheory_Heights__Heights_FSInv_Definite_proof_2714b0b78746
import Theorems.hex_31.hex_8a.Thm_P2M_GroundTheory_Heights__Heights_FSInv_FormIntegral_proof_3d1e0087f289
import Theorems.hex_e1.hex_00.Thm_P2M_GroundTheory_Heights__Heights_FSInv_InnerSelf_proof_450b3575adbd
import Theorems.hex_09.hex_f9.Thm_P2M_GroundTheory_Heights__Heights_FSInv_LinChange_proof_367ed48aece5
import Theorems.hex_33.hex_25.Thm_P2M_GroundTheory_Heights__Heights_FSInv_Orth_proof_6e24825ca27c
import Theorems.hex_c9.hex_57.Thm_P2M_GroundTheory_Heights__Heights_FSInv_PairMk_proof_6fa8d3591794
import Theorems.hex_33.hex_7e.Thm_P2M_GroundTheory_Heights__Heights_FSInv_Parseval_proof_7870fd4f335f
import Theorems.hex_2a.hex_2d.Thm_P2M_GroundTheory_Heights__Heights_FSInv_Radial_proof_ff182e738d32
import Theorems.hex_cc.hex_a7.Thm_P2M_GroundTheory_Heights__Heights_FSInv_Sesq_proof_5b1dd4e5fcc4
import Theorems.hex_c7.hex_6d.Thm_P2M_GroundTheory_Heights__Heights_FSInv_UnitaryInv_proof_06b1ae541b9d
import Theorems.hex_2f.hex_f9.Thm_P2M_GroundTheory_Heights__Heights_ForSecondHalf_fsScaled_a_47d0e9a3573d
import Theorems.hex_b9.hex_8d.Thm_P2M_GroundTheory_Heights__Heights_FsLineLevi_proof_536c23856f50
import Theorems.hex_e3.hex_80.Thm_P2M_GroundTheory_Heights__Heights_FsLineSmooth_proof_04d97fb10246
import Theorems.hex_87.hex_3b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_G2_proof_817990bc0a7e
import Theorems.hex_cb.hex_44.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_G3_proof_d32982fffe6d
import Theorems.hex_ba.hex_d0.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_G5_proof_778fdb38237b
import Theorems.hex_6b.hex_a5.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_IntegralAgainstPositive_proof_1903558b4356
import Theorems.hex_02.hex_10.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_Mono_conj_constShift_ce8a0496e046
import Theorems.hex_01.hex_a5.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_NefOnGenericOfSemipos_proof_a7229eba716d
import Theorems.hex_28.hex_a0.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PerturbSemipos_proof_97a0ed3a5d4c
import Theorems.hex_5b.hex_1e.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_nefOnFibres_of_nonneg_f3b0ade68801
import Theorems.hex_c0.hex_84.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ScaledFSTopPos_proof_bdc3869f3594
import Theorems.hex_a8.hex_e3.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallGenHeightsNonneg_proof_b39544790e18
import Theorems.hex_17.hex_b2.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_fsH_isConjInvariantH_e1374fea78da
import Theorems.hex_89.hex_a7.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_HilbertSamuel_nefOnFibres_of_nonneg_a5cbde39236e
import Theorems.hex_f3.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_Inter_ThmIUnique_proof_f17f8e3746d5


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ForSecondHalf
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.ChartRestriction.G.AI.I2 GroundTheory.Heights₂.Heights.HilbertSamuel MvPolynomial
  Filter Topology
noncomputable section
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.ForSecondHalf
namespace FSSmallCountBound
theorem _root_.solution (hHS : MoriwakiHSStatement) : FSSmallCountBound.Statement := by
  intro K _ ι _ Ω _ y D II hII har hb C hC
  set B := fsScaled ι C with hBdef
  set F : ℝ := ((D + 1).factorial : ℝ) with hF
  have hFpos : 0 < F := by rw [hF]; exact_mod_cast Nat.factorial_pos _
  have hsemi : IsSemipositiveRel ⊥ (mCoordIdeal y) B := fsScaled_semipos _ C
  have hT := hHS K ι Ω y D B ⊥ II hII har hb bot_le hsemi
    (Mono.conj_constShift (fsH_isConjInvariantH ι) (-Real.log C))
    (ProjLine.nefOnFibres_of_nonneg _ B.a fun k => by rw [hBdef, fsScaled_a]; norm_num)
    (NefOnGenericOfSemipos.proof K ι _ ⊥ B bot_le hsemi)
    (fsScaled_heightsNonneg _ hC II hII)
  set L := II K ι (mCoordIdeal y) (D + 1) (fun _ => B) with hL
  refine ⟨(|L| + 1) / F, ?_⟩
  filter_upwards [hT.eventually (gt_mem_nhds (show L < L + 1 by linarith)), eventually_ge_atTop 1] with n hn hn1
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hm : (0 : ℝ) < (n : ℝ) ^ (D + 1) / F := by positivity
  rw [div_lt_iff₀ hm] at hn
  calc smallSectionCount (IsSmallH (mCoordIdeal y) y B) (chartLat y B.a) n
      ≤ (L + 1) * ((n : ℝ) ^ (D + 1) / F) := hn.le
    _ ≤ (|L| + 1) * ((n : ℝ) ^ (D + 1) / F) := by gcongr; exact le_abs_self L
    _ = (|L| + 1) / F * (n : ℝ) ^ (D + 1) := by ring
end FSSmallCountBound
end GroundTheory.Heights₂.Heights.ForSecondHalf
