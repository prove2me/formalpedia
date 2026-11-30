-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WaveAll.asmEx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T00:43:56.470071+00:00
-- url     : https://prove2.me/submissions/8fc41e38-80cf-41fd-ba78-61b6bb392d3b

import Mathlib
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Definitions.hex_2c.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveSolutionExistence
import Theorems.hex_d7.hex_01.Thm_GlobalTheory_CompanionTheory_WaveAll_mul_mem_GLs
import Theorems.hex_46.hex_76.Thm_GlobalTheory_CompanionTheory_WaveAll_wave_sub
import Theorems.hex_09.hex_58.Thm_GlobalTheory_CompanionTheory_WaveAll_cut_eq_one
import Theorems.hex_02.hex_57.Thm_GlobalTheory_CompanionTheory_WaveAll_cutSec_mem
import Theorems.hex_f8.hex_44.Thm_GlobalTheory_CompanionTheory_WaveAll_cutSec_cpt
import Theorems.hex_7d.hex_fe.Thm_GlobalTheory_CompanionTheory_WaveAll_glue
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
open MeasureTheory Matrix
open scoped ContDiff Topology
open PositivityTheory.RgBcC
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveAll
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.WaveAll
theorem _root_.solution : AsmEx := by
  intro hL hR hS hC n E f hf
  obtain ⟨c₀, hc₀⟩ := hS n
  set c := max c₀ 0 with hc
  have hc0 : 0 ≤ c := le_max_right _ _
  have speed : ∀ u, IsWave E u → ∀ t : ℝ, ∀ x ∈ GLs n,
      (∀ y ∈ GLs n, lg y ≤ c * (1 + |t|) → u 0 (x * y) = 0) → u t x = 0 := fun u hu t x hx h =>
    hc₀ E u hu t x hx fun y hy hly => h y hy
      (hly.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
  have hex : ∀ N : ℕ, ∃ u, IsWave E u ∧ ∀ g ∈ GLs n, u 0 g = cutSec (N : ℝ) f g := fun N =>
    hC n E _ (cutSec_mem hL hf N) (cutSec_cpt _ f)
  choose U hU hU0 using hex
  have hst : ∀ (N M : ℕ) (t : ℝ), ∀ x ∈ GLs n, lg x + c * (1 + |t|) ≤ N → lg x + c * (1 + |t|) ≤ M →
      U N t x = U M t x := by
    intro N M t x hx hN hM
    refine sub_eq_zero.1 (speed _ (wave_sub hR (hU N) (hU M)) t x hx fun y hy hly => ?_)
    have hxy := mul_mem_GLs hx hy
    have hsub := (hL n).1 x hx y hy
    simp only [Pi.sub_apply, hU0 N _ hxy, hU0 M _ hxy, cutSec]
    rw [cut_eq_one (by linarith), cut_eq_one (by linarith), sub_self]
  obtain ⟨u, hu, hUu⟩ := glue hL c U hU hst
  refine ⟨u, hu, fun g hg => ?_⟩
  have hlg : lg g + c * (1 + |(0 : ℝ)|) ≤ (⌈lg g + c * (1 + |(0 : ℝ)|)⌉₊ : ℕ) := Nat.le_ceil _
  rw [hUu _ 0 g hg hlg, hU0 _ g hg]
  simp only [abs_zero, add_zero, mul_one] at hlg
  simp only [cutSec]
  rw [cut_eq_one (by simp only [abs_zero, add_zero, mul_one]; linarith), one_smul]
end GlobalTheory.CompanionTheory.WaveAll
