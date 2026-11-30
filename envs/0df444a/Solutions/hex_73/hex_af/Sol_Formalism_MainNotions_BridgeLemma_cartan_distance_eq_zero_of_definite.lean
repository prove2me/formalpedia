-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.cartan_distance_eq_zero_of_definite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T06:38:43.995433+00:00
-- url     : https://prove2.me/submissions/59e7cf8b-28e2-49f5-b9b8-f386e6f94440

import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_7a.hex_0a.Def_Formalism_FlagUnipotentLattices_HalfDeltaL1Bound
import Definitions.hex_d5.hex_fe.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalFunctionIntegrableOfLocal
import Theorems.hex_8d.hex_a6.Thm_Formalism_MainNotions_BridgeLemma_cartan_distance_nonneg
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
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
attribute [local simp] Formalism.H.dualEquiv_apply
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
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData
attribute [instance] CData.hN CData.hI CData.hC CData.sN CData.sI CData.sC CData.sf
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution {n : ℕ} {ε : Fin n → Bool} (h0 : min (pOf ε) (qOf ε) = 0) (g : Formalism.REAL.UJ ε) : cartanDistance ε g = 0 := by
  have hsame : ∃ s : ℂ, s ≠ 0 ∧ ∀ a, (if ε a then (1 : ℂ) else -1) = s := by
    rcases Nat.min_eq_zero_iff.1 h0 with h | h
    · refine ⟨-1, by norm_num, fun a => ?_⟩
      have : a ∉ univ.filter fun a => ε a = true := by
        rw [Finset.card_eq_zero.1 h]; exact Finset.notMem_empty a
      have h2 : ε a ≠ true := fun hh => this (Finset.mem_filter.2 ⟨Finset.mem_univ a, hh⟩)
      simp [h2]
    · refine ⟨1, one_ne_zero, fun a => ?_⟩
      have : a ∉ univ.filter fun a => ε a = false := by
        rw [Finset.card_eq_zero.1 h]; exact Finset.notMem_empty a
      have h2 : ε a ≠ false := fun hh => this (Finset.mem_filter.2 ⟨Finset.mem_univ a, hh⟩)
      simp [h2]
  obtain ⟨s, hs, hall⟩ := hsame
  have hJ : Formalism.REAL.Jm ε = Matrix.diagonal fun _ => s := by
    unfold Formalism.REAL.Jm
    congr 1
    funext a
    exact hall a
  have hY0 : ∀ Y : Matrix (Fin n) (Fin n) ℂ, Formalism.REAL.inP ε Y → Y = 0 := by
    intro Y hY
    have h1 := hY.2
    rw [hJ] at h1
    ext i j
    have h2 := congrFun (congrFun h1 i) j
    rw [Matrix.mul_diagonal, Matrix.neg_apply, Matrix.diagonal_mul] at h2
    have h3 : (2 * s) * Y i j = 0 := by linear_combination h2
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact absurd h4 (mul_ne_zero two_ne_zero hs)
    · simpa using h4
  apply le_antisymm _ (cartan_distance_nonneg ε g)
  unfold cartanDistance
  by_cases hne : {t | ∃ k Y : Matrix (Fin n) (Fin n) ℂ, k ∈ Formalism.REAL.Kset ε ∧ Formalism.REAL.inP ε Y ∧
      umat g = k * NormedSpace.exp Y ∧ t = Real.sqrt (Formalism.REAL.hs Y)}.Nonempty
  · obtain ⟨t, k, Y, hk, hY, hg, rfl⟩ := hne
    refine le_trans (csInf_le ⟨0, ?_⟩ ⟨k, Y, hk, hY, hg, rfl⟩) ?_
    · rintro t ⟨_, Y', -, -, -, rfl⟩
      exact Real.sqrt_nonneg _
    · rw [hY0 Y hY]
      simp [Formalism.REAL.hs]
  · rw [Set.not_nonempty_iff_eq_empty.1 hne, Real.sInf_empty]
end Formalism.MainNotions.BridgeLemma
