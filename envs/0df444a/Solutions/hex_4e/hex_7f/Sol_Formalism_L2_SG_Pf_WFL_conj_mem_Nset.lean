-- Prove2me | solution 1 for Formalism.L2.SG.Pf.WFL.conj_mem_Nset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:34:48.691806+00:00
-- url     : https://prove2.me/submissions/dee32c34-c8ae-403f-b542-d99a9f2d3c5e

import Mathlib
import Definitions.hex_67.hex_1d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SettingBlocks
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_91.hex_56.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_NumericSettingWithGapSatisfiable
import Definitions.hex_b7.hex_dd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_WuDecayPf
import Definitions.hex_70.hex_95.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_BesselFrame
import Theorems.hex_5e.hex_a8.Thm_Formalism_L2_SG_Pf_WFL_eI_val
import Theorems.hex_97.hex_74.Thm_Formalism_L2_SG_Pf_WFL_wI_val
import Theorems.hex_13.hex_5a.Thm_Formalism_L2_SG_Pf_WFL_colQ_eI
import Theorems.hex_bb.hex_e4.Thm_Formalism_L2_SG_Pf_WFL_colQ_wI
import Theorems.hex_79.hex_e0.Thm_Formalism_L2_SG_Pf_WFL_colQ_wI_last
import Theorems.hex_ff.hex_e4.Thm_Formalism_L2_SG_Pf_WFL_conj_mem_UH
import Theorems.hex_9b.hex_dd.Thm_Formalism_L2_SG_Pf_WFL_Qi_mulVec_col
import Theorems.hex_f6.hex_3b.Thm_Formalism_L2_SG_Pf_WFL_bvec_apply
import Theorems.hex_69.hex_93.Thm_Formalism_L2_SG_Pf_WFL_conj_apply
import Theorems.hex_75.hex_cd.Thm_Formalism_L2_SG_Pf_WFL_coord_span_zero
import Theorems.hex_8b.hex_ff.Thm_Formalism_L2_SG_Pf_WFL_Qi_e
import Theorems.hex_3b.hex_31.Thm_Formalism_L2_SG_Pf_WFL_Qi_e_apply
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
open Matrix MeasureTheory Formalism.L2.SG.HidaSetting Formalism.QuantumDeterminants
open scoped InnerProductSpace
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.WFL
variable {k r : ℕ}
variable {ε : Fin (2 * r + k + 1) → Bool} {e f : Fin r → Fin (2 * r + k + 1) → ℂ}
  {wf : Fin k → Fin (2 * r + k + 1) → ℂ} {z0 : Fin (2 * r + k + 1) → ℂ}
namespace Formalism.L2.SG.Pf.WFL
theorem _root_.solution (hF : IsFrameJ ε e f wf z0) {z : Fin (2 * r + k + 1) → ℂ}
    (hz0 : ∃ t : ℂ, z0 = t • z) {n : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ}
    (hU : nᴴ * Formalism.REAL.Jm ε * n = Formalism.REAL.Jm ε) (hN : InN ε e z n) :
    Qi ε e f wf z0 * n * Qm e f wf z0 ∈ Nset k r := by
  refine ⟨conj_mem_UH hF hU, ?_, ?_⟩
  · intro a i hai
    rw [conj_apply, colQ_eI]
    obtain ⟨y, hy, hny⟩ : ∃ y ∈ spanLt e a.val, n *ᵥ e a = e a + y :=
      ⟨(n - 1) *ᵥ e a, hN.1.1 a, by rw [Matrix.sub_mulVec, Matrix.one_mulVec]; abel⟩
    rw [hny, Matrix.mulVec_add, Pi.add_apply, Qi_e hF, bvec_apply]
    have h0 : (Qi ε e f wf z0 *ᵥ y) i = 0 := by
      refine coord_span_zero i _ ?_ hy
      rintro x ⟨b, hb, rfl⟩
      refine Qi_e_apply hF b i ?_
      intro h; have := congrArg Fin.val h; rw [eI_val] at this; simp only [Set.mem_setOf_eq] at hb; omega
    rw [h0, add_zero]
  · intro i j hj1 hj2 hi
    obtain ⟨c, rfl⟩ : ∃ c : Fin (k + 1), j = wI k r c := ⟨⟨j.val - r, by omega⟩, Fin.ext (by rw [wI_val]; simp only; omega)⟩
    rw [conj_apply]
    have hperp : ∀ a, hJ ε (e a) (colQ e f wf z0 (wI k r c)) = 0 := by
      intro a
      by_cases hck : c.val < k
      · rw [colQ_wI _ _ _ _ _ hck, hF.ew]
      · rw [colQ_wI_last _ _ _ _ _ (by have := c.isLt; omega), hF.ez]
    obtain ⟨y, hy, hny⟩ : ∃ y ∈ spanLt e r, n *ᵥ colQ e f wf z0 (wI k r c) = colQ e f wf z0 (wI k r c) + y :=
      ⟨(n - 1) *ᵥ colQ e f wf z0 (wI k r c), hN.2 _ hperp, by rw [Matrix.sub_mulVec, Matrix.one_mulVec]; abel⟩
    rw [hny, Matrix.mulVec_add, Pi.add_apply, Qi_mulVec_col hF, bvec_apply]
    have h0 : (Qi ε e f wf z0 *ᵥ y) i = 0 := by
      refine coord_span_zero i _ ?_ hy
      rintro x ⟨b, hb, rfl⟩
      refine Qi_e_apply hF b i ?_
      intro h; have := congrArg Fin.val h; rw [eI_val] at this; have := b.isLt; omega
    rw [h0, add_zero]
end Formalism.L2.SG.Pf.WFL
