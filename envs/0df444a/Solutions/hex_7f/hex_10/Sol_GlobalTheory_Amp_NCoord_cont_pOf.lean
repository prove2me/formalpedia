-- Prove2me | solution 1 for GlobalTheory.Amp.NCoord.cont_pOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:35:42.899793+00:00
-- url     : https://prove2.me/submissions/5e7bb7e3-7e32-4e60-ba51-3f6ae5416150

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_6a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicLeviEmbeddingHomomorphismProperties
import Definitions.hex_68.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructure
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_96.hex_21.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentLeviRadicalCoordsHomeomorph
import Theorems.hex_3b.hex_72.Thm_GlobalTheory_Amp_NCoord_idx_cases
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_06.hex_ac.Thm_GlobalTheory_Amp_Rad_herm_Hb
import Theorems.hex_5c.hex_20.Thm_GlobalTheory_Amp_Rad_pEl_ee
import Theorems.hex_10.hex_c7.Thm_GlobalTheory_Amp_Rad_pEl_es
import Theorems.hex_71.hex_e0.Thm_GlobalTheory_Amp_Rad_pEl_ew
import Theorems.hex_00.hex_a5.Thm_GlobalTheory_Amp_Rad_pEl_se
import Theorems.hex_b4.hex_a3.Thm_GlobalTheory_Amp_Rad_pEl_ss
import Theorems.hex_bf.hex_0d.Thm_GlobalTheory_Amp_Rad_pEl_sw
import Theorems.hex_0a.hex_b0.Thm_GlobalTheory_Amp_Rad_pEl_we
import Theorems.hex_7c.hex_7d.Thm_GlobalTheory_Amp_Rad_pEl_ws
import Theorems.hex_69.hex_1f.Thm_GlobalTheory_Amp_Rad_pEl_ww
import Theorems.hex_82.hex_9a.Thm_GlobalTheory_Amp_UEmb_idx_cases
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


section
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
namespace GlobalTheory.Amp.NCoord
variable {k r : ℕ}
private theorem continuous_skewM_apply {X : Type*} [TopologicalSpace X] {s : X → UT r → ℂ} {t : X → Fin r → ℝ}
    (hs : Continuous s) (ht : Continuous t) (a b : Fin r) : Continuous fun x => skewM (s x) (t x) a b := by
  by_cases h1 : a < b
  · simp only [skewM, dif_pos h1]
    exact (continuous_apply _).comp hs
  by_cases h2 : b < a
  · simp only [skewM, dif_neg h1, dif_pos h2]
    exact ((continuous_apply _).comp hs).star.neg
  · simp only [skewM, dif_neg h1, dif_neg h2]
    exact (Complex.continuous_ofReal.comp ((continuous_apply a).comp ht)).mul continuous_const
private theorem continuous_herm_Hb {X : Type*} [TopologicalSpace X] {f g : X → Fin (k + 1) → ℂ}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun x => herm (Hb k) (f x) (g x) := by
  simp only [Rad.herm_Hb]
  exact continuous_finsetSum _ fun j _ =>
    ((continuous_apply j).comp hg).star.mul (continuous_const.mul ((continuous_apply j).comp hf))
end GlobalTheory.Amp.NCoord
end
end

set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.NCoord
variable {k r : ℕ}
namespace GlobalTheory.Amp.NCoord
theorem _root_.solution (k r : ℕ) : Continuous (pOf k r) := by
  refine continuous_matrix fun i j => ?_
  have hB : ∀ a, Continuous fun q : PPar k r => q.1 a := fun a => (continuous_apply a).comp continuous_fst
  have hs : Continuous fun q : PPar k r => q.2.1 := continuous_fst.comp continuous_snd
  have ht : Continuous fun q : PPar k r => q.2.2 := continuous_snd.comp continuous_snd
  rcases idx_cases i with ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
  rcases idx_cases j with ⟨b, rfl⟩ | ⟨b, rfl⟩ | ⟨b, rfl⟩ <;>
  simp only [pOf, Rad.pEl_ee, Rad.pEl_ew, Rad.pEl_es, Rad.pEl_we, Rad.pEl_ww, Rad.pEl_ws,
    Rad.pEl_se, Rad.pEl_sw, Rad.pEl_ss]
  all_goals first
    | exact continuous_const
    | exact (((continuous_apply b).comp (hB a)).star.mul continuous_const).neg
    | exact (continuous_skewM_apply hs ht a b).sub ((continuous_herm_Hb (hB b) (hB a)).div_const 2)
    | exact (continuous_apply a).comp (hB b)
end GlobalTheory.Amp.NCoord
