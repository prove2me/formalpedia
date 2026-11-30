-- Prove2me | solution 1 for GlobalTheory.IwaInt.haarSub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T02:05:31.559129+00:00
-- url     : https://prove2.me/submissions/78d5d1b3-d622-4fe0-9050-0f192f6b7f8f

import Mathlib
import Definitions.hex_64.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InstSecondCountableSub
import Definitions.hex_31.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralEquivariantLeftInvariant
import Theorems.hex_8c.hex_f5.Thm_GlobalTheory_IwaInt_exists_measure_of_linear_chart
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_80.hex_1b.Thm_GlobalTheory_IwaInt_crd_emb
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
open MeasureTheory Matrix GlobalTheory.Dec GlobalTheory.IwaInt
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.IwaInt
open Formalism.REAL
variable {n : ℕ}
namespace GlobalTheory.IwaInt
theorem _root_.solution (p : Fin n × Fin n × Bool → Prop) [DecidablePred p] (Γ : Subgroup (Matrix (Fin n) (Fin n) ℂ)ˣ)
    [MeasurableSpace Γ] [BorelSpace Γ]
    (hΓ : ∀ g : Γ, emb p (crd p g.1.1) = g.1.1)
    (hmul : ∀ x y, emb p (crd p x) = x → emb p (crd p y) = y → emb p (crd p (x * y)) = x * y)
    (hopen : IsOpen {v | ∃ g : Γ, g.1.1 = emb p v}) :
    ∃ μ : Measure Γ, SigmaFinite μ ∧ μ ≠ 0 ∧ μ.IsMulLeftInvariant ∧
      ∀ b : Γ, μ = ENNReal.ofReal |LinearMap.det (Rc p b.1.1) / LinearMap.det (Lc p b.1.1)| •
        Measure.map (fun x => x * b) μ := by
  have hcc : Continuous (crd p) := LinearMap.continuous_of_finiteDimensional _
  have hce : Continuous (emb p) := LinearMap.continuous_of_finiteDimensional _
  have hval : Topology.IsEmbedding (fun g : Γ => g.1.1) :=
    isEmbedding_val.comp Topology.IsEmbedding.subtypeVal
  have hA : ∀ v, emb p (crd p (emb p v)) = emb p v := fun v => by rw [crd_emb]
  refine exists_measure_of_linear_chart Γ {t // p t} (fun g => crd p g.1.1) (fun g => Lc p g.1.1) (fun g => Rc p g.1.1) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · refine ⟨Topology.IsEmbedding.of_comp (hcc.comp hval.continuous) hce ?_, ?_⟩
    · convert hval using 1
      funext g
      exact hΓ g
    · convert hopen using 1
      ext v
      constructor
      · rintro ⟨g, rfl⟩
        exact ⟨g, (hΓ g).symm⟩
      · rintro ⟨g, hg⟩
        exact ⟨g, by simp only [hg, crd_emb]⟩
  · intro x y
    simp [Lc, hΓ]
  · intro x y
    simp [Rc, hΓ]
  · refine LinearMap.ext fun v => ?_
    simp [Lc, crd_emb]
  · refine LinearMap.ext fun v => ?_
    simp [Rc, crd_emb]
  · intro x y
    refine LinearMap.ext fun v => ?_
    simp [Lc, hmul _ _ (hΓ y) (hA v), mul_assoc]
  · intro x y
    refine LinearMap.ext fun v => ?_
    simp [Rc, hmul _ _ (hA v) (hΓ x), mul_assoc]
  · classical
    simp only [← LinearMap.det_toMatrix']
    refine Continuous.matrix_det (continuous_matrix fun s t => ?_)
    simp only [LinearMap.toMatrix'_apply, Lc, LinearMap.comp_apply, LinearMap.mulLeft_apply]
    exact (continuous_apply s).comp (hcc.comp (hval.continuous.mul continuous_const))
end GlobalTheory.IwaInt
