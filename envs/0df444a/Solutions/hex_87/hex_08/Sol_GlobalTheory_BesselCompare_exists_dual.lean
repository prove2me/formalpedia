-- Prove2me | solution 1 for GlobalTheory.BesselCompare.exists_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T16:09:13.379135+00:00
-- url     : https://prove2.me/submissions/074d3f90-df69-47f6-bced-c53fd7029d4d

import Mathlib
import Definitions.hex_c8.hex_bb.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedBessel
import Definitions.hex_10.hex_d8.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_BesselDatum
import Definitions.hex_cc.hex_90.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_BesselPeriodPositionOneEqZero
import Definitions.hex_0c.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MemberDatumOfFlagTie
import Theorems.hex_9c.hex_7a.Thm_GlobalTheory_BesselCompare_exists_rep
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.IndefiniteRowSideFullHecke.BesselData
open scoped TensorProduct
open GlobalTheory GlobalTheory.BesselCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {A B : HSp D} {ι : A.V →ₗ[D.host.E] B.V}
namespace GlobalTheory.BesselCompare
theorem _root_.solution (hι : HSpace.IsIsomEmb A B ι) {ρ : ℕ} (e : Fin ρ → B.V) (z : B.V)
    (hli : LinearIndependent D.host.E e) (ee : ∀ i j, B.hT (e i) (e j) = 0) (eA : ∀ i x, B.hT (ι x) (e i) = 0)
    (ez : ∀ i, B.hT z (e i) = 0) (zA : ∀ x, B.hT z (ι x) = 0) (zz : B.hT z z ≠ 0) :
    ∃ f : Fin ρ → B.V, (∀ i j, B.hT (f i) (f j) = 0) ∧ (∀ i j, B.hT (f j) (e i) = if i = j then 1 else 0) ∧
      (∀ i x, B.hT (f i) (ι x) = 0) ∧ ∀ i, B.hT (f i) z = 0 := by
  have sw : ∀ x y : B.V, B.hT y x = star (B.hT x y) := fun x y => hT_swap rfl
  have h1 : ∀ j, ∃ g : B.V, (∀ i, B.hT g (e i) = if i = j then 1 else 0) ∧ (∀ x, B.hT g (ι x) = 0) ∧ B.hT g z = 0 := by
    intro j
    obtain ⟨l, hl⟩ := LinearMap.exists_extend ((Finsupp.lapply j).comp hli.repr)
    have hl' : ∀ i, l (e i) = if i = j then 1 else 0 := fun i => by
      have := LinearMap.congr_fun hl ⟨e i, Submodule.subset_span ⟨i, rfl⟩⟩
      simp only [LinearMap.comp_apply, Submodule.subtype_apply, Finsupp.lapply_apply] at this
      rw [this, hli.repr_eq_single i _ rfl, Finsupp.single_apply]
    obtain ⟨v, hv⟩ := exists_rep B l
    obtain ⟨w, hw⟩ := exists_rep A (l.comp ι)
    have zA' : ∀ x, B.hT (ι x) z = 0 := fun x => by rw [sw, zA, star_zero]
    refine ⟨v - ι w - star (l z / B.hT z z) • z, fun i => ?_, fun x => ?_, ?_⟩
    · simp [hv, hl', eA, ez]
    · simp [hv, hι w x, hw, zA]
    · simp [hv, zA', zz, starRingEnd_apply]
  choose g hge hgA hgz using h1
  have heg : ∀ i j, B.hT (e i) (g j) = if i = j then 1 else 0 := fun i j => by
    rw [sw, hge]; split_ifs <;> simp
  have eA' : ∀ i x, B.hT (e i) (ι x) = 0 := fun i x => by rw [sw, eA, star_zero]
  have ez' : ∀ i, B.hT (e i) z = 0 := fun i => by rw [sw, ez, star_zero]
  refine ⟨fun j => g j - ∑ l, ((1 / 2 : D.host.E) * B.hT (g l) (g j)) • e l, fun i j => ?_, fun i j => ?_,
    fun i x => ?_, fun i => ?_⟩
  · have h2 : star (2 : D.host.E) = 2 := by simp
    simp [map_sum, LinearMap.sum_apply, hge, heg, ee, starRingEnd_apply, ← sw, h2]
    ring
  · simp [map_sum, LinearMap.sum_apply, hge, ee]
  · simp [map_sum, LinearMap.sum_apply, hgA, eA']
  · simp [map_sum, LinearMap.sum_apply, hgz, ez']
end GlobalTheory.BesselCompare
