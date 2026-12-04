-- Prove2me | solution 1 for Formalism.IndefR.principalLevelFrame.isotF_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T15:42:11.329314+00:00
-- url     : https://prove2.me/submissions/a99780e2-79a7-477d-9240-5bb1a51f0c3e

import Definitions.hex_af.hex_c2.Def_Formalism_LocalToGlobal_IndefiniteReal_CompZeroOfOrth
import Definitions.hex_81.hex_38.Def_Formalism_LocalToGlobal_IndefiniteReal_IsotInLeOfIntw
import Theorems.hex_1b.hex_b2.Thm_Formalism_IndefR_principalLevelFrame_iSupIndep_of_orth
import Theorems.hex_2c.hex_e1.Thm_Formalism_IndefR_principalLevelFrame_isotL_iso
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
open NumberField IsDedekindDomain
open Formalism.L2.Theta
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.principalLevelFrame
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [local instance] Formalism.IndefR.principalLevelFrame.instCMHostF
variable {D : Formalism.BasicNotions.D7} {n : ℕ}
variable {Y W : Formalism.BasicNotions.TH.HSp D} {SpY SpW : D.what₂.Tau → SPar}
variable (θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ))
open Classical
namespace Formalism.IndefR.principalLevelFrame
theorem _root_.solution (PY : RowPsi Y n) (MY : Mult.DSModel Y SpY) (JY : Bool → Set (GA D Y)) (χY : Bool → GA D Y → ℂ)
    (eY : Bool → (GA D Y → ℂ) →ₗ[ℂ] (GA D Y → ℂ)) (PW : RowPsi W n) (MW : Mult.DSModel W SpW) (JW : Set (GA D W))
    (χW : GA D W → ℂ) (eW : (GA D W → ℂ) →ₗ[ℂ] (GA D W → ℂ)) {μ : Measure (GA D W)} {𝓕 : Set (GA D W)}
    (hD : IsotDecomp θ PW MW JW χW eW μ 𝓕)
    (hp : PeterssonHilbertSpace.IsHermPos (Mult.goodPart θ MW JW χW eW) (Mult.ipM MW μ 𝓕))
    (hocc : ∀ π, isotL θ PW MW JW χW eW π ≠ ⊥ → ∃ σ : FTR θ PY MY JY χY eY, (rowRepR θ σ).Iso π) :
    IsotF θ PY MY JY χY eY PW MW JW χW eW := by
  unfold IsotF
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  have hle : ∀ π, isotL θ PW MW JW χW eW π ≤ Mult.goodPart θ MW JW χW eW := fun π => by
    unfold isotL
    exact inf_le_left
  constructor
  · refine iSupIndep_of_orth hp _ ?_
    intro σ σ' hne x hx y hy
    refine hD.2 (rowRepR θ σ) (rowRepR θ σ') ?_ x hx y hy
    intro hiso
    apply hne
    exact Quotient.out_equiv_out.1 hiso
  · have hmap : ∀ σ : FTR θ PY MY JY χY eY,
        ((isotL θ PW MW JW χW eW (rowRepR θ σ)).comap (Mult.goodPart θ MW JW χW eW).subtype).map
          (Mult.goodPart θ MW JW χW eW).subtype = isotL θ PW MW JW χW eW (rowRepR θ σ) := fun σ => by
      rw [Submodule.map_comap_subtype]
      exact inf_eq_right.2 (hle _)
    have hGle : Mult.goodPart θ MW JW χW eW ≤
        (⨆ σ : FTR θ PY MY JY χY eY,
          (isotL θ PW MW JW χW eW (rowRepR θ σ)).comap (Mult.goodPart θ MW JW χW eW).subtype).map
          (Mult.goodPart θ MW JW χW eW).subtype := by
      rw [Submodule.map_iSup]
      simp only [hmap]
      rw [hD.1]
      refine iSup_le fun π => ?_
      by_cases h0 : isotL θ PW MW JW χW eW π = ⊥
      · rw [h0]
        exact bot_le
      · obtain ⟨σ, hσ⟩ := hocc π h0
        rw [← isotL_iso θ PW MW JW χW eW hσ]
        exact le_iSup (fun σ => isotL θ PW MW JW χW eW (rowRepR θ σ)) σ
    rw [eq_top_iff]
    intro x _
    obtain ⟨y, hy, hxy⟩ := hGle x.2
    have h2 : (y : Mult.MMap MW) = x := hxy
    have h3 : y = x := Subtype.ext h2
    rw [← h3]
    exact hy
end Formalism.IndefR.principalLevelFrame
