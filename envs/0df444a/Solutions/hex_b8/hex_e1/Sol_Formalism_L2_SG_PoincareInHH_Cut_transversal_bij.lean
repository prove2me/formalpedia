-- Prove2me | solution 1 for Formalism.L2.SG.PoincareInHH.Cut.transversal_bij
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T18:54:53.475366+00:00
-- url     : https://prove2.me/submissions/5aeace98-7710-477a-8c2e-7fe6bc661da2

import Mathlib
import Definitions.hex_4c.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_PoincareInHH
import Definitions.hex_a1.hex_fc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_WuDecay
import Definitions.hex_5f.hex_68.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHCut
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
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open scoped InnerProductSpace TensorProduct Classical ENNReal NNReal
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.L2.SG.PoincareInHH.Cut
variable {G : Type*} [Group G]
namespace Formalism.L2.SG.PoincareInHH.Cut
theorem _root_.solution (Γ S : Subgroup G) (D D' : Set G)
    (hD : FoldBound.IsRightTransversal Γ S D) (hD' : FoldBound.IsRightTransversal Γ S D') :
    ∃ e : D ≃ D', ∀ δ : D, ∃ s ∈ S, (δ : G) = s * (e δ : G) := by
  classical
  have back : ∀ (E E' : Set G), FoldBound.IsRightTransversal Γ S E →
      FoldBound.IsRightTransversal Γ S E' → ∀ δ : E, ∃ p : S × E', ((p.1 : G) * (p.2 : G)) = δ :=
    fun E E' hE hE' δ => (hE'.2 δ (hE.1 δ.2)).exists
  have inv : ∀ (E E' : Set G) (hE : FoldBound.IsRightTransversal Γ S E)
      (hE' : FoldBound.IsRightTransversal Γ S E') (δ : E),
      (back E' E hE' hE (back E E' hE hE' δ).choose.2).choose.2 = δ := by
    intro E E' hE hE' δ
    have hp : (((back E E' hE hE' δ).choose.1 : G) * ((back E E' hE hE' δ).choose.2 : G)) = δ :=
      (back E E' hE hE' δ).choose_spec
    have hq : (((back E' E hE' hE (back E E' hE hE' δ).choose.2).choose.1 : G) *
        ((back E' E hE' hE (back E E' hE hE' δ).choose.2).choose.2 : G)) =
        ((back E E' hE hE' δ).choose.2 : G) :=
      (back E' E hE' hE (back E E' hE hE' δ).choose.2).choose_spec
    have h1 : (((((back E E' hE hE' δ).choose.1 *
        (back E' E hE' hE (back E E' hE hE' δ).choose.2).choose.1 : S)) : G) *
        ((back E' E hE' hE (back E E' hE hE' δ).choose.2).choose.2 : G)) = δ := by
      rw [Subgroup.coe_mul, mul_assoc, hq, hp]
    have h2 : (((1 : S) : G) * ((δ : E) : G)) = δ := by simp
    have := (hE.2 δ (hE.1 δ.2)).unique (y₁ := (_, _)) (y₂ := ((1 : S), δ)) h1 h2
    exact congrArg Prod.snd this
  refine ⟨⟨fun δ => (back D D' hD hD' δ).choose.2, fun δ => (back D' D hD' hD δ).choose.2,
    fun δ => inv D D' hD hD' δ, fun δ => inv D' D hD' hD δ⟩, fun δ => ?_⟩
  exact ⟨_, ((back D D' hD hD' δ).choose.1).2, ((back D D' hD hD' δ).choose_spec).symm⟩
end Formalism.L2.SG.PoincareInHH.Cut
