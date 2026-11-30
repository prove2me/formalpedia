-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.invariant_projection_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T13:12:25.526345+00:00
-- url     : https://prove2.me/submissions/bb90cb68-9737-45fd-a5cc-cc763273b4e0

import Definitions.hex_6f.hex_44.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_HomLatticeDividedPowerStable
import Definitions.hex_73.hex_0b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_InvariantProjectionRangeTrivial
import Theorems.hex_00.hex_b2.Thm_Formalism_MainNotions_G_GLWeightTheory_isotypic_zero_killed_by_operators
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_c0.hex_47.Thm_Formalism_MainNotions_G_GLWeightTheory_homRepresentation_apply
import Theorems.hex_95.hex_3d.Thm_Formalism_MainNotions_G_GLWeightTheory_mem_weightSp_iff_diagonal_apply
import Theorems.hex_43.hex_ca.Thm_Formalism_MainNotions_G_GLWeightTheory_restrictRepresentation_coe
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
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
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.homRepresentation_apply
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.restrictRepresentation_coe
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
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution (D : Formalism.BasicNotions.D7) (h2 : adm2 D) : InvariantProjectionExists :=  by
  intro n K V _ _ _ _ _ E hE
  set Inv : Submodule K V := ⨅ a, ⨅ b, LinearMap.ker (E a b) with hInvdef
  have hInvmem : ∀ x, x ∈ Inv ↔ ∀ a b, E a b x = 0 := by
    intro x
    simp [Inv, Submodule.mem_iInf]
  have hInvS : ∀ a b, ∀ x ∈ Inv, E a b x ∈ Inv := by
    intro a b x hx
    rw [(hInvmem x).mp hx a b]
    exact Inv.zero_mem
  obtain ⟨W', hc, hW'⟩ := h2 K V n E hE Inv hInvS
  refine ⟨Inv.projection W' hc, ?_⟩
  have hPE : ∀ c d y, Inv.projection W' hc (E c d y) = 0 := by
    intro c d y
    have hy := Submodule.projection_add_projection_eq_self hc y
    rw [← hy, map_add, (hInvmem _).mp (Submodule.projection_apply_mem hc y) c d, zero_add]
    exact (Submodule.projection_apply_eq_zero_iff hc).mpr
      (hW' c d _ (Submodule.projection_apply_mem hc.symm y))
  unfold IsInvProj IsIsoProj
  refine ⟨fun x hx => ?_, fun mu hmu x hx => ?_⟩
  · exact Submodule.projection_apply_of_mem_left hc ((hInvmem x).mpr (fun a b => isotypic_zero_killed_by_operators E hE x hx a b))
  · have hle : isoSub E mu ≤ LinearMap.ker (Inv.projection W' hc) := by
      unfold isoSub
      rw [Submodule.span_le]
      rintro y ⟨u, hu, v, hv, rfl⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker]
      have hQ : u = 1 ∨ ∀ z, Inv.projection W' hc (u z) = 0 := by
        have hu' : u ∈ Submonoid.closure (Set.range fun ab : Fin n × Fin n => E ab.1 ab.2) := hu
        clear hu
        induction hu' using Submonoid.closure_induction with
        | mem y hy =>
          obtain ⟨⟨c, d⟩, rfl⟩ := hy
          exact Or.inr (hPE c d)
        | one => exact Or.inl rfl
        | mul y z _ _ hy hz =>
          rcases hy with rfl | hy
          · rw [one_mul]
            exact hz
          · right
            intro w
            exact hy (z w)
      rcases hQ with rfl | hQ
      · obtain ⟨c, hc0⟩ : ∃ c, mu c ≠ 0 := by
          by_contra hcon
          push Not at hcon
          exact hmu (funext hcon)
        have hvw := (mem_weightSp_iff_diagonal_apply E mu v).mp hv.2.1 c
        have hK : (mu c : K) ≠ 0 := Int.cast_ne_zero.mpr hc0
        have hv' : v = ((mu c : K))⁻¹ • E c c v := by
          rw [hvw, smul_smul, inv_mul_cancel₀ hK, one_smul]
        rw [Module.End.one_apply, hv', map_smul, hPE, smul_zero]
      · exact hQ v
    exact hle hx
end Formalism.MainNotions.G.GLWeightTheory
