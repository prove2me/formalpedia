-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Level.SRat.nrat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:26:36.013918+00:00
-- url     : https://prove2.me/submissions/7990240c-73c0-4858-b1f0-4869b467dd9a

import Mathlib
import Definitions.hex_34.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHAlg
import Definitions.hex_e7.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LevelSubgroupCharacterUnitary
import Definitions.hex_59.hex_de.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LevelCore
import Definitions.hex_fc.hex_98.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_PsiTrCore
import Definitions.hex_d7.hex_a0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_DdTraceCore
import Definitions.hex_02.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HermitianETransportInvariant
import Theorems.hex_af.hex_67.Thm_Formalism_L2_SG_Pf_Level_HGL_coe
import Theorems.hex_cd.hex_51.Thm_Formalism_L2_SG_Pf_Level_Hm_e
import Theorems.hex_44.hex_dc.Thm_Formalism_L2_SG_Pf_Level_levi_fixes_z
import Theorems.hex_2d.hex_2e.Thm_Formalism_L2_SG_Pf_Level_inv_fix
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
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
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.PoincareInHH.Cut
open scoped InnerProductSpace TensorProduct Classical ENNReal NNReal
open Matrix
set_option linter.dupNamespace false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Level
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D} {u : D.what₂.Word}
namespace Formalism.L2.SG.Pf.Level
namespace SRat
theorem _root_.solution {G G' : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E} (h : SRat (u := u) G G') :
    NRat (X := X) (u := u) (G * (((HGL h)⁻¹ : GL (Fin X.B.I.n) X.B.I.E) : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E)) := by
  set Hi := (((HGL h)⁻¹ : GL (Fin X.B.I.n) X.B.I.E) : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E)
  have hiH : Hi * Hm (X := X) (u := u) G = 1 := by
    rw [← HGL_coe h]; simp [Hi]
  have hHi : Hm (X := X) (u := u) G * Hi = 1 := by
    rw [← HGL_coe h]; simp [Hi]
  have hie : ∀ a, Hi *ᵥ X.eR a = X.eR a := fun a => inv_fix hiH (Hm_e a)
  have hiz : Hi *ᵥ X.zR u = X.zR u := inv_fix hiH levi_fixes_z
  refine ⟨fun a => ?_, ?_, fun y hy => ?_⟩
  · have e : (G * Hi - 1) *ᵥ X.eR a = (G - 1) *ᵥ X.eR a := by
      rw [sub_mulVec, sub_mulVec, one_mulVec, ← mulVec_mulVec, hie]
    rw [e]; exact h.c1 a
  · have e : (G * Hi - 1) *ᵥ X.zR u = (G - 1) *ᵥ X.zR u := by
      rw [sub_mulVec, sub_mulVec, one_mulVec, ← mulVec_mulVec, hiz]
    rw [e, spL_range]; exact h.c2
  · set y₁ := Hi *ᵥ y
    have hy1 : Hm (X := X) (u := u) G *ᵥ y₁ = y := by rw [mulVec_mulVec, hHi, one_mulVec]
    have he1 : ∀ a, hE X (X.eR a) y₁ = 0 := fun a => by
      rw [← h.hE_H (X.eR a) y₁, Hm_e, hy1]; exact hy a
    set w := PW X u y₁
    set b := y₁ - PW X u y₁
    have e : (G * Hi - 1) *ᵥ y = (G *ᵥ w - PW X u (G *ᵥ w)) + (G - 1) *ᵥ b := by
      have h1 : (G * Hi - 1) *ᵥ y = G *ᵥ y₁ - y := by rw [sub_mulVec, one_mulVec, ← mulVec_mulVec]
      rw [h1]
      have h2 : y = PW X u (G *ᵥ w) + b := by rw [← hy1, Hm_mulVec, Hf]
      have h3 : y₁ = w + b := by simp only [w, b]; abel
      rw [h2, sub_mulVec, one_mulVec]
      nth_rewrite 1 [h3]
      rw [mulVec_add]; abel
    rw [e]
    refine add_mem (h.sub_PW_mem w (fun a => hE_e_PW X u a y₁) (hE_z_PW X u y₁)) ?_
    rw [show b = y₁ - PW X u y₁ from rfl, sub_PW]
    simp only [he1, zero_smul, Finset.sum_const_zero, add_zero, mulVec_add, mulVec_sum, mulVec_smul]
    refine add_mem (Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_)
    · exact Submodule.span_mono (Set.image_subset_range _ _) (h.c1 c)
    · rw [spL_range]; exact h.c2
end SRat
end Formalism.L2.SG.Pf.Level
