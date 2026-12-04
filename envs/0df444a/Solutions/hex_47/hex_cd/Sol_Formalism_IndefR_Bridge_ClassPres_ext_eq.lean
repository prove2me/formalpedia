-- Prove2me | solution 1 for Formalism.IndefR.Bridge.ClassPres.ext_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:14:35.156171+00:00
-- url     : https://prove2.me/submissions/bb92d268-63ad-46cb-a9ab-990c46b564e7

import Definitions.hex_a3.hex_05.Def_Formalism_LocalToGlobal_IndefiniteReal_Bridge
import Definitions.hex_a8.hex_9c.Def_Formalism_LocalToGlobal_IndefiniteReal_BridgeLemmas
import Theorems.hex_4e.hex_ce.Thm_Formalism_IndefR_Bridge_ClassPres_decC_eq
import Theorems.hex_86.hex_ba.Thm_Formalism_IndefR_Bridge_ClassPres_coef_fixed
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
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
open NumberField
noncomputable section
namespace Formalism.IndefR.Bridge
open Formalism.L2.DIV
section Avg
variable {K : Type} [Field K] [NumberField K] [StarRing K]
end Avg
namespace ClassPres
variable {G Γ : Type} [Group G] [Group Γ] {ι : Γ →* G}
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {S : CSD K} {σ : K →+* ℂ} {ρ : Γ →* Module.End ℂ W} {J : Subgroup G} {χ : J →* ℂˣ}
  (P : ClassPres ι S σ ρ J χ)
private theorem eq_decG_mul_y_decC_mul_decK (h : G) : h = ι (P.decG h) * P.y (P.decC h) * (P.decK h : G) :=
  (P.reps h).exists.choose_spec.choose_spec.choose_spec
private theorem coef_smul_eq_of_double_coset_eq (f : S.Forms) (γ γ' : Γ) (c : S.Cl) (k k' : J)
    (hs : ι γ * P.y c * (k : G) = ι γ' * P.y c * (k' : G)) :
    (χ k' : ℂ) • ρ γ' (P.coef ((f : S.Cl → S.V) c)) = (χ k : ℂ) • ρ γ (P.coef ((f : S.Cl → S.V) c)) := by
  have e2 : (P.y c)⁻¹ * ι (γ'⁻¹ * γ) * P.y c = (k' : G) * (k : G)⁻¹ := by
    rw [map_mul, map_inv]
    calc (P.y c)⁻¹ * ((ι γ')⁻¹ * ι γ) * P.y c
        = (P.y c)⁻¹ * (ι γ')⁻¹ * (ι γ * P.y c * (k : G)) * (k : G)⁻¹ := by group
      _ = (P.y c)⁻¹ * (ι γ')⁻¹ * (ι γ' * P.y c * (k' : G)) * (k : G)⁻¹ := by rw [hs]
      _ = (k' : G) * (k : G)⁻¹ := by group
  have hmem : γ'⁻¹ * γ ∈ stab ι J (P.y c) := by
    rw [mem_stab, e2]
    exact J.mul_mem k'.2 (J.inv_mem k.2)
  have hK : stabK ι (⟨γ'⁻¹ * γ, hmem⟩ : stab ι J (P.y c)) = k * k'⁻¹ := by
    apply Subtype.ext
    show ((P.y c)⁻¹ * ι (γ'⁻¹ * γ) * P.y c)⁻¹ = ((k * k'⁻¹ : J) : G)
    rw [e2]
    simp
  have hfix : (χ (k * k'⁻¹) : ℂ) • ρ (γ'⁻¹ * γ) (P.coef ((f : S.Cl → S.V) c)) =
      P.coef ((f : S.Cl → S.V) c) := by
    have h1 := P.coef_fixed f c ⟨γ'⁻¹ * γ, hmem⟩
    rw [hK] at h1
    exact h1
  have hχ : χ k' * χ (k * k'⁻¹) = χ k := by
    rw [map_mul, map_inv, mul_comm (χ k), mul_inv_cancel_left]
  conv_lhs => rw [← hfix]
  rw [map_smul, smul_smul, ← Units.val_mul, hχ]
  congr 1
  show (ρ γ' * ρ (γ'⁻¹ * γ)) (P.coef _) = _
  rw [← map_mul, mul_inv_cancel_left]
end ClassPres
end Formalism.IndefR.Bridge
noncomputable section
namespace Formalism.IndefR.Bridge
section
variable {G Γ : Type} [Group G] [Group Γ] {ι : Γ →* G}
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
end
end Formalism.IndefR.Bridge
noncomputable section
namespace Formalism.IndefR.Bridge
section IPV
variable {G Γ : Type} [Group G] [Group Γ] {ι : Γ →* G}
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
variable {ρ : Γ →* Module.End ℂ W} {J : Subgroup G} {χ : J →* ℂˣ}
variable {I : Type} [Fintype I] {y : I → G}
end IPV
end Formalism.IndefR.Bridge
end
end
end
end

set_option autoImplicit false
open NumberField
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.Bridge
open Formalism.L2.DIV
open Formalism.IndefR.Bridge.ClassPres
variable {G Γ : Type} [Group G] [Group Γ] {ι : Γ →* G}
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {S : CSD K} {σ : K →+* ℂ} {ρ : Γ →* Module.End ℂ W} {J : Subgroup G} {χ : J →* ℂˣ}
  (P : ClassPres ι S σ ρ J χ)
namespace Formalism.IndefR.Bridge.ClassPres
theorem _root_.solution (f : S.Forms) (γ : Γ) (c : S.Cl) (k : J) :
    P.ext f (ι γ * P.y c * k) = (χ k : ℂ) • ρ γ (P.coef ((f : S.Cl → S.V) c)) := by
  have hc := P.decC_eq γ c k
  have hs := eq_decG_mul_y_decC_mul_decK P (ι γ * P.y c * k)
  unfold ClassPres.ext
  rw [hc] at hs ⊢
  exact coef_smul_eq_of_double_coset_eq P f γ _ c k _ hs
end Formalism.IndefR.Bridge.ClassPres
