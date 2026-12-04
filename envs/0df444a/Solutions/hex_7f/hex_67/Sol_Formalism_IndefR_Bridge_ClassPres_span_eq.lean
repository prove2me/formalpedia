-- Prove2me | solution 1 for Formalism.IndefR.Bridge.ClassPres.span_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:45:26.352589+00:00
-- url     : https://prove2.me/submissions/aeb799fc-f308-4de5-a961-e1735de3bc46

import Definitions.hex_a3.hex_05.Def_Formalism_LocalToGlobal_IndefiniteReal_Bridge
import Definitions.hex_a8.hex_9c.Def_Formalism_LocalToGlobal_IndefiniteReal_BridgeLemmas
import Theorems.hex_26.hex_61.Thm_Formalism_IndefR_Bridge_ClassPres_extMem_holds
import Theorems.hex_22.hex_de.Thm_Formalism_IndefR_Bridge_ClassPres_ext_rep
import Theorems.hex_4e.hex_04.Thm_Formalism_IndefR_Bridge_ClassPres_coef_avg
import Theorems.hex_3b.hex_80.Thm_Formalism_IndefR_Bridge_ClassPres_adForms_fixed
import Theorems.hex_11.hex_7b.Thm_Formalism_IndefR_Bridge_ClassPres_adForms_ext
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
theorem _root_.solution (P : ClassPres ι S σ ρ J χ) : Submodule.span ℂ (Set.range P.extL) = AdForms ι ρ J χ := by
  have hL : ∀ f : S.Forms, P.extL f = P.ext f := fun f => rfl
  have hle : Submodule.span ℂ (Set.range P.extL) ≤ AdForms ι ρ J χ := by
    rw [Submodule.span_le]
    rintro _ ⟨f, rfl⟩
    exact P.extMem_holds f
  refine le_antisymm hle ?_
  intro F hF
  have hw : ∀ c, ∃ β : S.ιV → ℂ, ∑ l, β l • P.coef (S.bV l) = F (P.y c) := by
    intro c
    have hmem : F (P.y c) ∈ Submodule.span ℂ (Set.range fun l => P.coef (S.bV l)) := by
      rw [P.coef_span]
      exact Submodule.mem_top
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem
    exact hmem
  choose β hβ using hw
  obtain ⟨F', hF'def⟩ : ∃ F' : G → W, F' = ∑ c, ∑ l, β c l • P.extL (clsSingle S c (S.bV l)) := ⟨_, rfl⟩
  have hF'mem : F' ∈ Submodule.span ℂ (Set.range P.extL) := by
    rw [hF'def]
    apply Submodule.sum_mem
    intro c _
    apply Submodule.sum_mem
    intro l _
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  have heq : F = F' := by
    refine P.adForms_ext hF (hle hF'mem) (fun c => ?_)
    have hz : ∀ c', c' ≠ c → ∀ l, P.extL (clsSingle S c' (S.bV l)) (P.y c) = 0 := by
      intro c' hc l
      rw [hL, P.ext_rep]
      classical
      simp [clsSingle, Pi.single_apply, hc, Ne.symm hc]
    have hs : ∀ l, P.extL (clsSingle S c (S.bV l)) (P.y c) = P.coef (clsAvg S c (S.bV l)) := by
      intro l
      rw [hL, P.ext_rep]
      simp [clsSingle]
    have hF'c : F' (P.y c) = ∑ l, β c l • P.coef (clsAvg S c (S.bV l)) := by
      rw [hF'def]
      simp only [Finset.sum_apply, Pi.smul_apply]
      rw [Finset.sum_eq_single c]
      · exact Finset.sum_congr rfl fun l _ => by rw [hs l]
      · intro c' _ hc'
        exact Finset.sum_eq_zero fun l _ => by rw [hz c' hc' l, smul_zero]
      · intro hc
        exact absurd (Finset.mem_univ c) hc
    have hwt : ((S.wt c : ℂ)) ≠ 0 := by
      have hpos : 0 < S.wt c := Fintype.card_pos
      exact_mod_cast hpos.ne'
    have hA : ((S.wt c : ℂ))⁻¹ • ∑ g : S.Gam c, (χ (stabK ι (P.stabI c g)) : ℂ) • ρ (P.stabI c g : Γ) (F (P.y c))
        = F (P.y c) := by
      rw [Finset.sum_congr rfl (fun g _ => P.adForms_fixed hF c g), Finset.sum_const, Finset.card_univ]
      change ((S.wt c : ℂ))⁻¹ • (S.wt c • F (P.y c)) = F (P.y c)
      rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hwt, one_smul]
    have hB : ∑ l, β c l • P.coef (clsAvg S c (S.bV l)) = ((S.wt c : ℂ))⁻¹ •
        ∑ g : S.Gam c, (χ (stabK ι (P.stabI c g)) : ℂ) • ρ (P.stabI c g : Γ) (∑ l, β c l • P.coef (S.bV l)) := by
      simp only [P.coef_avg, map_sum, map_smul, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun l _ => ?_
      congr 1
      ring
    rw [hF'c, hB, hβ c, hA]
  rw [heq]
  exact hF'mem
end Formalism.IndefR.Bridge.ClassPres
