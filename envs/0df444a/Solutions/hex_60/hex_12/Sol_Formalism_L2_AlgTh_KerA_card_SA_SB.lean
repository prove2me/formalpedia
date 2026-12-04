-- Prove2me | solution 1 for Formalism.L2.AlgTh.KerA.card_SA_SB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T16:38:56.328479+00:00
-- url     : https://prove2.me/submissions/4c5a89e1-0772-47e1-9cb8-20ea4c61787f

import Definitions.hex_9e.hex_a5.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_KernelIndexForm
import Definitions.hex_53.hex_51.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_XiConn
import Definitions.hex_e1.hex_29.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_DvdOfNormIntCastLt
import Definitions.hex_c1.hex_17.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_CardTwoSidedQuotient
import Theorems.hex_da.hex_91.Thm_Formalism_ELL_FormalGroupPointsTorsion_key
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_ed.hex_1e.Thm_Formalism_FG_FormalGroupCoefficients_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_b0.hex_da.Thm_Formalism_FrobeniusOrbits_Principal_sum_comm
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_82.hex_7f.Thm_Formalism_G_LogP_hs2
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_13.hex_72.Thm_Formalism_InvariantFactorPaths_G7_GramFrameCompositionLinFacts_hs2
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_08.hex_cd.Thm_Formalism_L2_Th1_A_IsDer_map_add
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_94.hex_ac.Thm_Formalism_L2_Th1_B_Jets_key
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_4d.hex_06.Thm_Formalism_L2_Th1_C_JetSubstitutionLemmas_hs1
import Theorems.hex_88.hex_50.Thm_Formalism_L2_Th1_D_Pair_hs2
import Theorems.hex_f3.hex_36.Thm_Formalism_L2_Th1_E_TransW_Sim_symm
import Theorems.hex_48.hex_e5.Thm_Formalism_L2_Th1_F_LegendreModelEllipticTorsion_key
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_3f.hex_6d.Thm_Formalism_L2_Th1_H_semicharacterBasic
import Theorems.hex_86.hex_18.Thm_Formalism_LT_InvIntP_key
import Theorems.hex_c7.hex_ba.Thm_Formalism_LogVandermondeBounds_product_first_zeroth_parts_count1
import Theorems.hex_2d.hex_09.Thm_Formalism_LogVandermondeBounds_product_first_zeroth_parts_count2
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c0.hex_ce.Thm_PI_UnitaryGroupMassFormula_UnimodLocStd_smulHom_apply
import Theorems.hex_fc.hex_e3.Thm_ReciprocityTheory_ChartRestriction_L1_Cg_symm
import Theorems.hex_ab.hex_b1.Thm_ReciprocityTheory_Coh_Cx_Hom_H_cls
import Theorems.hex_2d.hex_67.Thm_ReciprocityTheory_Coh_Cx_Hom_Z_apply
import Theorems.hex_3d.hex_fa.Thm_ReciprocityTheory_Coh_Cx_Hom_comp_f
import Theorems.hex_48.hex_80.Thm_ReciprocityTheory_Coh_Cx_Hom_id_H
import Theorems.hex_04.hex_b3.Thm_ReciprocityTheory_Coh_Cx_Hom_id_f
import Theorems.hex_01.hex_47.Thm_ReciprocityTheory_Coh_Cx_cls_add
import Theorems.hex_28.hex_14.Thm_ReciprocityTheory_Coh_Cx_cls_d
import Theorems.hex_e0.hex_0a.Thm_ReciprocityTheory_Coh_Cx_cls_eq_zero_iff
import Theorems.hex_a3.hex_f8.Thm_ReciprocityTheory_Coh_Cx_cls_neg
import Theorems.hex_e5.hex_0b.Thm_ReciprocityTheory_Coh_Cx_cls_smul
import Theorems.hex_5c.hex_d8.Thm_ReciprocityTheory_Coh_Cx_cls_sub
import Theorems.hex_72.hex_c2.Thm_ReciprocityTheory_Coh_Cx_cls_zero
import Theorems.hex_dc.hex_81.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_Tmap_mk
import Theorems.hex_e9.hex_b3.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_dHom_apply
import Theorems.hex_b1.hex_29.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_kerMap_coe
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
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] PI.UnitaryGroupMassFormula.UnimodLocStd.smulHom_apply
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.H_cls
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.Z_apply
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.comp_f
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.id_H
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.id_f
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_add
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_d
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_eq_zero_iff
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_neg
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_smul
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_sub
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_zero
attribute [local simp] ReciprocityTheory.DiscreteGroups.LocalClassField.Herbrand.Tmap_mk
attribute [local simp] ReciprocityTheory.DiscreteGroups.LocalClassField.Herbrand.dHom_apply
attribute [local simp] ReciprocityTheory.DiscreteGroups.LocalClassField.Herbrand.kerMap_coe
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
open scoped BigOperators ComplexConjugate
open NumberField IsDedekindDomain
namespace Formalism.L2.AlgTh
open Formalism.L2.Th1.H (IsReps Sesq altE dualLat semicharacterBasic)
open Formalism.L2.Col (Fields Sp HomE IsSdLat)
open Formalism.L2.Ker (Amb VCx LamC BC AC HV alV repsOf brk SplitHyp)
namespace KerA
private theorem skew_form_add_left {V : Type*} [AddCommGroup V] [Module ℂ V] (H : Sesq V) (x y z : V) :
    altE H (x + y) z = altE H x z + altE H y z := by
  simp only [altE, map_add, LinearMap.add_apply, Complex.add_im]
private theorem skew_form_add_right {V : Type*} [AddCommGroup V] [Module ℂ V] (H : Sesq V) (x y z : V) :
    altE H x (y + z) = altE H x y + altE H x z := by
  simp only [altE, map_add, Complex.add_im]
private theorem exp_two_pi_I_int_eq_one (t : ℝ) (h : ∃ m : ℤ, t = m) :
    Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)) = 1 := by
  obtain ⟨m, rfl⟩ := h
  rw [show (2 * (Real.pi : ℂ) * Complex.I * ((m : ℝ) : ℂ)) = (m : ℂ) * (2 * Real.pi * Complex.I) by
    push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I m
private theorem exists_int_eq_of_exp_two_pi_I_eq_one (t : ℝ) (h : Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)) = 1) :
    ∃ m : ℤ, t = m := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h
  refine ⟨n, ?_⟩
  have h2 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have h3 : (t : ℂ) = (n : ℂ) := by
    apply mul_left_cancel₀ h2
    rw [hn]
    ring
  exact_mod_cast h3
private theorem sum_reps_eq_zero_of_shift_mul {V : Type*} [AddCommGroup V] [Module ℂ V] (L₁ L₂ : AddSubgroup V)
    (S : Finset V) (h : IsReps L₁ L₂ S) (f : V → ℂ) (t : V) (ht : t ∈ L₂) (c : ℂ) (hc : c ≠ 1)
    (hinv : ∀ x ∈ L₂, ∀ y ∈ L₂, x - y ∈ L₁ → f x = f y)
    (hmul : ∀ x ∈ L₂, f (x + t) = c * f x) : ∑ s ∈ S, f s = 0 := by
  classical
  obtain ⟨h1, h2, h3⟩ := h
  have key : ∀ x : V, ∃ y : V, x ∈ L₂ → y ∈ S ∧ x - y ∈ L₁ := by
    intro x
    by_cases hx : x ∈ L₂
    · obtain ⟨y, hy, hxy⟩ := h3 x hx
      exact ⟨y, fun _ => ⟨hy, hxy⟩⟩
    · exact ⟨x, fun h => absurd h hx⟩
  choose ρ hρ using key
  have hst : ∀ s ∈ S, s + t ∈ L₂ := fun s hs => L₂.add_mem (h1 s hs) ht
  have hinj : Set.InjOn (fun s => ρ (s + t)) (S : Set V) := by
    intro s hs s' hs' hss
    have hs1 : s ∈ S := Finset.mem_coe.mp hs
    have hs2 : s' ∈ S := Finset.mem_coe.mp hs'
    apply h2 s hs1 s' hs2
    have e1 := (hρ (s + t) (hst s hs1)).2
    have e2 := (hρ (s' + t) (hst s' hs2)).2
    have hss' : ρ (s + t) = ρ (s' + t) := hss
    have hrw : s - s' = (s + t - ρ (s + t)) - (s' + t - ρ (s' + t)) := by
      rw [hss']
      abel
    rw [hrw]
    exact L₁.sub_mem e1 e2
  have himg : S.image (fun s => ρ (s + t)) = S := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
      exact (hρ (s + t) (hst s hs)).1
    · exact (Finset.card_image_of_injOn hinj).ge
  have hsum : ∑ s ∈ S, f s = c * ∑ s ∈ S, f s := by
    calc ∑ s ∈ S, f s = ∑ x ∈ S.image (fun s => ρ (s + t)), f x := by rw [himg]
      _ = ∑ s ∈ S, f (ρ (s + t)) := Finset.sum_image hinj
      _ = ∑ s ∈ S, c * f s := by
          refine Finset.sum_congr rfl fun s hs => ?_
          rw [← hmul s (h1 s hs)]
          exact (hinv (s + t) (hst s hs) _ (h1 _ (hρ (s + t) (hst s hs)).1)
            (hρ (s + t) (hst s hs)).2).symm
      _ = c * ∑ s ∈ S, f s := by rw [Finset.mul_sum]
  have h0 : (1 - c) * ∑ s ∈ S, f s = 0 := by linear_combination hsum
  rcases mul_eq_zero.mp h0 with h | h
  · exact absurd (sub_eq_zero.mp h).symm hc
  · exact h
end KerA
namespace KerB
open Formalism.L2.Th1.H (matH Sesq altE IsHerm IsPosDef IsLat IsReps IsSelfDual opU sumU alphaQ qOf taylorMv Th)
open Formalism.L2.Ker (VCx DVar HV alV desc derivAt0 jetC)
variable {T : Type} [Fintype T] [DecidableEq T] {a b : ℕ}
end KerB
open Formalism.L2.Th1.H (matH altE IsReps opU sumU alphaQ taylorMv relIdx)
open Formalism.L2.Ker (VCx DVar LamC BC AC HV alV embH volC repsOf desc derivAt0 jetC)
open Formalism.L2.Th1.GD (frameM)
open Formalism.DworkPowerSeriesWeights (JetsIntegral mfact)
end Formalism.L2.AlgTh
end
end

set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.AlgTh
open Formalism.L2.Th1.H (IsReps Sesq altE dualLat semicharacterBasic)
open Formalism.L2.Col (Fields Sp HomE IsSdLat)
open Formalism.L2.Ker (Amb VCx LamC BC AC HV alV repsOf brk SplitHyp)
open Formalism.L2.AlgTh.KerA
namespace Formalism.L2.AlgTh.KerA
theorem _root_.solution {V : Type} [AddCommGroup V] [Module ℂ V] (H : Sesq V) (α : V → ℂ) (A B Λ : AddSubgroup V)
    (hyp : SplitHyp H α A B Λ) (SA SB : Finset V) (hSA : IsReps B (Λ ⊓ A) SA) (hSB : IsReps Λ B SB) :
    SA.card = SB.card := by
  classical
  obtain ⟨hH, -, -, -, hB, hG⟩ := hyp
  obtain ⟨hΛ, -, -, -, h5⟩ := hG
  obtain ⟨hA1, hA2, hA3⟩ := hSA
  obtain ⟨hB1, hB2, hB3⟩ := hSB
  have hB' : dualLat H B = B := hB
  obtain ⟨E, hE⟩ : ∃ E : V → V → ℂ,
      ∀ x y, E x y = Complex.exp (2 * Real.pi * Complex.I * (altE H x y : ℂ)) := ⟨_, fun _ _ => rfl⟩
  have EaddL : ∀ x y z, E (x + y) z = E x z * E y z := by
    intro x y z
    rw [hE, hE, hE, skew_form_add_left, Complex.ofReal_add, mul_add, Complex.exp_add]
  have EaddR : ∀ x y z, E x (y + z) = E x y * E x z := by
    intro x y z
    rw [hE, hE, hE, skew_form_add_right, Complex.ofReal_add, mul_add, Complex.exp_add]
  have Eint : ∀ x y, (∃ m : ℤ, altE H x y = m) → E x y = 1 := fun x y h => by
    rw [hE]
    exact exp_two_pi_I_int_eq_one _ h
  have Eone : ∀ x y, E x y = 1 → ∃ m : ℤ, altE H x y = m := fun x y h => by
    rw [hE] at h
    exact exists_int_eq_of_exp_two_pi_I_eq_one _ h
  have F2 : ∀ x ∈ B, ∀ y ∈ B, E x y = 1 := by
    intro x hx y hy
    apply Eint
    have hx' : x ∈ dualLat H B := by rw [hB']; exact hx
    exact (show ∀ y ∈ B, ∃ m : ℤ, altE H x y = (m : ℝ) from hx') y hy
  have hskew : ∀ x y, altE H y x = -altE H x y := by
    intro x y
    have h : H y x = (starRingEnd ℂ) (H x y) := hH x y
    simp only [altE]
    rw [h, Complex.conj_im]
  have F3 : ∀ x ∈ Λ, ∀ y ∈ Λ, E x y = 1 := by
    intro x hx y hy
    have e1 := hΛ.2 x hx y hy
    have e2 := hΛ.2 y hy x hx
    rw [add_comm y x, hskew x y] at e2
    have hx0 : α x ≠ 0 := by
      rcases hΛ.1 x hx with h | h <;> rw [h] <;> norm_num
    have hy0 : α y ≠ 0 := by
      rcases hΛ.1 y hy with h | h <;> rw [h] <;> norm_num
    have key : Complex.exp (Real.pi * Complex.I * (altE H x y : ℂ)) =
        Complex.exp (Real.pi * Complex.I * ((-altE H x y : ℝ) : ℂ)) := by
      have h3 : α x * α y * Complex.exp (Real.pi * Complex.I * (altE H x y : ℂ)) =
          α x * α y * Complex.exp (Real.pi * Complex.I * ((-altE H x y : ℝ) : ℂ)) := by
        rw [← e1, e2]
        ring
      exact mul_left_cancel₀ (mul_ne_zero hx0 hy0) h3
    rw [hE]
    have h4 : (2 * Real.pi * Complex.I * (altE H x y : ℂ)) =
        Real.pi * Complex.I * (altE H x y : ℂ) + Real.pi * Complex.I * (altE H x y : ℂ) := by ring
    rw [h4, Complex.exp_add]
    nth_rewrite 2 [key]
    rw [← Complex.exp_add, show (Real.pi * Complex.I * (altE H x y : ℂ) +
      Real.pi * Complex.I * ((-altE H x y : ℝ) : ℂ)) = 0 by push_cast; ring, Complex.exp_zero]
  have F4 : ∀ x, x ∉ B → ∃ y ∈ B, E x y ≠ 1 := by
    intro x hx
    by_contra hcon
    push_neg at hcon
    apply hx
    rw [← hB']
    show ∀ y ∈ B, ∃ m : ℤ, altE H x y = (m : ℝ)
    intro y hy
    exact Eone x y (hcon y hy)
  have F5 : ∀ y ∈ B, y ∉ Λ → ∃ x ∈ Λ ⊓ A, E x y ≠ 1 := by
    intro y hy hyΛ
    by_contra hcon
    push_neg at hcon
    apply hyΛ
    apply h5 y hy
    intro x hxA hxΛ
    exact Eone x y (hcon x (AddSubgroup.mem_inf.mpr ⟨hxΛ, hxA⟩))
  have inner1 : ∀ x ∈ SA, ∑ y ∈ SB, E x y = if x ∈ B then (SB.card : ℂ) else 0 := by
    intro x hx
    have hxΛ : x ∈ Λ := (AddSubgroup.mem_inf.mp (hA1 x hx)).1
    split_ifs with hxB
    · rw [Finset.sum_congr rfl fun y hy => F2 x hxB y (hB1 y hy)]
      simp
    · obtain ⟨t, ht, hEt⟩ := F4 x hxB
      refine sum_reps_eq_zero_of_shift_mul Λ B SB ⟨hB1, hB2, hB3⟩ (fun y => E x y) t ht (E x t) hEt ?_ ?_
      · intro u hu v hv huv
        show E x u = E x v
        have hu' : u = v + (u - v) := by abel
        rw [hu', EaddR, F3 x hxΛ _ huv, mul_one]
      · intro u hu
        show E x (u + t) = E x t * E x u
        rw [EaddR, mul_comm]
  have count1 : (SA.filter (fun x => x ∈ B)).card = 1 := by
    obtain ⟨x0, hx0, h0⟩ := hA3 0 (Λ ⊓ A).zero_mem
    have hx0B : x0 ∈ B := by simpa using B.neg_mem h0
    rw [Finset.card_eq_one]
    refine ⟨x0, Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_filter.mpr ⟨hx0, hx0B⟩, ?_⟩⟩
    intro x hx
    obtain ⟨hxS, hxB⟩ := Finset.mem_filter.mp hx
    exact hA2 x hxS x0 hx0 (B.sub_mem hxB hx0B)
  have S1 : ∑ x ∈ SA, ∑ y ∈ SB, E x y = SB.card := by
    rw [Finset.sum_congr rfl inner1, ← Finset.sum_filter, Finset.sum_const, count1, one_smul]
  have inner2 : ∀ y ∈ SB, ∑ x ∈ SA, E x y = if y ∈ Λ then (SA.card : ℂ) else 0 := by
    intro y hy
    have hyB : y ∈ B := hB1 y hy
    split_ifs with hyΛ
    · rw [Finset.sum_congr rfl fun x hx => F3 x (AddSubgroup.mem_inf.mp (hA1 x hx)).1 y hyΛ]
      simp
    · obtain ⟨t, ht, hEt⟩ := F5 y hyB hyΛ
      refine sum_reps_eq_zero_of_shift_mul B (Λ ⊓ A) SA ⟨hA1, hA2, hA3⟩ (fun x => E x y) t ht (E t y) hEt ?_ ?_
      · intro u hu v hv huv
        show E u y = E v y
        have hu' : u = v + (u - v) := by abel
        rw [hu', EaddL, F2 _ huv y hyB, mul_one]
      · intro u hu
        show E (u + t) y = E t y * E u y
        rw [EaddL, mul_comm]
  have count2 : (SB.filter (fun y => y ∈ Λ)).card = 1 := by
    obtain ⟨y0, hy0, h0⟩ := hB3 0 B.zero_mem
    have hy0Λ : y0 ∈ Λ := by simpa using Λ.neg_mem h0
    rw [Finset.card_eq_one]
    refine ⟨y0, Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_filter.mpr ⟨hy0, hy0Λ⟩, ?_⟩⟩
    intro y hy
    obtain ⟨hyS, hyΛ⟩ := Finset.mem_filter.mp hy
    exact hB2 y hyS y0 hy0 (Λ.sub_mem hyΛ hy0Λ)
  have S2 : ∑ y ∈ SB, ∑ x ∈ SA, E x y = SA.card := by
    rw [Finset.sum_congr rfl inner2, ← Finset.sum_filter, Finset.sum_const, count2, one_smul]
  have hfin : (SA.card : ℂ) = SB.card := by
    rw [← S1, ← S2, Finset.sum_comm]
  exact_mod_cast hfin
end Formalism.L2.AlgTh.KerA
