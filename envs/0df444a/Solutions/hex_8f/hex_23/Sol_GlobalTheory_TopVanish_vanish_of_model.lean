-- Prove2me | solution 1 for GlobalTheory.TopVanish.vanish_of_model
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T05:49:37.846831+00:00
-- url     : https://prove2.me/submissions/5c16d271-0b6a-4a21-8506-6c5c661d071a

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_89.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HomToCharacterLineEqZeroStatement
import Definitions.hex_f3.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousFixingSubgroupEquiv
import Definitions.hex_e7.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsOpenOfFgOfSpanEqTop
import Definitions.hex_c9.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteQuotientPow
import Definitions.hex_37.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegersCompleteDVR
import Definitions.hex_22.hex_58.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_VanishOfLattice
import Theorems.hex_23.hex_a3.Thm_GlobalTheory_TopVanish_subsingleton_H2
import Theorems.hex_54.hex_98.Thm_GlobalTheory_TopVanish_addHom_eq_zero
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_13.hex_03.Thm_GlobalTheory_AdmLoc_Admissible_of_equiv
import Theorems.hex_dd.hex_d6.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_C
import Theorems.hex_2a.hex_94.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_X
import Theorems.hex_27.hex_b7.Thm_GlobalTheory_Cyc_IsCyc_continuous
import Theorems.hex_16.hex_a6.Thm_GlobalTheory_Cyc_TwistLift_continuous_fixingSubgroupEquiv
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_f4.hex_cf.Thm_GlobalTheory_IsPolynomialFunction_continuous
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
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_C
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_X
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
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped LaurentSeries PowerSeries TensorProduct
open Formalism.MainNotions.N (twistRep coefRep GoodO)
open GlobalTheory GlobalTheory.TopVanish
namespace GlobalTheory.TopVanish
theorem _root_.solution (hT : Formalism.GaloisCohomology.LocalTateDualityK) {l : ℕ} [Fact l.Prime] (K : FinExt l) {O M k : Type}
    [CommRing O] [AddCommGroup M] [Module O M] [Field k] [Finite k] [CharP k l]
    (π : Representation O ↥(GK K) M) (hlc : ∀ m, IsLocallyConstant fun g => π g m) (A : Ob k ↥(GK K))
    (E : M ≃+ (Fin A.m → k)) (hE : ∀ g m, E (π g m) = A.ρ g (E m)) (ω : ↥(GK K) →* kˣ)
    (hω : ∀ g, (ω g : k) = ((Formalism.GaloisCohomology.cycK l K.1 1 (K.1.fixingSubgroupEquiv g) : ZMod (l ^ 1)).val : k))
    (h : ∀ e : ℤ, -1 ≤ e → e < 1 → ∀ (A₁ : Ob k ↥(GK K)) (j : (Fin A₁.m → k) →ₗ[k] (Fin A.m → k))
      (p : (Fin A₁.m → k) →ₗ[k] (Fin 1 → k)), IsHom A₁ A j → Function.Injective j →
      IsHom A₁ (chr (ω ^ (-e))) p → p = 0) :
    π.invariants = ⊥ ∧ Subsingleton (ReciprocityTheory.Def.H2 π ⊤) := by
  refine ⟨(Submodule.eq_bot_iff _).2 fun x hx => ?_, ?_⟩
  · by_contra hne
    have hv : E x ≠ 0 := fun h0 => hne (E.map_eq_zero_iff.1 h0)
    have hinv : ∀ g, A.ρ g (E x) = E x := fun g => by rw [← hE, hx g]
    have h1 := h 0 (by norm_num) (by norm_num) (chr 1)
      ((LinearMap.toSpanSingleton k _ (E x)).comp (LinearMap.proj 0)) LinearMap.id
      (fun g y => by simp [chr, hinv])
      (fun y z hyz => funext fun i => by
        rw [Subsingleton.elim i 0]
        exact smul_left_injective k hv hyz)
      (fun g y => by simp [chr])
    exact one_ne_zero (congrFun (DFunLike.congr_fun h1 (fun _ => 1)) 0)
  · obtain ⟨hΦ1, hΦ2⟩ := GlobalTheory.Cyc.TwistLift.continuous_fixingSubgroupEquiv K.1
    let Φ : ↥(GK K) ≃* Formalism.GaloisCohomology.GK l K.1 := K.1.fixingSubgroupEquiv
    have _ : Finite M := Finite.of_equiv _ E.symm.toEquiv
    let _ : TopologicalSpace M := ⊥
    have _ : DiscreteTopology M := ⟨rfl⟩
    have _ : NeZero (l ^ 1) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
    have hr : ∀ m : M, l ^ 1 • m = 0 := fun m => by
      rw [pow_one, ← E.map_eq_zero_iff, map_nsmul, ← Nat.cast_smul_eq_nsmul k, CharP.cast_eq_zero, zero_smul]
    obtain ⟨_⟩ : Nonempty (Module (ZMod (l ^ 1)) M) := ⟨AddCommGroup.zmodModule hr⟩
    let rho : Representation (ZMod (l ^ 1)) (Formalism.GaloisCohomology.GK l K.1) M :=
      { toFun := fun g => AddMonoidHom.toZModLinearMap _ (π (Φ.symm g)).toAddMonoidHom
        map_one' := LinearMap.ext fun m => by
          change π (Φ.symm 1) m = m
          rw [map_one, map_one, Module.End.one_apply]
        map_mul' := fun g g' => LinearMap.ext fun m => by
          change π (Φ.symm (g * g')) m = π (Φ.symm g) (π (Φ.symm g') m)
          rw [map_mul, map_mul, Module.End.mul_apply] }
    have hrho : ReciprocityTheory.Gal.ContAction rho :=
      continuous_prod_of_discrete_right.2 fun m => (hlc m).continuous.comp hΦ1
    refine subsingleton_H2 Φ hΦ2 hΦ1 π _ rho (fun _ _ => rfl)
      (hT l K.1 K.2 1 M rho one_pos hrho).2.2.2.2.1 fun φ hφ => ?_
    have h1 := addHom_eq_zero A.ρ (fun g => (Formalism.GaloisCohomology.cycK l K.1 1 (Φ g) : ZMod (l ^ 1)).val) (fun p hp => by
      have h2 := h (-1) le_rfl (by norm_num) A LinearMap.id (LinearMap.pi fun _ => p) (fun _ _ => rfl)
        Function.injective_id (fun g y => funext fun i => by
          change p (A.ρ g y) = ((ω ^ (-(-1 : ℤ))) g : k) * p y
          rw [neg_neg, zpow_one, hp, hω]
          rfl)
      exact LinearMap.ext fun y => congrFun (DFunLike.congr_fun h2 y) 0)
      (φ.comp E.symm.toAddMonoidHom) (fun g y => by
        obtain ⟨m, rfl⟩ := E.surjective y
        change φ (E.symm (A.ρ g (E m))) = _ • φ (E.symm (E m))
        rw [← hE, E.symm_apply_apply, E.symm_apply_apply, hφ, nsmul_eq_mul, ZMod.natCast_zmod_val])
    ext m
    simpa using DFunLike.congr_fun h1 (E m)
end GlobalTheory.TopVanish
