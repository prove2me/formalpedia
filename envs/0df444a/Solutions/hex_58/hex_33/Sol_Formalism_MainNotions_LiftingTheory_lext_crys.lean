-- Prove2me | solution 1 for Formalism.MainNotions.LiftingTheory.lext_crys
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T13:50:15.408885+00:00
-- url     : https://prove2.me/submissions/c763b57e-0b0c-417e-861a-f47561f0e6de

import Mathlib
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Theorems.hex_20.hex_06.Thm_Formalism_MainNotions_LiftingTheory_lext_mem_Dcris
import Theorems.hex_4a.hex_e7.Thm_Formalism_MainNotions_LiftingTheory_lext_act_tmul
import Theorems.hex_f8.hex_6b.Thm_Formalism_MainNotions_LiftingTheory_lext_mapB_tmul
import Theorems.hex_dd.hex_56.Thm_Formalism_MainNotions_LiftingTheory_lext_funct
import Theorems.hex_d1.hex_ce.Thm_Formalism_MainNotions_LiftingTheory_lext_mul_tmul
import Theorems.hex_3e.hex_a4.Thm_Formalism_MainNotions_LiftingTheory_lext_act_mul
import Theorems.hex_08.hex_aa.Thm_Formalism_MainNotions_LiftingTheory_lext_decomp
import Theorems.hex_18.hex_57.Thm_Formalism_MainNotions_LiftingTheory_lext_coord_act
import Theorems.hex_20.hex_3e.Thm_Formalism_MainNotions_LiftingTheory_lext_fin
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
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
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply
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
open Formalism Formalism.MainNotions Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
variable {V U V' : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
    [AddCommGroup U] [Module LL U] [Module Qp U] [IsScalarTower Qp LL U]
    [AddCommGroup V'] [Module LL V'] [Module Qp V'] [IsScalarTower Qp LL V']
namespace Formalism.MainNotions.LiftingTheory
theorem _root_.solution [FiniteDimensional Qp LL] [FiniteDimensional LL V] [FiniteDimensional LL U]
    (ρ : Representation LL G V) (ρU : Representation LL G U) (ρp : Representation LL G (V × U))
    (lam : U →ₗ[LL] LL) (c : G → V) (hU : ∀ g y, ρU g y = y)
    (hp : ∀ g z, ρp g z = (ρ g z.1 + lam z.2 • c g, z.2)) (x₀ : V ⊗[Qp] B)
    (hx₀ : ∀ g, c g ⊗ₜ[Qp] (1 : B) = actVB PD ρ g x₀ - x₀) (hV : IsCrys PD ρ)
    (hUc : IsCrys PD ρU) : IsCrys PD ρp := by
  have fV := lext_fin ρ hV
  have fU := lext_fin ρU hUc
  set iB : V ⊗[Qp] B →ₗ[LL] (V × U) ⊗[Qp] B := lext_mapB (LinearMap.inl LL V U) with hiB
  set pB : (V × U) ⊗[Qp] B →ₗ[LL] U ⊗[Qp] B := lext_mapB (LinearMap.snd LL V U) with hpB
  set rB : (V × U) ⊗[Qp] B →ₗ[LL] V ⊗[Qp] B := lext_mapB (LinearMap.fst LL V U) with hrB
  set sB : U ⊗[Qp] B →ₗ[LL] (V × U) ⊗[Qp] B := lext_mapB (LinearMap.inr LL V U) with hsB
  have hri : ∀ m, rB (iB m) = m := by
    intro m
    induction m using TensorProduct.induction_on with
    | zero => simp
    | tmul x b => simp [hiB, hrB, lext_mapB_tmul]
    | add a b ha hb => simp only [map_add, ha, hb]
  have hpi : ∀ m, pB (iB m) = 0 := by
    intro m
    induction m using TensorProduct.induction_on with
    | zero => simp
    | tmul x b => simp [hiB, hpB, lext_mapB_tmul]
    | add a b ha hb => simp only [map_add, ha, hb, add_zero]
  have hsum : ∀ z, iB (rB z) + sB (pB z) = z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul x b =>
      simp only [hiB, hpB, hrB, hsB, lext_mapB_tmul, ← TensorProduct.add_tmul]
      congr 1
      simp
    | add a b ha hb =>
      simp only [map_add]
      conv_rhs => rw [← ha, ← hb]
      abel
  have hiE : ∀ g m, iB (actVB PD ρ g m) = actVB PD ρp g (iB m) :=
    lext_funct ρ ρp (LinearMap.inl LL V U) (by intro g x; rw [hp]; simp)
  have hpE : ∀ g z, pB (actVB PD ρp g z) = actVB PD ρU g (pB z) :=
    lext_funct ρp ρU (LinearMap.snd LL V U) (by intro g z; rw [hp, hU]; rfl)
  let a : ↥(Dcris PD ρ) →ₗ[LL] ↥(Dcris PD ρp) :=
    (iB.comp (Dcris PD ρ).subtype).codRestrict (Dcris PD ρp) (fun m =>
      (lext_mem_Dcris ρp _).2 fun g => by
        change actVB PD ρp g (iB m) = iB m
        rw [← hiE, (lext_mem_Dcris ρ _).1 m.2 g])
  let P : ↥(Dcris PD ρp) →ₗ[LL] ↥(Dcris PD ρU) :=
    (pB.comp (Dcris PD ρp).subtype).codRestrict (Dcris PD ρU) (fun z =>
      (lext_mem_Dcris ρU _).2 fun g => by
        change actVB PD ρU g (pB z) = pB z
        rw [← hpE, (lext_mem_Dcris ρp _).1 z.2 g])
  have ha : Function.Injective a := by
    intro m m' h
    have h1 : iB m = iB m' := congrArg Subtype.val h
    have h2 := congrArg rB h1
    rw [hri, hri] at h2
    exact Subtype.ext h2
  have hex : LinearMap.range a = LinearMap.ker P := by
    ext z
    constructor
    · rintro ⟨m, rfl⟩
      exact Subtype.ext (hpi m)
    · intro hz
      have hz' : pB z.1 = 0 := congrArg Subtype.val hz
      have e : iB (rB z.1) = z.1 := by
        have := hsum z.1
        rw [hz', map_zero, add_zero] at this
        exact this
      refine ⟨⟨rB z.1, (lext_mem_Dcris ρ _).2 fun g => ?_⟩, Subtype.ext e⟩
      have h1 : iB (actVB PD ρ g (rB z.1)) = iB (rB z.1) := by
        rw [hiE, e, (lext_mem_Dcris ρp _).1 z.2 g]
      have h2 := congrArg rB h1
      rwa [hri, hri] at h2
  have hP : Function.Surjective P := by
    rintro ⟨w, hw⟩
    have : Module.Finite Qp U := Module.Finite.trans LL U
    let b := Module.finBasis Qp U
    have hinv := (lext_mem_Dcris ρU w).1 hw
    have hc : ∀ i, ∃ κ : K₀, algebraMap K₀ B κ = lext_coord (B := B) b i w := fun i =>
      PD.invB _ (fun g => by rw [← lext_coord_act b i ρU hU, hinv])
    choose κ hκ using hc
    have hz : ∀ i, ((0 : V), b i) ⊗ₜ[Qp] (algebraMap K₀ B (κ i)) -
        iB (mulVB (K₀ := K₀) (B := B) (V := V) (LL := LL) (κ i) (lam (b i) • x₀)) ∈ Dcris PD ρp := by
      intro i
      rw [lext_mem_Dcris]
      intro g
      have e1 : actVB PD ρp g (((0 : V), b i) ⊗ₜ[Qp] (algebraMap K₀ B (κ i))) =
          ((0 : V), b i) ⊗ₜ[Qp] (algebraMap K₀ B (κ i)) +
            iB ((lam (b i) • c g) ⊗ₜ[Qp] (algebraMap K₀ B (κ i))) := by
        rw [lext_act_tmul, hp, AlgEquiv.commutes, hiB, lext_mapB_tmul, ← TensorProduct.add_tmul]
        congr 1
        simp
      have e2 : (lam (b i) • c g) ⊗ₜ[Qp] (algebraMap K₀ B (κ i)) =
          actVB PD ρ g (mulVB (K₀ := K₀) (B := B) (V := V) (LL := LL) (κ i) (lam (b i) • x₀)) -
            mulVB (K₀ := K₀) (B := B) (V := V) (LL := LL) (κ i) (lam (b i) • x₀) := by
        have h1 : mulVB (K₀ := K₀) (B := B) (V := V) (LL := LL) (κ i)
            (lam (b i) • (c g ⊗ₜ[Qp] (1 : B))) =
            (lam (b i) • c g) ⊗ₜ[Qp] (algebraMap K₀ B (κ i)) := by
          rw [TensorProduct.smul_tmul', lext_mul_tmul, mul_one]
        rw [← h1, hx₀, smul_sub, map_sub, lext_act_mul, map_smul (actVB PD ρ g)]
      rw [map_sub, e1, e2, map_sub, ← hiE]
      abel
    refine ⟨⟨∑ i, (((0 : V), b i) ⊗ₜ[Qp] (algebraMap K₀ B (κ i)) -
      iB (mulVB (K₀ := K₀) (B := B) (V := V) (LL := LL) (κ i) (lam (b i) • x₀))),
      Submodule.sum_mem _ (fun i _ => hz i)⟩, Subtype.ext ?_⟩
    change pB (∑ i, (((0 : V), b i) ⊗ₜ[Qp] (algebraMap K₀ B (κ i)) -
      iB (mulVB (K₀ := K₀) (B := B) (V := V) (LL := LL) (κ i) (lam (b i) • x₀)))) = w
    rw [map_sum]
    conv_rhs => rw [lext_decomp b w]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [map_sub, hpi, sub_zero, hpB, lext_mapB_tmul, hκ]
    rfl
  have f1 : Module.Finite LL ↥(LinearMap.ker P) := by rw [← hex]; infer_instance
  have f2 : Module.Finite LL (↥(Dcris PD ρp) ⧸ LinearMap.ker P) :=
    Module.Finite.equiv (P.quotKerEquivOfSurjective hP).symm
  have f3 : Module.Finite LL ↥(Dcris PD ρp) := Module.Finite.of_submodule_quotient (LinearMap.ker P)
  have h := LinearMap.finrank_range_add_finrank_ker P
  rw [LinearMap.range_eq_top.2 hP, finrank_top, ← hex, LinearMap.finrank_range_of_inj ha] at h
  unfold IsCrys at *
  rw [← h, hV, hUc, Module.finrank_prod]
  ring
end Formalism.MainNotions.LiftingTheory
