-- Prove2me | solution 1 for GroundTheory.ProfCoh.AdditiveFunction.card_mul_toFun_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T16:08:53.300217+00:00
-- url     : https://prove2.me/submissions/4b2b4330-98ba-4983-97bb-4831640ac393

import Mathlib
import Definitions.hex_5d.hex_22.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_Additive
import Definitions.hex_9d.hex_09.Def_GroundTheory_ProfiniteCohomology_GlobalEulerCharacteristic_ArtinDefs
import Definitions.hex_f7.hex_5d.Def_GroundTheory_ProfiniteCohomology_GlobalEulerCharacteristic_ArtinCount
import Definitions.hex_1e.hex_f7.Def_GroundTheory_ProfiniteCohomology_GlobalEulerCharacteristic_PermLattice
import Definitions.hex_ae.hex_02.Def_GroundTheory_ProfiniteCohomology_GlobalEulerCharacteristic_OrbitInvariants
import Definitions.hex_15.hex_1b.Def_GroundTheory_ProfiniteCohomology_GlobalEulerCharacteristic_ToFunEqZeroOfForallIsCyclic
import Theorems.hex_52.hex_97.Thm_GroundTheory_ProfCoh_natCard_fixedBy_sigma
import Theorems.hex_0a.hex_6d.Thm_GroundTheory_ProfCoh_AdditiveFunction_tensorRep_funPermRep
import Theorems.hex_1e.hex_5b.Thm_GroundTheory_ProfCoh_AdditiveFunction_toFun_funRep_sigma
import Theorems.hex_0c.hex_21.Thm_GroundTheory_ProfCoh_AdditiveFunction_toFun_funRep_quotient_top
import Theorems.hex_bb.hex_a6.Thm_GroundTheory_ProfCoh_natCard_fixedBy_quotient_top
import Theorems.hex_c6.hex_ff.Thm_GroundTheory_Global_SemiLocal_tensorHomeomorph_apply
import Theorems.hex_bc.hex_8f.Thm_GroundTheory_Global_coeff_permOfFun
import Theorems.hex_10.hex_a7.Thm_GroundTheory_Global_cycSub_apply
import Theorems.hex_2b.hex_db.Thm_GroundTheory_Global_normHom_apply
import Theorems.hex_49.hex_7e.Thm_GroundTheory_Global_piRep_apply
import Theorems.hex_55.hex_22.Thm_GroundTheory_GroupCoh_coe_restrictionInv_apply
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_fa.hex_dc.Thm_GroundTheory_GroupCoh_restrictEnd_apply
import Theorems.hex_f2.hex_57.Thm_GroundTheory_ProfCoh_AdditiveFunction_toFun_funPermRep_eq_of_card_fixedBy_eq
import Theorems.hex_0a.hex_50.Thm_GroundTheory_ProfCoh_ClassFormation_invEquiv_apply
import Theorems.hex_6d.hex_43.Thm_GroundTheory_ProfCoh_QZDual_eval_apply
import Theorems.hex_ec.hex_7b.Thm_GroundTheory_ProfCoh_cartierDualZModIso_hom
import Theorems.hex_19.hex_7b.Thm_GroundTheory_ProfCoh_cochainsMapAlong_id
import Theorems.hex_b4.hex_b2.Thm_GroundTheory_ProfCoh_cochainsMapAlong_zero
import Theorems.hex_7f.hex_57.Thm_GroundTheory_ProfCoh_coe_galRootsOfUnityHom_apply
import Theorems.hex_aa.hex_a9.Thm_GroundTheory_ProfCoh_coe_openNormalSubgroupEquiv_symm_apply
import Theorems.hex_8e.hex_a0.Thm_GroundTheory_ProfCoh_coe_torsNRep_apply
import Theorems.hex_61.hex_67.Thm_GroundTheory_ProfCoh_cohomologyCoindCokernelIso_hom
import Theorems.hex_1f.hex_3e.Thm_GroundTheory_ProfCoh_cohomologyMapAlong_id
import Theorems.hex_a4.hex_50.Thm_GroundTheory_ProfCoh_invariantsTensorHom_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_ad.hex_3b.Thm_GroundTheory_ProfCoh_modNRep_mk
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_c4.hex_e0.Thm_GroundTheory_ProfCoh_openNormalSubgroupEquiv_apply
import Theorems.hex_ea.hex_82.Thm_GroundTheory_ProfCoh_pairingHom_tmul
import Theorems.hex_4e.hex_eb.Thm_GroundTheory_ProfCoh_piFamilyRep_apply
import Theorems.hex_12.hex_8b.Thm_GroundTheory_ProfCoh_resResHom_hom_apply
import Theorems.hex_ca.hex_dc.Thm_GroundTheory_ProfCoh_shapiroIso_hom
import Theorems.hex_24.hex_ab.Thm_GroundTheory_ProfCoh_toCartierDualCartierDual_hom_apply
import Theorems.hex_1d.hex_b9.Thm_GroundTheory_ProfCoh_unitsInflationCochains_f_hom_apply
import Theorems.hex_b3.hex_24.Thm_GroundTheory_ProfCoh_unitsRestrictHom_hom_apply
import Theorems.hex_24.hex_c1.Thm_GroundTheory_ProfCoh_zmodMulPairing_tmul
import Theorems.hex_37.hex_e8.Thm_P2M_GroundTheory_Global_SemiLocal_tensorEquiv__tmul_7bea2d8929c7
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
import Theorems.hex_f9.hex_f8.Thm_P2M_GroundTheory_ProfCoh_galAddInt___apply_e3c2bd0048b0
import Theorems.hex_93.hex_83.Thm_P2M_GroundTheory_ProfCoh_galAddZ___apply_9150def5d083
import Theorems.hex_fb.hex_d7.Thm_P2M_GroundTheory_ProfCoh_galAdd___apply_d57b0a2a1b9a
import Theorems.hex_e6.hex_45.Thm_P2M_GroundTheory_ProfCoh_galRootsOfUnityZ___apply_40a7d6b8f2a7
import Theorems.hex_83.hex_bc.Thm_P2M_GroundTheory_ProfCoh_galRootsOfUnity___apply_600492b04171
import Theorems.hex_43.hex_90.Thm_P2M_GroundTheory_ProfCoh_galUnitsZ___apply_2d4ee74d5783
import Theorems.hex_4a.hex_bf.Thm_P2M_GroundTheory_ProfCoh_galUnits___apply_5e27268f2c21
import Theorems.hex_c8.hex_a1.Thm_P2M_UpperTheory_Reformulated_B_CyclicSubtraction_apply_eq_of_cycSub_eq_zero__fe379387d69c
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Global.SemiLocal.tensorHomeomorph_apply
attribute [local simp] GroundTheory.Global.coeff_permOfFun
attribute [local simp] GroundTheory.Global.cycSub_apply
attribute [local simp] GroundTheory.Global.normHom_apply
attribute [local simp] GroundTheory.Global.piRep_apply
attribute [local simp] GroundTheory.GroupCoh.coe_restrictionInv_apply
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.GroupCoh.restrictEnd_apply
attribute [local simp] GroundTheory.ProfCoh.ClassFormation.invEquiv_apply
attribute [local simp] GroundTheory.ProfCoh.QZDual.eval_apply
attribute [local simp] GroundTheory.ProfCoh.cartierDualZModIso_hom
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_zero
attribute [local simp] GroundTheory.ProfCoh.coe_galRootsOfUnityHom_apply
attribute [local simp] GroundTheory.ProfCoh.coe_openNormalSubgroupEquiv_symm_apply
attribute [local simp] GroundTheory.ProfCoh.coe_torsNRep_apply
attribute [local simp] GroundTheory.ProfCoh.cohomologyCoindCokernelIso_hom
attribute [local simp] GroundTheory.ProfCoh.cohomologyMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.invariantsTensorHom_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.modNRep_mk
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] GroundTheory.ProfCoh.openNormalSubgroupEquiv_apply
attribute [local simp] GroundTheory.ProfCoh.pairingHom_tmul
attribute [local simp] GroundTheory.ProfCoh.piFamilyRep_apply
attribute [local simp] GroundTheory.ProfCoh.resResHom_hom_apply
attribute [local simp] GroundTheory.ProfCoh.shapiroIso_hom
attribute [local simp] GroundTheory.ProfCoh.toCartierDualCartierDual_hom_apply
attribute [local simp] GroundTheory.ProfCoh.unitsInflationCochains_f_hom_apply
attribute [local simp] GroundTheory.ProfCoh.unitsRestrictHom_hom_apply
attribute [local simp] GroundTheory.ProfCoh.zmodMulPairing_tmul
attribute [local simp] P2M_GroundTheory_Global_SemiLocal_tensorEquiv__tmul_7bea2d8929c7
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
attribute [local simp] P2M_GroundTheory_ProfCoh_galAddInt___apply_e3c2bd0048b0
attribute [local simp] P2M_GroundTheory_ProfCoh_galAddZ___apply_9150def5d083
attribute [local simp] P2M_GroundTheory_ProfCoh_galAdd___apply_d57b0a2a1b9a
attribute [local simp] P2M_GroundTheory_ProfCoh_galRootsOfUnityZ___apply_40a7d6b8f2a7
attribute [local simp] P2M_GroundTheory_ProfCoh_galRootsOfUnity___apply_600492b04171
attribute [local simp] P2M_GroundTheory_ProfCoh_galUnitsZ___apply_2d4ee74d5783
attribute [local simp] P2M_GroundTheory_ProfCoh_galUnits___apply_5e27268f2c21



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open MulAction Representation
open scoped TensorProduct
universe u
attribute [local instance] QuotientGroup.subsingleton_quotient_top
open GroundTheory.ProfCoh.AdditiveFunction
variable {l : ℕ} {Γ : Type u} [Group Γ] (d : AdditiveFunction.{u} l Γ)
namespace GroundTheory.ProfCoh.AdditiveFunction
theorem _root_.solution [Fact l.Prime] [Finite Γ] (s : Finset (Subgroup Γ)) (c : Subgroup Γ → ℤ)
    (hc : ∀ x : Γ, (Nat.card Γ : ℤ) = ∑ D ∈ s, c D * Nat.card (fixedBy (Γ ⧸ D) x))
    {N : Type u} [AddCommGroup N] [Module (ZMod l) N] [Finite N] (σ : Representation (ZMod l) Γ N) :
    (Nat.card Γ : ℤ) * d.toFun N σ =
      ∑ D ∈ s, c D * d.toFun ((Γ ⧸ D) → N) (funRep (Γ ⧸ D) σ) := by
  classical
  let Jp := Σ D : s, Fin (c D).toNat
  let Jn := Fin (Nat.card Γ) ⊕ Σ D : s, Fin (-c D).toNat
  let Hp : Jp → Subgroup Γ := fun j => j.1
  let Hn : Jn → Subgroup Γ := Sum.elim (fun _ => ⊤) (fun j => j.1)

  have hsides : ∀ φ : Subgroup Γ → ℤ,
      (∑ j : Jp, φ (Hp j)) = ∑ D : s, ((c D).toNat : ℤ) * φ D ∧
      (∑ j : Jn, φ (Hn j)) = Nat.card Γ * φ ⊤ + ∑ D : s, ((-c D).toNat : ℤ) * φ D := by
    intro φ
    constructor
    · rw [Fintype.sum_sigma]
      simp [Hp]
    · rw [Fintype.sum_sum_type, Fintype.sum_sigma]
      simp [Hn]

  have hdiff : ∀ φ : Subgroup Γ → ℤ,
      (∑ D : s, ((c D).toNat : ℤ) * φ D) - ∑ D : s, ((-c D).toNat : ℤ) * φ D = ∑ D ∈ s, c D * φ D := by
    intro φ
    rw [← Finset.sum_sub_distrib, ← Finset.sum_coe_sort s]
    refine Finset.sum_congr rfl fun D _ => ?_
    rw [← sub_mul, Int.toNat_sub_toNat_neg]

  have hfix : ∀ x : Γ, Nat.card (fixedBy (Σ j : Jp, Γ ⧸ Hp j) x) =
      Nat.card (fixedBy (Σ j : Jn, Γ ⧸ Hn j) x) := by
    intro x
    rw [natCard_fixedBy_sigma, natCard_fixedBy_sigma]
    have h1 := (hsides fun D => Nat.card (fixedBy (Γ ⧸ D) x)).1
    have h2 := (hsides fun D => Nat.card (fixedBy (Γ ⧸ D) x)).2
    have h3 := hdiff fun D => Nat.card (fixedBy (Γ ⧸ D) x)
    rw [natCard_fixedBy_quotient_top, Nat.cast_one, mul_one] at h2
    have h4 := hc x
    zify
    linarith
  have hP := (d.tensorRep σ).toFun_funPermRep_eq_of_card_fixedBy_eq hfix
  rw [tensorRep_funPermRep, tensorRep_funPermRep, toFun_funRep_sigma, toFun_funRep_sigma] at hP
  have h1 := (hsides fun D => d.toFun ((Γ ⧸ D) → N) (funRep (Γ ⧸ D) σ)).1
  have h2 := (hsides fun D => d.toFun ((Γ ⧸ D) → N) (funRep (Γ ⧸ D) σ)).2
  have h3 := hdiff fun D => d.toFun ((Γ ⧸ D) → N) (funRep (Γ ⧸ D) σ)
  rw [toFun_funRep_quotient_top] at h2
  linarith
end GroundTheory.ProfCoh.AdditiveFunction
