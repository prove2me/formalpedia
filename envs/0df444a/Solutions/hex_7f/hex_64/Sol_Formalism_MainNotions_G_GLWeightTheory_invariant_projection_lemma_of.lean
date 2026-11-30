-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.invariant_projection_lemma_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:46:01.891468+00:00
-- url     : https://prove2.me/submissions/9c39d9f0-49fa-4325-a862-e9cbc3edaa6f

import Definitions.hex_6b.hex_84.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_MemWeightSpaceIffDiagonalEigen
import Definitions.hex_15.hex_9c.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_BinomialPreservesDiagonalStable
import Definitions.hex_6b.hex_34.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_LoweringWordWeightOrNMinus
import Definitions.hex_e1.hex_4b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ExtremalProjectorLatticeScaledMem
import Definitions.hex_0a.hex_a3.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_InvariantProjectionExtremalFormula
import Theorems.hex_7c.hex_86.Thm_Formalism_MainNotions_G_GLWeightTheory_invariant_projection_extremal_formula
import Theorems.hex_40.hex_c4.Thm_Formalism_MainNotions_G_GLWeightTheory_invariant_projection_denominator
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_0b.hex_15.Thm_Formalism_MainNotions_G_GLWeightTheory_dvr_fraction_field_charZero_prime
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


section
noncomputable section
open Finset
namespace Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
private theorem bddAbove_root_multiples_in_weight_differences {n : ℕ} {K V : Type} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (E : GLOps n K V) :
    BddAbove {k : ℕ | ∃ mu ∈ wtsOf E (⊤ : Submodule K V), ∃ nu ∈ wtsOf E (⊤ : Submodule K V), ∃ a b, a ≠ b ∧
      mu - nu = (k : ℤ) • rootW a b} := by
  classical
  have hfin : (wtsOf E (⊤ : Submodule K V)).Finite := by
    have hA : ∀ a : Fin n, {m : ℤ | (E a a).HasEigenvalue (m : K)}.Finite := fun a =>
      (Module.End.finite_hasEigenvalue (E a a)).preimage Int.cast_injective.injOn
    refine (Set.Finite.pi (t := fun a => {m : ℤ | (E a a).HasEigenvalue (m : K)}) hA).subset ?_
    intro mu hmu
    simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_setOf_eq]
    intro a
    have hmu' : weightSp E mu ⊓ ⊤ ≠ ⊥ := hmu
    obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 hmu'
    have hxw := (Submodule.mem_inf.1 hx).1
    simp only [weightSp, Submodule.mem_iInf, LinearMap.mem_ker] at hxw
    have h3 := hxw a
    rw [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, sub_eq_zero] at h3
    exact Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 h3, hx0⟩
  have hfin2 : ((fun p : (Fin n → ℤ) × (Fin n → ℤ) × Fin n => (p.1 p.2.2 - p.2.1 p.2.2).toNat) ''
      (wtsOf E (⊤ : Submodule K V) ×ˢ (wtsOf E (⊤ : Submodule K V) ×ˢ (Set.univ : Set (Fin n))))).Finite :=
    (hfin.prod (hfin.prod Set.finite_univ)).image _
  refine hfin2.bddAbove.mono ?_
  rintro k ⟨mu, hmu, nu, hnu, a, b, hab, h⟩
  refine ⟨(mu, nu, a), ⟨hmu, hnu, Set.mem_univ _⟩, ?_⟩
  have h1 := congrFun h a
  simp [rootW, Pi.single_apply, hab] at h1
  show (mu a - nu a).toNat = k
  omega
end Formalism.MainNotions.G.GLWeightTheory
end
end

set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution (D : Formalism.BasicNotions.D7) (h2 : adm2 D) (h5 : adm5 D) : InvariantProjectionField D := by
  unfold InvariantProjectionField
  intro p n' O _ _ _ S hG n V _ _ _ _ _ E hE M hM hMQ Inv hInv
  haveI := dvr_fraction_field_charZero_prime S hG.prime
  refine ⟨fun π hπ ord hord T hT => invariant_projection_extremal_formula D h2 h5 E hE Inv hInv π hπ ord hord T hT, fun x hx => ?_⟩
  refine invariant_projection_denominator D h2 h5 p n' O S hG n V E hE M hM Inv hInv _ ?_ x hx
  intro k a b hab h0 hk
  rw [hMQ]
  unfold ellOf
  refine le_csSup (bddAbove_root_multiples_in_weight_differences E) ⟨(k : ℤ) • rootW a b, ?_, 0, ?_, a, b, hab, sub_zero _⟩
  · show weightSp E _ ⊓ ⊤ ≠ ⊥
    rwa [inf_top_eq]
  · show weightSp E 0 ⊓ ⊤ ≠ ⊥
    rwa [inf_top_eq]
end Formalism.MainNotions.G.GLWeightTheory
