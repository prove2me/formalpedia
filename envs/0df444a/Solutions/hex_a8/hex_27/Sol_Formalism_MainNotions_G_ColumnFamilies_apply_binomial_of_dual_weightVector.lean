-- Prove2me | solution 1 for Formalism.MainNotions.G.ColumnFamilies.apply_binomial_of_dual_weightVector
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:03:45.205173+00:00
-- url     : https://prove2.me/submissions/43916425-a676-42e9-a2ff-d8e4a2a05236

import Definitions.hex_c0.hex_56.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_ContragredientIrreducibleGeneratedByHighestWeigh
import Definitions.hex_de.hex_c7.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_DualWeightVectorApplyEqZeroOfNeNeg
import Theorems.hex_54.hex_31.Thm_Formalism_MainNotions_G_ColumnFamilies_dualOperators_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_fb.hex_0e.Thm_Formalism_MainNotions_G_GLWeightTheory_binomial_diagonal_on_weight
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
namespace Formalism.MainNotions.G.ColumnFamilies
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.G.GLWeightTheory
section pairing
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
private theorem wt_apply_lemma_3 {m : ℕ} {L W : Type*} [Field L] [AddCommGroup W] [Module L W] {E : GLOps m L W}
    {nu : Fin m → ℤ} {x : W} (hx : x ∈ weightSp E nu) (a : Fin m) : E a a x = (nu a : L) • x := by
  have h := (Submodule.mem_iInf _).1 hx a
  rwa [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, sub_eq_zero] at h
private theorem prod_eval_lemma_2 {L W : Type*} [Field L] [AddCommGroup W] [Module L W] (D : Module.End L W)
    (ev : W → L) (hsub : ∀ w w', ev (w - w') = ev w - ev w') (hsmul : ∀ (c : L) w, ev (c • w) = c * ev w)
    (c : L) (hD : ∀ w, ev (D w) = c * ev w) (k : ℕ) (w : W) :
    ev (((List.range k).map fun j : ℕ => D - (j : L) • (1 : Module.End L W)).prod w) =
      ((List.range k).map fun j : ℕ => (c - j)).prod * ev w := by
  induction k generalizing w with
  | zero => simp
  | succ k ih =>
    simp only [List.range_succ, List.map_append, List.prod_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, _root_.mul_one]
    rw [Module.End.mul_apply, ih, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, hsub, hsmul, hD]
    ring
private theorem binom_scalar_lemma {L : Type*} [Field L] [CharZero L] (m : ℤ) (k : ℕ) :
    (k.factorial : L)⁻¹ * ((List.range k).map fun j : ℕ => ((m : L) - j)).prod = ((Ring.choose m k : ℤ) : L) := by
  let E' : GLOps 1 L L := fun _ _ => (m : L) • 1
  have hw : (1 : L) ∈ weightSp E' (fun _ => m) := by
    simp only [weightSp, Submodule.mem_iInf, LinearMap.mem_ker]
    intro a
    simp [E']
  have h1 := binomial_diagonal_on_weight hw 0 k
  have h2 := prod_eval_lemma_2 (E' 0 0) id (fun _ _ => rfl) (fun _ _ => rfl) (m : L) (fun w => by simp [E']) k 1
  simp only [binomE, LinearMap.smul_apply, smul_eq_mul, id] at h1 h2
  rw [h2] at h1
  simpa using h1
end pairing
section weights
variable {n : ℕ} {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
end weights
section lattice
variable {n : ℕ} {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {V : Type*} [AddCommGroup V] [Module (KK O) V] [Module O V] [IsScalarTower O (KK O) V]
end lattice
end Formalism.MainNotions.G.ColumnFamilies
end
end

set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ColumnFamilies
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.G.GLWeightTheory
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
namespace Formalism.MainNotions.G.ColumnFamilies
theorem _root_.solution [CharZero K] (E : GLOps n K V) (a : Fin n) (k : ℕ) {nu : Fin n → ℤ} {φ : Module.Dual K V}
    (hφ : φ ∈ weightSp (dualOps E) nu) (x : V) :
    φ (binomE E a k x) = ((Ring.choose (-(nu a)) k : ℤ) : K) * φ x := by
  have e := wt_apply_lemma_3 hφ a
  have hD : ∀ y, φ (E a a y) = ((-(nu a) : ℤ) : K) * φ y := by
    intro y
    have h := congrArg (fun ψ : Module.Dual K V => ψ y) e
    simp only [dualOperators_apply, LinearMap.smul_apply, smul_eq_mul] at h
    rw [neg_eq_iff_eq_neg] at h
    rw [h]
    push_cast
    ring
  unfold binomE
  rw [LinearMap.smul_apply, map_smul, smul_eq_mul,
    prod_eval_lemma_2 (E a a) φ (fun _ _ => map_sub _ _ _) (fun _ _ => map_smul _ _ _) _ hD k x, ← mul_assoc,
    binom_scalar_lemma]
end Formalism.MainNotions.G.ColumnFamilies
