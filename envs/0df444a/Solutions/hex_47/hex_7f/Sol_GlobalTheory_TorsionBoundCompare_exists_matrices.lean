-- Prove2me | solution 1 for GlobalTheory.TorsionBoundCompare.exists_matrices
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T17:01:54.635734+00:00
-- url     : https://prove2.me/submissions/09722b14-c97f-42c1-9050-292332968e48

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6d.hex_12.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_SelmerWindowSums
import Definitions.hex_cb.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankCyclotomicExtAndCyclotomicCharSurjective
import Definitions.hex_8d.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InclWFrobIter
import Definitions.hex_bb.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DeRhamJumpDescentStatement
import Definitions.hex_4b.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisUniformizerRingStableStatement
import Definitions.hex_ad.hex_61.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIntegersFiniteExtensionOpenStatement
import Definitions.hex_6c.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AbsoluteGaloisMemFixingSubgroupMaxUnramified
import Theorems.hex_93.hex_63.Thm_GlobalTheory_TorsionBoundCompare_cmb_smul
import Theorems.hex_cf.hex_a9.Thm_GlobalTheory_TorsionBoundCompare_cmb_cmb
import Theorems.hex_0e.hex_7c.Thm_GlobalTheory_TorsionBoundCompare_cmb_single
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorsionBoundCompare
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.SelmerFiniteUnramified
variable {Z O R M J ι : Type} [CommRing Z] [CommRing O] [CommRing R] [Algebra Z O] [Algebra Z R]
  [AddCommGroup M] [Module O M] [Fintype J] [Fintype ι] (o : Module.Basis J Z O) {r : ℕ}
  (e : Fin r ≃ ι × J)
namespace GlobalTheory.TorsionBoundCompare
theorem _root_.solution (A : Subring R) (ξ : R) (hξ : IsUnit ξ) (M₀ h₀ : ℕ)
    (n n' : Fin r → (O ⊗[Z] R) ⊗[O] M) (hn : Function.Injective (cmb n))
    (h1 : ∀ k, ∃ a, (∀ j, a j ∈ A) ∧ ((1 : O) ⊗ₜ[Z] (ξ ^ M₀) : O ⊗[Z] R) • n' k = cmb n a)
    (h2 : ∀ k, ∃ a, (∀ j, a j ∈ A) ∧ ((1 : O) ⊗ₜ[Z] (ξ ^ h₀) : O ⊗[Z] R) • n k = cmb n' a) :
    ∃ Pm Pi : Matrix (Fin r) (Fin r) R, Pm * Pi = 1 ∧ Pi * Pm = 1 ∧
      (∀ i, n' i = cmb n (Pm i)) ∧ (∀ i j, ξ ^ M₀ * Pm i j ∈ A) ∧ (∀ i j, ξ ^ h₀ * Pi i j ∈ A) := by
  obtain ⟨u, rfl⟩ := hξ
  choose P hP hP' using h1
  choose Q hQ hQ' using h2
  have key : ∀ (k : ℕ) (x : (O ⊗[Z] R) ⊗[O] M) (m : Fin r → (O ⊗[Z] R) ⊗[O] M) (a : Fin r → R),
      ((1 : O) ⊗ₜ[Z] ((u : R) ^ k) : O ⊗[Z] R) • x = cmb m a →
        x = cmb m fun j => ((u⁻¹ : Rˣ) : R) ^ k * a j := by
    intro k x m a h
    rw [← cmb_smul, ← h, smul_smul, Algebra.TensorProduct.tmul_mul_tmul, ← mul_pow]
    simp [← Algebra.TensorProduct.one_def]
  let Pm : Matrix (Fin r) (Fin r) R := fun i j => ((u⁻¹ : Rˣ) : R) ^ M₀ * P i j
  let Pi : Matrix (Fin r) (Fin r) R := fun i j => ((u⁻¹ : Rˣ) : R) ^ h₀ * Q i j
  have e1 : ∀ i, n' i = cmb n (Pm i) := fun i => key _ _ _ _ (hP' i)
  have e2 : Pi * Pm = 1 := by
    funext i
    apply hn
    rw [cmb_single, key _ _ _ _ (hQ' i), funext e1, cmb_cmb]
    rfl
  refine ⟨Pm, Pi, mul_eq_one_comm.mp e2, e2, e1, fun i j => ?_, fun i j => ?_⟩
  · simpa [Pm, ← mul_assoc, ← mul_pow] using hP i j
  · simpa [Pi, ← mul_assoc, ← mul_pow] using hQ i j
end GlobalTheory.TorsionBoundCompare
