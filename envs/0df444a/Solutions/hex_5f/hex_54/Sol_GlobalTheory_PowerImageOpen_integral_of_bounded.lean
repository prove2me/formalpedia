-- Prove2me | solution 1 for GlobalTheory.PowerImageOpen.integral_of_bounded
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T22:00:46.16146+00:00
-- url     : https://prove2.me/submissions/e1503096-6940-4c19-bff6-a13520607bce

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_91.hex_c3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_FiniteAlgebraLocalCompletion
import Definitions.hex_a2.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralOfBounded
import Theorems.hex_60.hex_f8.Thm_GlobalTheory_PowerImageOpen_padicInt_mem_range
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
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
open Topology Filter
open GlobalTheory GlobalTheory.PowerImageOpen
variable {l : ℕ} [Fact l.Prime] {LL : Type} [Field LL] [Algebra ℚ_[l] LL] [TopologicalSpace LL]
  {O : Type} [CommRing O] [Algebra O LL]
namespace GlobalTheory.PowerImageOpen
theorem _root_.solution [IsModuleTopology ℚ_[l] LL] [IsTopologicalRing LL]
    (ho : IsOpen (Set.range (algebraMap O LL)))
    {d : ℕ} (e : LL ≃ₗ[ℚ_[l]] (Fin d → ℚ_[l])) (n : ℕ)
    (hb : ∀ x ∈ Set.range (algebraMap O LL), ‖(l : ℚ_[l])‖ ^ n * ‖e x‖ ≤ 1)
    (x : LL) (hx : x ∈ Set.range (algebraMap O LL)) :
    ((algebraMap ℚ_[l] LL).comp (algebraMap ℤ_[l] ℚ_[l])).IsIntegralElem x := by
  let _ : Algebra ℤ_[l] LL := ((algebraMap ℚ_[l] LL).comp (algebraMap ℤ_[l] ℚ_[l])).toAlgebra
  have hsmul : ∀ (z : ℤ_[l]) (w : LL), z • w = (z : ℚ_[l]) • w := fun z w => by
    rw [Algebra.smul_def, Algebra.smul_def]
    rfl
  have hl0 : (l : ℚ_[l]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
  let v : Fin d → LL := fun i => e.symm (((l : ℚ_[l]) ^ n)⁻¹ • Pi.single i 1)
  let M : Submodule ℤ_[l] LL := Submodule.span ℤ_[l] (Set.range v)
  have hMfg : M.FG := Submodule.fg_span (Set.finite_range v)
  have hRM : ∀ y ∈ Set.range (algebraMap O LL), y ∈ M := by
    intro y hy
    have hcoord : ∀ i, ‖(l : ℚ_[l]) ^ n * e y i‖ ≤ 1 := fun i => by
      rw [norm_mul, norm_pow]
      exact (mul_le_mul_of_nonneg_left (norm_le_pi_norm (e y) i) (pow_nonneg (norm_nonneg _) _)).trans (hb y hy)
    let z : Fin d → ℤ_[l] := fun i => ⟨(l : ℚ_[l]) ^ n * e y i, hcoord i⟩
    have hy' : y = ∑ i, z i • v i := by
      apply e.injective
      simp only [hsmul, v, map_sum, map_smul, LinearEquiv.apply_symm_apply]
      ext j
      simp [z, Finset.sum_apply, Pi.single_apply, smul_smul]
      rw [mul_comm ((l : ℚ_[l]) ^ n) (e y j), mul_inv_cancel_right₀ (pow_ne_zero _ hl0)]
    rw [hy']
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let SR : Subalgebra ℤ_[l] LL :=
    { (algebraMap O LL).range with
      algebraMap_mem' := fun z => padicInt_mem_range ho z }
  have hsub : Subalgebra.toSubmodule (Algebra.adjoin ℤ_[l] {x}) ≤ M := fun w hw =>
    hRM w (Algebra.adjoin_le (show {x} ⊆ (SR : Set LL) from Set.singleton_subset_iff.2 hx) hw)
  have : IsNoetherian ℤ_[l] M := isNoetherian_of_fg_of_noetherian M hMfg
  have : IsNoetherian ℤ_[l] (Subalgebra.toSubmodule (Algebra.adjoin ℤ_[l] {x})) := isNoetherian_of_le hsub
  exact isIntegral_of_submodule_noetherian (Algebra.adjoin ℤ_[l] {x}) ‹_› x (Algebra.subset_adjoin (Set.mem_singleton x))
end GlobalTheory.PowerImageOpen
