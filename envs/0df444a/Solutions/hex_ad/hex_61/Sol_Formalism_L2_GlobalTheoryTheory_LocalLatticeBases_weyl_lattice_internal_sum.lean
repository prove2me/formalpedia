-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.weyl_lattice_internal_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:50:38.086688+00:00
-- url     : https://prove2.me/submissions/40e935a3-c4fd-4728-a47a-36b0290fd4c9

import Definitions.hex_15.hex_d3.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_BwAValIntegralNonneg
import Definitions.hex_31.hex_02.Def_Formalism_GL3MeanSquares_PrimeOrderRamificationResults
import Mathlib
import Definitions.hex_d8.hex_3b.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_DoubleCosetDecompositionAll
import Definitions.hex_66.hex_41.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_InvariantKernelTraceVanishes
import Definitions.hex_1b.hex_67.Def_Formalism_LocalToGlobal_HermitianForms_IsLocBasis
import Definitions.hex_17.hex_e0.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_WeylLengthDiagonalUnitUniformiser
import Theorems.hex_e5.hex_bc.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_weyl_homogeneous_component_mem
import Theorems.hex_ca.hex_f6.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_weyl_support_row_weight_le
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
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
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open MvPolynomial
variable {r n : ℕ} (hn : n ≤ r) (ν : Fin n → ℕ)
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
theorem _root_.solution (hν : Antitone ν) :
    DirectSum.IsInternal (fun m : (t2wW r (∑ a, Formalism.GradedWeylDivisibility.rowNu (r := r) ν a)) => t2wPc hn ν (m : Fin r → ℕ)) := by
  classical
  set K := ∑ a, Formalism.GradedWeylDivisibility.rowNu (r := r) ν a
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  constructor
  · rw [iSupIndep_def]
    intro i
    rw [Submodule.disjoint_def]
    intro x hx hx'
    have key : ∀ y ∈ ⨆ (j) (_ : j ≠ i), t2wPc hn ν (j : Fin r → ℕ),
        weightedHomogeneousComponent (Formalism.GradedWeylDivisibility.rowW r n) (i : Fin r → ℕ) (y : MvPolynomial _ ℤ) = 0 := by
      intro y hy
      induction hy using Submodule.iSup_induction' with
      | mem j y hy =>
        induction hy using Submodule.iSup_induction' with
        | mem hj y hy =>
          have hy' : (y : MvPolynomial (Fin r × Fin n) ℤ) ∈
              weightedHomogeneousSubmodule ℤ (Formalism.GradedWeylDivisibility.rowW r n) (j : Fin r → ℕ) := hy
          rw [weightedHomogeneousComponent_of_mem hy', if_neg]
          intro h; exact hj (Subtype.ext h.symm)
        | zero => simp
        | add y z _ _ hy hz => rw [Submodule.coe_add, map_add, hy, hz, add_zero]
      | zero => simp
      | add y z _ _ hy hz => rw [Submodule.coe_add, map_add, hy, hz, add_zero]
    have h1 := key x hx'
    have hx2 : (x : MvPolynomial (Fin r × Fin n) ℤ) ∈
        weightedHomogeneousSubmodule ℤ (Formalism.GradedWeylDivisibility.rowW r n) (i : Fin r → ℕ) := hx
    rw [weightedHomogeneousComponent_of_mem hx2, if_pos rfl] at h1
    exact Subtype.ext h1
  · rw [eq_top_iff]
    rintro ⟨x, hx⟩ -
    have hsum : x = ∑ m ∈ t2wW r K, weightedHomogeneousComponent (Formalism.GradedWeylDivisibility.rowW r n) m x := by
      ext d
      rw [coeff_sum]
      simp only [coeff_weightedHomogeneousComponent]
      rw [Finset.sum_ite_eq]
      split_ifs with h
      · rfl
      · by_contra hne
        apply h
        simp only [t2wW, Fintype.mem_piFinset, Finset.mem_range]
        intro a
        exact Nat.lt_succ_of_le (weyl_support_row_weight_le ℤ hn ν hν x hx d hne a)
    have hmem : ∀ m : t2wW r K, weightedHomogeneousComponent (Formalism.GradedWeylDivisibility.rowW r n) (m : Fin r → ℕ) x ∈
        Formalism.GradedWeylDivisibility.weyl ℤ r n hn ν := fun m => weyl_homogeneous_component_mem ℤ hn ν hν _ x hx
    have : (⟨x, hx⟩ : Formalism.GradedWeylDivisibility.weyl ℤ r n hn ν) = ∑ m : t2wW r K, ⟨_, hmem m⟩ := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      show x = ∑ m : t2wW r K, weightedHomogeneousComponent (Formalism.GradedWeylDivisibility.rowW r n) (m : Fin r → ℕ) x
      rw [Finset.sum_coe_sort (t2wW r K) (fun m => weightedHomogeneousComponent (Formalism.GradedWeylDivisibility.rowW r n) m x)]
      exact hsum
    rw [this]
    refine Submodule.sum_mem _ fun m _ => Submodule.mem_iSup_of_mem m ?_
    show weightedHomogeneousComponent (Formalism.GradedWeylDivisibility.rowW r n) (m : Fin r → ℕ) x ∈ weightedHomogeneousSubmodule ℤ _ _
    exact weightedHomogeneousComponent_mem _ _ _
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
