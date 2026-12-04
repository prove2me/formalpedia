-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.weyl_homogeneous_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T11:18:53.244142+00:00
-- url     : https://prove2.me/submissions/c497e72f-7238-433a-84ac-de28dec6d062

import Definitions.hex_15.hex_d3.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_BwAValIntegralNonneg
import Definitions.hex_31.hex_02.Def_Formalism_GL3MeanSquares_PrimeOrderRamificationResults
import Mathlib
import Definitions.hex_d8.hex_3b.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_DoubleCosetDecompositionAll
import Definitions.hex_66.hex_41.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_InvariantKernelTraceVanishes
import Definitions.hex_1b.hex_67.Def_Formalism_LocalToGlobal_HermitianForms_IsLocBasis
import Definitions.hex_17.hex_e0.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_WeylLengthDiagonalUnitUniformiser
import Theorems.hex_0f.hex_a7.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_weyl_support_row_weight_sum
import Theorems.hex_a7.hex_23.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_weyl_lattice_finite
import Theorems.hex_ad.hex_61.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_weyl_lattice_internal_sum
import Theorems.hex_68.hex_d5.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_weyl_piece_eq_bot_of_large
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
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
    ∃ (ι : Type) (_ : Fintype ι) (b : Module.Basis ι ℤ (Formalism.GradedWeylDivisibility.weyl ℤ r n hn ν)) (μ : ι → Fin r → ℕ),
      (∀ i, IsWeightedHomogeneous (Formalism.GradedWeylDivisibility.rowW r n)
        ((b i : Formalism.GradedWeylDivisibility.weyl ℤ r n hn ν) : MvPolynomial (Fin r × Fin n) ℤ) (μ i)) ∧
      (∀ i, ∑ a, μ i a = ∑ a, Formalism.GradedWeylDivisibility.rowNu (r := r) ν a) ∧
      (∀ m, (Finset.univ.filter fun i => μ i = m).card = Module.finrank ℤ (t2wPc hn ν m)) := by
  classical
  have := weyl_lattice_finite hn ν hν
  set K := ∑ a, Formalism.GradedWeylDivisibility.rowNu (r := r) ν a with hK
  have hI := weyl_lattice_internal_sum hn ν hν
  have hfin : ∀ m : Fin r → ℕ, Module.Finite ℤ (t2wPc hn ν m) := fun m =>
    Module.Finite.of_injective (Submodule.subtype _) Subtype.val_injective
  have hfree : ∀ m : Fin r → ℕ, Module.Free ℤ (t2wPc hn ν m) := fun m =>
    Module.free_of_finite_type_torsion_free'
  have hft : ∀ m : t2wW r K, Fintype (Module.Free.ChooseBasisIndex ℤ (t2wPc hn ν (m : Fin r → ℕ))) := fun m =>
    Module.Free.ChooseBasisIndex.fintype ℤ _
  let v : ∀ m : t2wW r K, Module.Basis (Module.Free.ChooseBasisIndex ℤ (t2wPc hn ν (m : Fin r → ℕ))) ℤ
      (t2wPc hn ν (m : Fin r → ℕ)) := fun m => Module.Free.chooseBasis ℤ _
  have hhom : ∀ i, IsWeightedHomogeneous (Formalism.GradedWeylDivisibility.rowW r n)
      ((hI.collectedBasis v i : Formalism.GradedWeylDivisibility.weyl ℤ r n hn ν) : MvPolynomial (Fin r × Fin n) ℤ) (i.1 : Fin r → ℕ) := by
    intro i
    rw [hI.collectedBasis_coe v]
    have h : (((v i.1 i.2 : t2wPc hn ν (i.1 : Fin r → ℕ)) : Formalism.GradedWeylDivisibility.weyl ℤ r n hn ν) : MvPolynomial (Fin r × Fin n) ℤ)
        ∈ weightedHomogeneousSubmodule ℤ (Formalism.GradedWeylDivisibility.rowW r n) (i.1 : Fin r → ℕ) := (v i.1 i.2).2
    exact (mem_weightedHomogeneousSubmodule _ _ _ _).1 h
  refine ⟨Σ m : t2wW r K, Module.Free.ChooseBasisIndex ℤ (t2wPc hn ν (m : Fin r → ℕ)), inferInstance,
    hI.collectedBasis v, fun i => (i.1 : Fin r → ℕ), hhom, ?_, ?_⟩
  · intro i
    have hne : ((hI.collectedBasis v i : Formalism.GradedWeylDivisibility.weyl ℤ r n hn ν) : MvPolynomial (Fin r × Fin n) ℤ) ≠ 0 := by
      intro h; exact (hI.collectedBasis v).ne_zero i (Subtype.ext h)
    obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.1 hne
    show ∑ a, (i.1 : Fin r → ℕ) a = _
    rw [← hhom i hd]
    exact weyl_support_row_weight_sum ℤ hn ν hν _ (hI.collectedBasis v i).2 d hd
  · intro m
    rw [Finset.card_filter, Fintype.sum_sigma]
    by_cases hm : m ∈ t2wW r K
    · rw [Finset.sum_eq_single ⟨m, hm⟩]
      · simp [Module.finrank_eq_card_chooseBasisIndex] <;> convert rfl
      · intro b _ hb
        refine Finset.sum_eq_zero fun j _ => if_neg ?_
        intro h; exact hb (Subtype.ext h)
      · simp
    · rw [weyl_piece_eq_bot_of_large hn ν hν m hm, finrank_bot]
      refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun j _ => if_neg ?_
      intro h; exact hm (h ▸ b.2)
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
