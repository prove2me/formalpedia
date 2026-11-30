-- Prove2me | solution 1 for GlobalTheory.KRep.fg_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T01:55:50.31155+00:00
-- url     : https://prove2.me/submissions/be013504-6ee3-4a67-9271-68dad320de7a

import Mathlib
import Definitions.hex_27.hex_52.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_H1MapSubgroup
import Definitions.hex_d9.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGeneratorsOfCardHomResidueFieldLeStatement
import Definitions.hex_ea.hex_31.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCompatibleGeneratorsTowerLocalRingStatement
import Definitions.hex_ad.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChainLeIInfSupPowSmulTopOfPrecompleteStatement
import Definitions.hex_a9.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTorsionModuleExtendingResidueMapsStatement
import Definitions.hex_e2.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LeftExactFunctorRepresentableTorsionModulesStatement
import Definitions.hex_12.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TorsionLeftExactFunctorKernelSquareMatrix
import Theorems.hex_78.hex_d2.Thm_GlobalTheory_KRep_exists_pow_kill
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
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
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
open IsLocalRing CategoryTheory GlobalTheory.SelFun Formalism.MainNotions.BlochKatoReduction
open GlobalTheory GlobalTheory.KRep
variable {Λ : Type} [CommRing Λ] [IsLocalRing Λ]
namespace GlobalTheory.KRep
theorem _root_.solution [IsNoetherianRing Λ] [Finite (ResidueField Λ)] {B : Type} [AddCommGroup B] [Module Λ B] (hB : Tors Λ B)
    (S : Submodule Λ B) (hS : S.FG) : Finite S ∧ ∃ n : ℕ, ∀ r ∈ maximalIdeal Λ ^ (n + 1), ∀ y : S, r • y = 0 := by
  classical
  obtain ⟨T, hT⟩ := hS
  obtain ⟨n, hn⟩ := exists_pow_kill hB (fun t : T => (t : B))
  have hn' : ∀ r ∈ maximalIdeal Λ ^ (n + 1), ∀ i : T, r • (i : B) = 0 := hn
  have hrange : Set.range (fun t : T => (t : B)) = (T : Set B) := by
    ext y
    simp
  have hmem : ∀ i : T, (i : B) ∈ S := by
    intro i
    rw [← hT]
    exact Submodule.subset_span i.2
  have hspan : ∀ y ∈ S, ∃ c : T → Λ, ∑ i, c i • (i : B) = y := by
    intro y hy
    rw [← hT, ← hrange] at hy
    exact (Submodule.mem_span_range_iff_exists_fun Λ).mp hy
  have hkill : ∀ r ∈ maximalIdeal Λ ^ (n + 1), ∀ y : S, r • y = 0 := by
    intro r hr y
    obtain ⟨c, hc⟩ := hspan y y.2
    apply Subtype.ext
    rw [Submodule.coe_smul, ← hc, Finset.smul_sum, Submodule.coe_zero]
    exact Finset.sum_eq_zero fun i _ => by rw [smul_comm, hn' r hr i, smul_zero]
  have : Finite (Λ ⧸ maximalIdeal Λ) := ‹Finite (ResidueField Λ)›
  have : Finite (Λ ⧸ maximalIdeal Λ ^ (n + 1)) :=
    Ideal.finite_quotient_pow (IsNoetherian.noetherian (maximalIdeal Λ)) (n + 1)
  refine ⟨?_, n, hkill⟩
  obtain ⟨s, hs⟩ : ∃ s : Λ ⧸ maximalIdeal Λ ^ (n + 1) → Λ,
      ∀ q, Ideal.Quotient.mk (maximalIdeal Λ ^ (n + 1)) (s q) = q :=
    ⟨Function.surjInv Ideal.Quotient.mk_surjective, Function.surjInv_eq Ideal.Quotient.mk_surjective⟩
  refine Finite.of_surjective (fun q : T → Λ ⧸ maximalIdeal Λ ^ (n + 1) =>
    (⟨∑ i, s (q i) • (i : B), S.sum_mem fun i _ => S.smul_mem _ (hmem i)⟩ : S)) ?_
  intro y
  obtain ⟨c, hc⟩ := hspan y y.2
  refine ⟨fun i => Ideal.Quotient.mk (maximalIdeal Λ ^ (n + 1)) (c i), Subtype.ext ?_⟩
  show ∑ i, s (Ideal.Quotient.mk (maximalIdeal Λ ^ (n + 1)) (c i)) • (i : B) = y
  rw [← hc, ← sub_eq_zero, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← sub_smul]
  exact hn' _ (Ideal.Quotient.eq.mp (hs _)) i
end GlobalTheory.KRep
