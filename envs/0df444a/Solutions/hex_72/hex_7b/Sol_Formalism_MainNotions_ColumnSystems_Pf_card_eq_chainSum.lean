-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.card_eq_chainSum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:17:25.115213+00:00
-- url     : https://prove2.me/submissions/cf918417-5bd7-4d7e-904f-d565a90a0641

import Definitions.hex_24.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountDefs
import Definitions.hex_ab.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_PolBridge
import Definitions.hex_9c.hex_99.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CardEqChainSum
import Theorems.hex_7b.hex_f8.Thm_Formalism_MainNotions_ColumnSystems_Pf_chain_of_path
import Theorems.hex_4b.hex_f2.Thm_Formalism_MainNotions_ColumnSystems_Pf_fiber_card
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_c0.hex_47.Thm_Formalism_MainNotions_G_GLWeightTheory_homRepresentation_apply
import Theorems.hex_8a.hex_2d.Thm_Formalism_MainNotions_G_GLWeightTheory_prodRepresentation_apply
import Theorems.hex_43.hex_ca.Thm_Formalism_MainNotions_G_GLWeightTheory_restrictRepresentation_coe
import Theorems.hex_42.hex_88.Thm_Formalism_MainNotions_G_GLWeightTheory_restricted_operator_coe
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
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.homRepresentation_apply
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.prodRepresentation_apply
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.restrictRepresentation_coe
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.restricted_operator_coe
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
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.G.PolBridge
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {N r : ℕ} [NeZero r]
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (hSt : StWeylAt) (LL : ChainLetters N) {q : ℕ} (J : Fin q → ℕ) (M : Fin q → WithTop ℤ)
    [Finite (Tx r LL)] :
    (Nat.card {x : Tx r LL // x ∈ sAll LL J M} : ℚ) = chainSum (r := r) LL J M := by
  classical
  unfold chainSum
  have : Fintype {x : Tx r LL // x ∈ sAll LL J M} := Fintype.ofFinite _
  let π : {x : Tx r LL // x ∈ sAll LL J M} → (Fin (N + 1) → Fin r → ℤ) := fun x => x.1.1.1.mu
  have hsupp : (Function.support fun ka : Fin (N + 1) → Fin r → ℤ =>
      if IsChain LL ka ∧ ChainOK J M ka then wdim (ka (Fin.last N)) else 0) ⊆ ↑(Finset.univ.image π) := by
    intro ka hka
    rw [Function.mem_support] at hka
    by_cases hC : IsChain LL ka ∧ ChainOK J M ka
    · rw [if_pos hC] at hka
      have hcard : (Nat.card {I : ℤ → Finset (Fin r) // IsSt ka I} : ℚ) = wdim (ka (Fin.last N)) :=
        hSt r N _ LL.deg (pathOf LL ka hC.1)
      have hne : Nat.card {I : ℤ → Finset (Fin r) // IsSt ka I} ≠ 0 := by
        intro h0
        apply hka
        rw [← hcard, h0, Nat.cast_zero]
      obtain ⟨⟨I, hI⟩⟩ := (Nat.card_ne_zero.1 hne).1
      rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
      exact ⟨⟨⟨(pathOf LL ka hC.1, I), hI⟩, hC.2⟩, rfl⟩
    · rw [if_neg hC] at hka; exact absurd rfl hka
  rw [finsum_eq_sum_of_support_subset _ hsupp, Nat.card_eq_fintype_card, ← Finset.card_univ,
    Finset.card_eq_sum_card_image π Finset.univ]
  push_cast
  refine Finset.sum_congr rfl fun ka hka => ?_
  obtain ⟨x0, -, rfl⟩ := Finset.mem_image.1 hka
  have hC : IsChain LL (π x0) ∧ ChainOK J M (π x0) := ⟨chain_of_path LL x0.1.1.1, x0.2⟩
  rw [if_pos hC]
  have hcard : (Nat.card {I : ℤ → Finset (Fin r) // IsSt (π x0) I} : ℚ) = wdim (π x0 (Fin.last N)) :=
    hSt r N _ LL.deg x0.1.1.1
  rw [← hcard]
  congr 1
  rw [← fiber_card LL (sAll LL J M) (fun x y hxy hx k => by
    have := hx k
    simp only [sK, Set.mem_ofPred_eq] at this ⊢
    rw [← hxy]; exact this) x0, Nat.card_eq_fintype_card, Fintype.card_subtype]
end Formalism.MainNotions.ColumnSystems.Pf
