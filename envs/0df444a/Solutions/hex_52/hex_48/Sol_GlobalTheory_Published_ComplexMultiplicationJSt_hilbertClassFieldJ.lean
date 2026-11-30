-- Prove2me | solution 1 for GlobalTheory.Published.ComplexMultiplicationJSt.hilbertClassFieldJ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:19:16.381361+00:00
-- url     : https://prove2.me/submissions/6a4c262a-75dc-4640-854a-0f528efd41eb

import Mathlib
import Definitions.hex_2f.hex_33.Def_ReciprocityTheory_NeutralLocalFields_Reciprocity
import Definitions.hex_c1.hex_cf.Def_Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_ExistsMemIdealInvariants
import Definitions.hex_31.hex_87.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUniqueIdeleOfLinearEquivQuotientLocal
import Definitions.hex_29.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GalStarComplexMultiplicationPoints
import Definitions.hex_09.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsLineOfAddAddEqZero
import Definitions.hex_a5.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsConjLattice
import Definitions.hex_af.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ConjugateCurveDatumLatticeIsCurveLattice
import Definitions.hex_5d.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsEqOfNatCastMulMem_7c3df9e4aa44986b
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_89.hex_83.Thm_GlobalTheory_Published_ComplexMultiplicationJSt_finrank_eq
import Theorems.hex_6d.hex_54.Thm_GlobalTheory_Published_exists_isIdealLattice
import Theorems.hex_5b.hex_30.Thm_GlobalTheory_latticeIsogeny_latticePoint
import Theorems.hex_4d.hex_95.Thm_GlobalTheory_latticePointEquiv_mk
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.latticeIsogeny_latticePoint
attribute [local simp] GlobalTheory.latticePointEquiv_mk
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
open NumberField Neutral.B1 GlobalTheory.Idele GlobalTheory.ConjPoint Filter
open scoped nonZeroDivisors IntermediateField Topology
noncomputable section
open GlobalTheory GlobalTheory.Published
open GlobalTheory.EllipticCM
namespace GlobalTheory.Published
namespace ComplexMultiplicationJSt
theorem _root_.solution (h : ComplexMultiplicationJSt) :
    HilbertClassFieldJ := by
  intro K _ _ _ _ h2 L₀ hL₀
  obtain ⟨H, art, hH, hart, hgen, hj⟩ := id h K h2
  have hm : ∀ {𝔞 L}, IsIdealLattice (K := K) 𝔞 L → (latticeCurve L).j ∈ H := fun {𝔞 L} hL =>
    hgen 𝔞 L hL ▸ IntermediateField.mem_adjoin_simple_self K _
  have hiff : ∀ (𝔞 𝔟 : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (L L' : PeriodPair),
      IsIdealLattice 𝔞 L → IsIdealLattice 𝔟 L' →
      ((latticeCurve L).j = (latticeCurve L').j ↔ ClassGroup.mk K 𝔞 = ClassGroup.mk K 𝔟) := by
    intro 𝔞 𝔟 L L' hL hL'
    have hL'' : IsIdealLattice ((𝔞 * 𝔟⁻¹)⁻¹ * 𝔞) L' := by
      rwa [mul_inv_rev, inv_inv, inv_mul_cancel_right]
    have e := hj 𝔞 _ L L' hL hL'' ⟨_, hm hL⟩ rfl
    rw [← mul_inv_eq_one (a := ClassGroup.mk K 𝔞), ← map_inv, ← map_mul]
    constructor
    · intro hjj
      rw [← hjj] at e
      rw [← map_eq_one_iff art art.injective]
      generalize art (ClassGroup.mk K (𝔞 * 𝔟⁻¹)) = g at e
      have hH' := hgen 𝔞 L hL
      subst hH'
      apply AlgEquiv.coe_toAlgHom_injective
      refine IntermediateField.algHom_ext_of_eq_adjoin K rfl ?_
      rintro x rfl
      exact Subtype.ext e
    · intro hc
      rw [hc, map_one] at e
      exact e
  obtain rfl := hgen 1 L₀ hL₀
  have hrange : Set.range (fun g : K⟮(latticeCurve L₀).j⟯ ≃ₐ[K] K⟮(latticeCurve L₀).j⟯ =>
      (g (IntermediateField.AdjoinSimple.gen K (latticeCurve L₀).j) : ℂ)) = idealInvariants K := by
    ext x
    constructor
    · rintro ⟨g, rfl⟩
      obtain ⟨c, rfl⟩ := art.surjective g
      obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective c
      obtain ⟨L', hL'⟩ := exists_isIdealLattice h2 ((FractionalIdeal.mk0 K I)⁻¹ * 1)
      refine ⟨_, L', hL', ?_⟩
      rw [← hj 1 _ L₀ L' hL₀ hL' (IntermediateField.AdjoinSimple.gen K _) rfl, ClassGroup.mk_mk0]
    · rintro ⟨𝔠, L', hL', rfl⟩
      exact ⟨art (ClassGroup.mk K 𝔠⁻¹), hj 1 𝔠⁻¹ L₀ L' hL₀ (by simpa using hL') _ rfl⟩
  refine ⟨hH, h.finrank_eq h2 hH, hiff, ?_, hrange⟩
  rw [← hrange, ← Set.image_univ, Set.ncard_image_of_injective, Set.ncard_univ,
    ← Nat.card_congr art.toEquiv, classNumber, Nat.card_eq_fintype_card]
  intro g g' e
  apply AlgEquiv.coe_toAlgHom_injective
  refine IntermediateField.algHom_ext_of_eq_adjoin K rfl ?_
  rintro x rfl
  exact Subtype.ext e
end ComplexMultiplicationJSt
end GlobalTheory.Published
