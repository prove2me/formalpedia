-- Prove2me | solution 1 for Formalism.MainNotions.G.ColumnFamilies.saturatedLowerSetSpan_of_lowerSetTypesSpan
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T23:38:31.448134+00:00
-- url     : https://prove2.me/submissions/9b2a89a0-dd43-4ee4-81c5-8dfdb17dd9ca

import Definitions.hex_78.hex_f7.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_FormalSeriesConditionsB1ToB4
import Definitions.hex_b9.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ComponentsInFiltrationContractionSingle
import Definitions.hex_51.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_SaturatedLowerSetSpanOfLowerSetTypesSpan
import Theorems.hex_e2.hex_8e.Thm_Formalism_MainNotions_G_ColumnFamilies_iInf_span_sup_smul_le
import Theorems.hex_79.hex_25.Thm_Formalism_MainNotions_G_ColumnFamilies_span_standard_words_eq
import Theorems.hex_3a.hex_20.Thm_Formalism_MainNotions_G_ColumnFamilies_span_words_eq_polynomials
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_d2.hex_56.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_A1_LeadAt_sum
import Theorems.hex_76.hex_c7.Thm_Formalism_MainNotions_G_ColumnFamilies_standardPath_basis_any_ring
import Theorems.hex_c0.hex_47.Thm_Formalism_MainNotions_G_GLWeightTheory_homRepresentation_apply
import Theorems.hex_8a.hex_2d.Thm_Formalism_MainNotions_G_GLWeightTheory_prodRepresentation_apply
import Theorems.hex_43.hex_ca.Thm_Formalism_MainNotions_G_GLWeightTheory_restrictRepresentation_coe
import Theorems.hex_42.hex_88.Thm_Formalism_MainNotions_G_GLWeightTheory_restricted_operator_coe
import Theorems.hex_e4.hex_cf.Thm_Formalism_MainNotions_G_Joints_HomD_add
import Theorems.hex_54.hex_a4.Thm_Formalism_MainNotions_G_Joints_HomD_sum
import Theorems.hex_99.hex_90.Thm_Formalism_MainNotions_G_Joints_HomD_zero
import Theorems.hex_fa.hex_5b.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_SuppIn_add
import Theorems.hex_ee.hex_84.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_SuppIn_sum
import Theorems.hex_0a.hex_70.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_SuppIn_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_0d.hex_6a.Thm_P2M_Formalism_MainNotions_LemmaBAlt_map_Psi__63d805e8cd9c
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
open MvPolynomial Finset
open scoped Pointwise
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ColumnFamilies
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.G.Joints
namespace Formalism.MainNotions.G.ColumnFamilies
theorem _root_.solution (D : Formalism.BasicNotions.D7) (hN2 : LowerSetTypesSpan) : SaturatedLowerSetSpan D := by
  classical
  intro O _ _ _ _ N n LL B pi hpi
  have hinj : Function.Injective (algebraMap O (KK O)) := IsFractionRing.injective O (KK O)
  have hmapwd : ∀ x : WI n N LL B, MvPolynomial.map (algebraMap O (KK O)) (wd LL B O x) = wd LL B (KK O) x :=
    fun x => Formalism.MainNotions.LemmaBAlt.map_Psi' (algebraMap O (KK O)) x.1.1.mu x.1.2
  have hLIK : LinearIndependent (KK O) (wd LL B (KK O)) := (standardPath_basis_any_ring (KK O) N n LL B).1
  have hLIO : LinearIndependent O (wd LL B O) := (standardPath_basis_any_ring O N n LL B).1
  have hT : ∀ i : Fin (N + 1), Pol (KK O) n B ⊓ (⨆ lam ∈ pi i, isoSub (glOps (KK O) n LL {l | l.val < i.val}) lam) =
      Submodule.span (KK O) (wd LL B (KK O) '' {x | x.1.1.mu i ∈ pi i}) := by
    intro i
    rw [hN2 (KK O) N n LL B i (pi i) (hpi i)]
    exact span_standard_words_eq LL B (KK O) (fun P => P.mu i ∈ pi i)
  have hmaplc : ∀ c : WI n N LL B →₀ O, MvPolynomial.map (algebraMap O (KK O)) (Finsupp.linearCombination O (wd LL B O) c) =
      Finsupp.linearCombination (KK O) (wd LL B (KK O)) (c.mapRange (algebraMap O (KK O)) (map_zero _)) := by
    intro c
    rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
      Finsupp.sum_mapRange_index (by intro i; exact zero_smul _ _), Finsupp.sum, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.map_C, hmapwd, ← MvPolynomial.smul_eq_C_mul]
  constructor
  · intro Ix
    have hspan : nestSpan O N n LL B pi Ix = Submodule.span O (wd LL B O '' {x | ∀ i ∈ Ix, x.1.1.mu i ∈ pi i}) :=
      span_standard_words_eq LL B O (fun P => ∀ i ∈ Ix, P.mu i ∈ pi i)
    ext G
    constructor
    · rintro ⟨hG, hGi⟩
      rw [← span_words_eq_polynomials LL B O] at hG
      obtain ⟨c, rfl⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 hG
      change (c.sum fun x a => a • wd LL B O x) ∈ nestSpan O N n LL B pi Ix
      rw [hspan]
      refine Submodule.sum_mem _ fun x hx => Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, ?_, rfl⟩)
      intro i hi
      have h1 : MvPolynomial.map (algebraMap O (KK O)) (Finsupp.linearCombination O (wd LL B O) c) ∈
          Submodule.span (KK O) (wd LL B (KK O) '' {x | x.1.1.mu i ∈ pi i}) := by
        rw [← hT i]
        refine ⟨?_, hGi i hi⟩
        rw [hmaplc, ← span_words_eq_polynomials LL B (KK O)]
        exact Finsupp.mem_span_range_iff_exists_finsupp.2 ⟨_, rfl⟩
      obtain ⟨l, hl, hle⟩ := (Finsupp.mem_span_image_iff_linearCombination (KK O)).1 h1
      rw [hmaplc] at hle
      have hlc := hLIK hle
      have hxl : x ∈ l.support := by
        rw [hlc, Finsupp.mem_support_iff, Finsupp.mapRange_apply]
        intro h0
        exact (Finsupp.mem_support_iff.1 hx) (hinj (by rw [h0, map_zero]))
      exact (Finsupp.mem_supported (KK O) l).1 hl hxl
    · intro hG
      change G ∈ nestSpan O N n LL B pi Ix at hG
      rw [hspan] at hG
      induction hG using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨x, hx, rfl⟩ := hy
        refine ⟨?_, fun i hi => ?_⟩
        · rw [← span_words_eq_polynomials LL B O]
          exact Submodule.subset_span ⟨x, rfl⟩
        · rw [hmapwd]
          have : wd LL B (KK O) x ∈ Pol (KK O) n B ⊓
              (⨆ lam ∈ pi i, isoSub (glOps (KK O) n LL {l | l.val < i.val}) lam) := by
            rw [hT i]
            exact Submodule.subset_span ⟨x, hx i hi, rfl⟩
          exact this.2
      | zero => exact ⟨Submodule.zero_mem _, fun i _ => by rw [map_zero]; exact Submodule.zero_mem _⟩
      | add x y _ _ hx hy =>
        exact ⟨Submodule.add_mem _ hx.1 hy.1, fun i hi => by
          rw [map_add]; exact Submodule.add_mem _ (hx.2 i hi) (hy.2 i hi)⟩
      | smul a x _ hx =>
        exact ⟨Submodule.smul_mem _ _ hx.1, fun i hi => by
          rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.map_C, ← MvPolynomial.smul_eq_C_mul]
          exact Submodule.smul_mem _ _ (hx.2 i hi)⟩
  · intro p E
    have hspan : ∀ i : Fin (N + 1), nestSpan O N n LL B pi {i} =
        Submodule.span O (wd LL B O '' {x | x.1.1.mu i ∈ pi i}) := by
      intro i
      have h1 : {x : WI n N LL B | ∀ i' ∈ ({i} : Set (Fin (N + 1))), x.1.1.mu i' ∈ pi i'} =
          {x | x.1.1.mu i ∈ pi i} := by
        ext x
        simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, forall_eq]
      rw [← h1]
      exact span_standard_words_eq LL B O (fun P => ∀ i' ∈ ({i} : Set (Fin (N + 1))), P.mu i' ∈ pi i')
    simp only [hspan]
    rw [Submodule.ideal_span_singleton_smul, ← span_words_eq_polynomials LL B O]
    apply le_antisymm
    · exact iInf_span_sup_smul_le hLIO _ _
    · exact le_iInf fun i => sup_le_sup_right (iInf_le _ i) _
end Formalism.MainNotions.G.ColumnFamilies
