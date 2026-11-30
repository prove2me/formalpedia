-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.LocalGlobalPassage.descent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:22:34.15343+00:00
-- url     : https://prove2.me/submissions/c1c865e2-bc32-413a-90ec-0d78fb69789e

import Definitions.hex_d6.hex_db.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_ExampleSatisfiesConditionsAtFive
import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_2d.hex_bb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndexDeterminant_NegLogValuation
import Definitions.hex_4d.hex_56.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_ThreeForms
import Definitions.hex_27.hex_bb.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsBasisOfPid
import Definitions.hex_0e.hex_13.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightParameterMemUnitInterval
import Theorems.hex_a6.hex_6b.Thm_Formalism_MainNotions_Gaps_LocalGlobalPassage_isDVR_OOv
import Theorems.hex_d4.hex_f5.Thm_P2M_Formalism_MainNotions_Gaps_LocalGlobalPassage_mem_localization_iff_mem_span__e0c7a7b9b0b9
import Theorems.hex_01.hex_1d.Thm_Formalism_MainNotions_Gaps_LocalGlobalPassage_val_alg
import Theorems.hex_37.hex_1d.Thm_Formalism_MainNotions_Gaps_LocalGlobalPassage_mem_OOv_of_val
import Theorems.hex_d5.hex_e8.Thm_Formalism_MainNotions_Gaps_LocalGlobalPassage_val_of_mem_OOv
import Theorems.hex_31.hex_49.Thm_Formalism_DivisionValues_StepBAux_span_image
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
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
open Module NumberField IsDedekindDomain
open Module NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.LocalGlobalPassage
open Formalism.HermitianLatticesTheory (lidx localization₂ locLen locS)
variable {R K F : Type} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
  [AddCommGroup F] [Module K F] [Module R F] [IsScalarTower R K F] (v : HeightOneSpectrum R)
namespace Formalism.MainNotions.Gaps.LocalGlobalPassage
theorem _root_.solution (T : Submodule R F) (y : F) (h : bcC (K := K) v y ∈ locC (K := K) v T) : y ∈ localization₂ v.asIdeal T := by
  classical
  have hdvr := isDVR_OOv (K := K) v
  obtain ⟨t', ht', hy'⟩ := Submodule.mem_span_finite_of_mem_span h
  obtain ⟨t, htT, rfl⟩ := Finset.subset_set_image_iff.1 ht'
  set L : Submodule (OOv (K := K) v) F := Submodule.span (OOv (K := K) v) (t : Set F) with hL
  have hfin : Module.Finite (OOv (K := K) v) L := Module.Finite.of_fg (Submodule.fg_span t.finite_toSet)
  have htf : Module.IsTorsionFree (OOv (K := K) v) L := by
    refine Module.IsTorsionFree.of_smul_eq_zero fun r m h => ?_
    have h1 : ((r : K)) • (m : F) = 0 := congrArg Subtype.val h
    rcases smul_eq_zero.1 h1 with h2 | h2
    · exact Or.inl (Subtype.ext h2)
    · exact Or.inr (Subtype.ext h2)
  have hfree : Module.Free (OOv (K := K) v) L := Module.free_of_finite_type_torsion_free'
  let u := Module.Free.chooseBasis (OOv (K := K) v) L
  let u' : Module.Free.ChooseBasisIndex (OOv (K := K) v) L → F := fun i => (u i : F)
  have hli0 : LinearIndependent (OOv (K := K) v) u' :=
    u.linearIndependent.map' L.subtype (Submodule.ker_subtype _)
  have hli : LinearIndependent K u' := (LinearIndependent.iff_fractionRing (OOv (K := K) v) K).1 hli0
  have hspan : Submodule.span (OOv (K := K) v) (Set.range u') = L := by
    have e : Set.range u' = L.subtype '' Set.range u := by
      rw [← Set.range_comp]; rfl
    rw [e, Submodule.span_image, u.span_eq, Submodule.map_top, Submodule.range_subtype]
  let b := Module.Basis.extend hli.linearIndepOn_id
  let bh := b.baseChange (v.adicCompletion K)

  have hPF : ∀ x ∈ L, ∀ i, b.repr x i ∈ OOv (K := K) v ∧ ((i : F) ∉ Set.range u' → b.repr x i = 0) := by
    intro x hx
    rw [← hspan] at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      intro i
      have hx' := Module.Basis.subset_extend hli.linearIndepOn_id hx
      have e : x = b ⟨x, hx'⟩ := (Module.Basis.extend_apply_self hli.linearIndepOn_id ⟨x, hx'⟩).symm
      rw [e, b.repr_self, Finsupp.single_apply]
      split_ifs with hi
      · exact ⟨Subalgebra.one_mem _, fun h => absurd (hi ▸ hx) h⟩
      · exact ⟨Subalgebra.zero_mem _, fun _ => rfl⟩
    | zero => intro i; simp
    | add x z _ _ hx hz =>
      intro i
      rw [map_add, Finsupp.add_apply]
      exact ⟨Subalgebra.add_mem _ (hx i).1 (hz i).1, fun h => by rw [(hx i).2 h, (hz i).2 h, add_zero]⟩
    | smul a x _ hx =>
      intro i
      rw [Subalgebra.smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul]
      exact ⟨Subalgebra.mul_mem _ a.2 (hx i).1, fun h => by rw [(hx i).2 h, mul_zero]⟩

  have hPH : ∀ z ∈ Submodule.span (v.adicCompletionIntegers K) ((t.image (bcC (K := K) v) : Finset _) : Set _),
      ∀ i, Valued.v (bh.repr z i) ≤ 1 ∧ ((i : F) ∉ Set.range u' → bh.repr z i = 0) := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      intro i
      rw [Finset.coe_image] at hz
      obtain ⟨τ, hτ, rfl⟩ := hz
      have h1 := hPF τ (Submodule.subset_span hτ) i
      have e : bh.repr (bcC (K := K) v τ) i = algebraMap K (v.adicCompletion K) (b.repr τ i) := by
        show bh.repr ((1 : v.adicCompletion K) ⊗ₜ[K] τ) i = _
        rw [Module.Basis.baseChange_repr_tmul, Algebra.smul_def, mul_one]
      rw [e, val_alg]
      exact ⟨val_of_mem_OOv v h1.1, fun h => by rw [h1.2 h, map_zero]⟩
    | zero => intro i; simp
    | add x z _ _ hx hz =>
      intro i
      rw [map_add, Finsupp.add_apply]
      exact ⟨Valuation.map_add_le _ (hx i).1 (hz i).1, fun h => by rw [(hx i).2 h, (hz i).2 h, add_zero]⟩
    | smul a x _ hx =>
      intro i
      have e : a • x = (a : v.adicCompletion K) • x := rfl
      rw [e, map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul]
      exact ⟨mul_le_one' ((HeightOneSpectrum.mem_adicCompletionIntegers R K v).1 a.2) (hx i).1,
        fun h => by rw [(hx i).2 h, mul_zero]⟩
  have hy := hPH _ hy'
  have e : ∀ i, bh.repr (bcC (K := K) v y) i = algebraMap K (v.adicCompletion K) (b.repr y i) := by
    intro i
    show bh.repr ((1 : v.adicCompletion K) ⊗ₜ[K] y) i = _
    rw [Module.Basis.baseChange_repr_tmul, Algebra.smul_def, mul_one]
  have hyL : y ∈ L := by
    rw [← b.linearCombination_repr y, Finsupp.linearCombination_apply, Finsupp.sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    have h1 := hy i
    rw [e i, val_alg] at h1
    by_cases hi : (i : F) ∈ Set.range u'
    · have h2 := mem_OOv_of_val v h1.1
      have e2 : b.repr y i • b i = (⟨_, h2⟩ : OOv (K := K) v) • (i : F) := by
        rw [Subalgebra.smul_def, Module.Basis.extend_apply_self]
      rw [e2]
      exact hspan.le (Submodule.smul_mem _ _ (Submodule.subset_span hi))
    · have h3 := h1.2 hi
      have h4 : b.repr y i = 0 := (algebraMap K (v.adicCompletion K)).injective (by rw [h3, map_zero])
      rw [h4, zero_smul]
      exact Submodule.zero_mem _
  have h5 : y ∈ Submodule.span (OOv (K := K) v) ((Submodule.span R (t : Set F) : Submodule R F) : Set F) :=
    Submodule.span_mono Submodule.subset_span hyL
  have h6 := (mem_localization_iff_mem_span' (K := K) v _ y).2 h5
  obtain ⟨s, hs, hsy⟩ := h6
  exact ⟨s, hs, (Submodule.span_le.2 htT) hsy⟩
end Formalism.MainNotions.Gaps.LocalGlobalPassage
