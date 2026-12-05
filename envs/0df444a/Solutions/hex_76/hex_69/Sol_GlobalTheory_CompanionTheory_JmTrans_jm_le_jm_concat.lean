-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.JmTrans.jm_le_jm_concat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T22:47:53.931573+00:00
-- url     : https://prove2.me/submissions/abbd74e6-ada3-4a8b-a870-6aee6bfe04c7

import Mathlib
import Definitions.hex_5e.hex_58.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_FineJacquetModules_SegDefs
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_bf.hex_78.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_SegmentRepresentation
import Definitions.hex_96.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSubquotientJacquetModuleRefineTensor
import Definitions.hex_a9.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSubquotientRelativeJacquetBlockLevi
import Definitions.hex_ca.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RelativeJacquetPiExteriorTensorEquivNormalized
import Definitions.hex_86.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PiExteriorTensorFlattenedIndexEquivNested
import Definitions.hex_68.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JacquetModuleInStagesRefinedBlocks
import Definitions.hex_d3.hex_12.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FinSigmaFinEquivSymmStrictMonoToLex
import Definitions.hex_43.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SocleOfMultiplicityOne
import Definitions.hex_b7.hex_11.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JordanHolderMultiplicityJacquetEqBorelJacquetOfS
import Definitions.hex_42.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCuspProdCharTransport
import Definitions.hex_f7.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetMultiplicityConcat
import Theorems.hex_85.hex_9e.Thm_GlobalTheory_CompanionTheory_JmTrans_refinePlace_stdBlocks
import Theorems.hex_fc.hex_bb.Thm_GlobalTheory_CompanionTheory_JmTrans_jhMult_le_relJacD
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_81.hex_d1.Thm_GlobalTheory_CompanionTheory_SocleJm_isIrreducible_piTensor
import Theorems.hex_5f.hex_f3.Thm_GlobalTheory_DefLift_AllPlus_jm
import Theorems.hex_f4.hex_ad.Thm_GlobalTheory_FinGL_Transport_isIrreducible_comp
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_3c.hex_b2.Thm_GlobalTheory_JHMult_jhMult_ne_zero_iff
import Theorems.hex_4c.hex_9a.Thm_GlobalTheory_JacStagesProof_jac_refinePlace_equiv
import Theorems.hex_5c.hex_6c.Thm_GlobalTheory_JacStages_flatHom_surjective
import Theorems.hex_67.hex_10.Thm_GlobalTheory_JacStages_piTensor_flatHom_equiv
import Theorems.hex_f0.hex_b4.Thm_GlobalTheory_JacStages_relJacD_piTensor_equiv
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_SmGL_EmptyBlocks_jhMult_comp_surjective
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_06.hex_77.Thm_GlobalTheory_SmGL_isSmooth_jac
import Theorems.hex_14.hex_2e.Thm_GlobalTheory_SmGL_jhMult_congr_left
import Theorems.hex_9a.hex_9d.Thm_GroundTheory_Automorphic_IsSubquotient_trans
import Theorems.hex_29.hex_8a.Thm_GroundTheory_Automorphic_Parabolic_Refines_trans
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.Seg GlobalTheory.JacStages GlobalTheory.JacStagesExact
namespace GlobalTheory.CompanionTheory.JmTrans
section Index
variable {s N : ℕ}
variable {y : Fin s → ℕ} {c : Fin s → ℕ} {x : ∀ a, Fin (c a) → ℕ}
end Index
section Exact
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {s : ℕ} {d : Fin s → ℕ} {t : Fin s → ℕ} {d' : ∀ a, Fin (t a) → ℕ}
  {U V W Y : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup Y] [Module ℂ Y]
end Exact
private theorem map_surjective_lemma_9 {ι : Type} {M₀ N₀ : ι → Type} [∀ a, AddCommGroup (M₀ a)]
    [∀ a, Module ℂ (M₀ a)] [∀ a, AddCommGroup (N₀ a)] [∀ a, Module ℂ (N₀ a)] (f : ∀ a, M₀ a →ₗ[ℂ] N₀ a)
    (hf : ∀ a, Function.Surjective (f a)) : Function.Surjective (PiTensorProduct.map f) := by
  rw [← LinearMap.range_eq_top, eq_top_iff, ← PiTensorProduct.span_tprod_eq_top, Submodule.span_le]
  rintro _ ⟨z, rfl⟩
  choose w hw using fun a => hf a (z a)
  refine ⟨PiTensorProduct.tprod ℂ w, ?_⟩
  rw [PiTensorProduct.map_tprod]
  congr 1
  funext a
  exact hw a
private theorem isSubquotient_piTensor_lemma_10 {ι : Type} {Γ Y₀ Z₀ : ι → Type} [∀ a, Group (Γ a)]
    [∀ a, AddCommGroup (Y₀ a)] [∀ a, Module ℂ (Y₀ a)] [∀ a, AddCommGroup (Z₀ a)] [∀ a, Module ℂ (Z₀ a)]
    {σ : ∀ a, Representation ℂ (Γ a) (Z₀ a)} {ρ : ∀ a, Representation ℂ (Γ a) (Y₀ a)}
    (h : ∀ a, IsSubquotient (σ a) (ρ a)) : IsSubquotient (piTensor σ) (piTensor ρ) := by
  classical
  choose S f hf using h
  have hL : ∀ a, ∃ L : Y₀ a →ₗ[ℂ] ↥(S a).toSubmodule, L ∘ₗ (S a).toSubmodule.subtype = LinearMap.id :=
    fun a => LinearMap.exists_leftInverse_of_injective _ (Submodule.ker_subtype _)
  choose L hL using hL
  have key : ∀ g : ∀ a, Γ a, piTensor ρ g ∘ₗ PiTensorProduct.map (fun a => (S a).toSubmodule.subtype) =
      PiTensorProduct.map (fun a => (S a).toSubmodule.subtype) ∘ₗ
        piTensor (fun a => (S a).toRepresentation) g := by
    intro g
    show PiTensorProduct.map (fun a => ρ a (g a)) ∘ₗ PiTensorProduct.map (fun a => (S a).toSubmodule.subtype) =
      PiTensorProduct.map (fun a => (S a).toSubmodule.subtype) ∘ₗ
        PiTensorProduct.map (fun a => (S a).toRepresentation (g a))
    rw [← PiTensorProduct.map_comp, ← PiTensorProduct.map_comp]
    rfl
  have hΦ : PiTensorProduct.map (fun a => (f a).toLinearMap ∘ₗ L a) ∘ₗ
      PiTensorProduct.map (fun a => (S a).toSubmodule.subtype) =
        PiTensorProduct.map fun a => (f a).toLinearMap := by
    rw [← PiTensorProduct.map_comp]
    congr 1
    funext a
    rw [LinearMap.comp_assoc, hL a, LinearMap.comp_id]
  have hf' : ∀ g : ∀ a, Γ a, PiTensorProduct.map (fun a => (f a).toLinearMap) ∘ₗ
      piTensor (fun a => (S a).toRepresentation) g =
        piTensor σ g ∘ₗ PiTensorProduct.map (fun a => (f a).toLinearMap) := by
    intro g
    show PiTensorProduct.map (fun a => (f a).toLinearMap) ∘ₗ
        PiTensorProduct.map (fun a => (S a).toRepresentation (g a)) =
      PiTensorProduct.map (fun a => σ a (g a)) ∘ₗ PiTensorProduct.map (fun a => (f a).toLinearMap)
    rw [← PiTensorProduct.map_comp, ← PiTensorProduct.map_comp]
    congr 1
    funext a
    exact (f a).isIntertwining' (g a)
  let M : Subrepresentation (piTensor ρ) :=
    ⟨LinearMap.range (PiTensorProduct.map fun a => (S a).toSubmodule.subtype), by
      rintro g _ ⟨t, rfl⟩
      exact ⟨piTensor (fun a => (S a).toRepresentation) g t, (LinearMap.congr_fun (key g) t).symm⟩⟩
  refine ⟨M, ⟨PiTensorProduct.map (fun a => (f a).toLinearMap ∘ₗ L a) ∘ₗ M.toSubmodule.subtype, ?_⟩, ?_⟩
  · intro g
    refine LinearMap.ext fun m => ?_
    obtain ⟨v, t, rfl⟩ := m
    show PiTensorProduct.map (fun a => (f a).toLinearMap ∘ₗ L a)
        (piTensor ρ g (PiTensorProduct.map (fun a => (S a).toSubmodule.subtype) t)) =
      piTensor σ g (PiTensorProduct.map (fun a => (f a).toLinearMap ∘ₗ L a)
        (PiTensorProduct.map (fun a => (S a).toSubmodule.subtype) t))
    have e1 : piTensor ρ g (PiTensorProduct.map (fun a => (S a).toSubmodule.subtype) t) =
        PiTensorProduct.map (fun a => (S a).toSubmodule.subtype)
          (piTensor (fun a => (S a).toRepresentation) g t) := LinearMap.congr_fun (key g) t
    have e2 : ∀ u, PiTensorProduct.map (fun a => (f a).toLinearMap ∘ₗ L a)
        (PiTensorProduct.map (fun a => (S a).toSubmodule.subtype) u) =
          PiTensorProduct.map (fun a => (f a).toLinearMap) u := fun u => LinearMap.congr_fun hΦ u
    have e3 : PiTensorProduct.map (fun a => (f a).toLinearMap) (piTensor (fun a => (S a).toRepresentation) g t) =
        piTensor σ g (PiTensorProduct.map (fun a => (f a).toLinearMap) t) := LinearMap.congr_fun (hf' g) t
    rw [e1, e2, e2]
    exact e3
  · intro z
    obtain ⟨t, ht⟩ := map_surjective_lemma_9 (fun a => (f a).toLinearMap) (fun a => hf a) z
    refine ⟨⟨PiTensorProduct.map (fun a => (S a).toSubmodule.subtype) t, t, rfl⟩, ?_⟩
    show PiTensorProduct.map (fun a => (f a).toLinearMap ∘ₗ L a)
        (PiTensorProduct.map (fun a => (S a).toSubmodule.subtype) t) = z
    have e2 : PiTensorProduct.map (fun a => (f a).toLinearMap ∘ₗ L a)
        (PiTensorProduct.map (fun a => (S a).toSubmodule.subtype) t) =
          PiTensorProduct.map (fun a => (f a).toLinearMap) t := LinearMap.congr_fun hΦ t
    rw [e2]
    exact ht
end GlobalTheory.CompanionTheory.JmTrans
end
end

set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.Seg GlobalTheory.JacStages GlobalTheory.JacStagesExact
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.JmTrans
namespace GlobalTheory.CompanionTheory.JmTrans
theorem _root_.solution : ∀ {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (hA : GlobalTheory.Published.IrreducibleAdmissibleGL) {s N : ℕ} (y : Fin s → IrrGL k) (hy : ∑ a, (y a).1 = N) (c : Fin s → ℕ) (x : ∀ a, Fin (c a) → IrrGL k) (hx : ∀ a, ∑ i, (x a i).1 = (y a).1) (hcat : ∑ i, (concat c x i).1 = N) (hpos : ∀ a, 1 ≤ jm (x a) (hx a) (y a).rep) {V : Type} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin N) k) V) (hs : IsSmooth π) (hfl : HasFiniteLength π), jm y hy π ≤ jm (concat c x) hcat π := by
  intro k _ _ _ _ hA s N y hy c x hx hcat hpos V _ _ π hs _
  classical
  let e := stdBlocks (fun a => (y a).1) hy
  let e' : ∀ a, (Σ i, Fin ((x a i).1)) ≃ Fin ((y a).1) := fun a => stdBlocks (fun i => (x a i).1) (hx a)
  have hcat' : ∑ l : Fin (∑ a, c a), (x (finSigmaFinEquiv.symm l).1 (finSigmaFinEquiv.symm l).2).1 = N := hcat
  have hE : refinePlace e e' =
      stdBlocks (fun l => (x (finSigmaFinEquiv.symm l).1 (finSigmaFinEquiv.symm l).2).1) hcat' :=
    refinePlace_stdBlocks (y := fun a => (y a).1) (x := fun a i => (x a i).1) hy hx hcat'
  have hσ : Representation.IsIrreducible
      ((piTensor fun l => (x (finSigmaFinEquiv.symm l).1 (finSigmaFinEquiv.symm l).2).rep).comp
        (GlobalTheory.JacStages.flatHom fun a b => GL (Fin (x a b).1) k)) :=
    GlobalTheory.FinGL.Transport.isIrreducible_comp
      (piTensor fun l => (x (finSigmaFinEquiv.symm l).1 (finSigmaFinEquiv.symm l).2).rep)
      (GlobalTheory.JacStages.flatHom fun a b => GL (Fin (x a b).1) k)
      (GlobalTheory.JacStages.flatHom_surjective (fun a b => GL (Fin (x a b).1) k))
      (GlobalTheory.CompanionTheory.SocleJm.isIrreducible_piTensor hA (concat c x))
  have hρ : IsSmooth (jac e π) := GlobalTheory.SmGL.isSmooth_jac e hs
  have hτ : IsSubquotient
      ((piTensor fun l => (x (finSigmaFinEquiv.symm l).1 (finSigmaFinEquiv.symm l).2).rep).comp
        (GlobalTheory.JacStages.flatHom fun a b => GL (Fin (x a b).1) k))
      (relJacD e' (piTensor fun a => (y a).rep)) := by
    obtain ⟨φ1⟩ := GlobalTheory.JacStages.piTensor_flatHom_equiv s c _ _ (fun a b => (x a b).rep)
    obtain ⟨φ2⟩ := GlobalTheory.JacStages.relJacD_piTensor_equiv k s (fun a => (y a).1) c (fun a b => (x a b).1) e' _
      (fun a => (y a).rep)
    refine GlobalTheory.JHMult.jhMult_ne_zero_iff.1 ?_
    refine ((GlobalTheory.SmGL.jhMult_congr_left φ1 _).trans (GlobalTheory.SmGL.jhMult_congr_right _ φ2)).trans_ne ?_
    refine GlobalTheory.JHMult.jhMult_ne_zero_iff.2 (isSubquotient_piTensor_lemma_10 fun a => ?_)
    refine GlobalTheory.JHMult.jhMult_ne_zero_iff.1 ?_
    exact Order.one_le_iff_ne_zero.1 (hpos a)
  obtain ⟨φ3⟩ := GlobalTheory.JacStagesProof.jac_refinePlace_equiv k s N (fun a => (y a).1) e c (fun a b => (x a b).1) e' V π
  calc Zc.jm y hy π = jhMult (piTensor fun a => (y a).rep) (jac e π) := rfl
    _ ≤ jhMult ((piTensor fun l => (x (finSigmaFinEquiv.symm l).1 (finSigmaFinEquiv.symm l).2).rep).comp
          (GlobalTheory.JacStages.flatHom fun a b => GL (Fin (x a b).1) k)) (relJacD e' (jac e π)) :=
        jhMult_le_relJacD e' hσ hρ hτ
    _ = jhMult ((piTensor fun l => (x (finSigmaFinEquiv.symm l).1 (finSigmaFinEquiv.symm l).2).rep).comp
          (GlobalTheory.JacStages.flatHom fun a b => GL (Fin (x a b).1) k))
          ((jac (refinePlace e e') π).comp (GlobalTheory.JacStages.flatHom fun a b => GL (Fin (x a b).1) k)) :=
        (GlobalTheory.SmGL.jhMult_congr_right _ φ3).symm
    _ = jhMult (piTensor fun l => (x (finSigmaFinEquiv.symm l).1 (finSigmaFinEquiv.symm l).2).rep)
          (jac (refinePlace e e') π) :=
        GlobalTheory.SmGL.EmptyBlocks.jhMult_comp_surjective _ (GlobalTheory.JacStages.flatHom_surjective _) _ _
    _ = Zc.jm (concat c x) hcat π := by
        rw [hE]
        rfl
end GlobalTheory.CompanionTheory.JmTrans
