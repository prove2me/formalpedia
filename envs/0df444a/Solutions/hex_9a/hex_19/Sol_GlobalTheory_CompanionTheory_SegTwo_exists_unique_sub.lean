-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SegTwo.exists_unique_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:47:53.285697+00:00
-- url     : https://prove2.me/submissions/ddc8abfc-2442-4e41-a37d-189a39ae4c9c

import Mathlib
import Definitions.hex_bf.hex_78.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_SegmentRepresentation
import Definitions.hex_1e.hex_d7.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_BernsteinZelevinskyGL_TopAdm
import Definitions.hex_02.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyEquivOfJhMultNeZero
import Definitions.hex_8f.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_BernsteinZelevinskyFiniteness
import Definitions.hex_8e.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_GeometricLemma
import Definitions.hex_5c.hex_46.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetMultiplicityPos
import Definitions.hex_83.hex_03.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetMultiplicityCuspidalProduct
import Definitions.hex_18.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetMultiplicitySubquotientLe
import Definitions.hex_2e.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IrreducibleSubquotientCuspidalPermutation
import Definitions.hex_07.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FineJacquetSegmentLengthTwo
import Definitions.hex_46.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SizeMatrixPermutationEquivsExist
import Definitions.hex_74.hex_91.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ToQuotEqZeroIff
import Theorems.hex_54.hex_60.Thm_GlobalTheory_CompanionTheory_SegTwo_toQuot_surjective
import Theorems.hex_e8.hex_18.Thm_GlobalTheory_CompanionTheory_SegTwo_toQuot_eq_zero_iff
import Theorems.hex_b5.hex_5c.Thm_GlobalTheory_CompanionTheory_SegTwo_incl_injective
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_96.hex_c9.Thm_Formalism_L2_NG_AlgWt_Iso_refl
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_75.hex_82.Thm_Formalism_L2_NG_IsoRep_refl
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_f9.hex_6c.Thm_Formalism_L2_NT_IsTeich_injective
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_f7.hex_d4.Thm_GlobalTheory_AutMult_Contains_of_injective
import Theorems.hex_65.hex_48.Thm_GlobalTheory_AutMult_IsIsotypicAlg_refl
import Theorems.hex_92.hex_8c.Thm_GlobalTheory_CompanionTheory_JmMono_jhMult_le_of_isSubquotient
import Theorems.hex_4b.hex_6b.Thm_GlobalTheory_CompanionTheory_SegFine2_two_le_jhMult_of_map
import Theorems.hex_73.hex_66.Thm_GlobalTheory_CuspFactor_irr_of_atom
import Theorems.hex_54.hex_6c.Thm_GlobalTheory_CuspMult_IsFinIso_refl
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_6b.hex_9c.Thm_GlobalTheory_JHMult_jhMult_exact
import Theorems.hex_3c.hex_b2.Thm_GlobalTheory_JHMult_jhMult_ne_zero_iff
import Theorems.hex_bd.hex_98.Thm_GlobalTheory_JacquetExact_jacMap_injective
import Theorems.hex_37.hex_81.Thm_GlobalTheory_LocGL_HasSupport_isSmooth
import Theorems.hex_13.hex_26.Thm_GlobalTheory_LocLanglands_PlaceIso_refl
import Theorems.hex_7e.hex_6b.Thm_GlobalTheory_LvT_Shared_refl
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_1e.hex_71.Thm_GlobalTheory_OneFunctional_Iso_refl
import Theorems.hex_22.hex_a8.Thm_GlobalTheory_OneFunctional_Iso_symm
import Theorems.hex_7e.hex_eb.Thm_GlobalTheory_OneFunctional_Iso_trans
import Theorems.hex_b7.hex_75.Thm_GlobalTheory_ProdReorder_Commutes_symm
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_d3.hex_fd.Thm_GlobalTheory_SmGL_IsSubquotient_isSmooth
import Theorems.hex_5d.hex_19.Thm_GlobalTheory_SmGL_IsSubquotient_of_injective
import Theorems.hex_85.hex_54.Thm_GlobalTheory_SmGL_IsSubquotient_of_surjective
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_1e.hex_20.Thm_GroundTheory_Automorphic_IsSubquotient_of_injective
import Theorems.hex_4a.hex_15.Thm_GroundTheory_Automorphic_IsSubquotient_of_surjective
import Theorems.hex_9a.hex_9d.Thm_GroundTheory_Automorphic_IsSubquotient_trans
import Theorems.hex_84.hex_48.Thm_GroundTheory_Automorphic_Parabolic_Refines_refl
import Theorems.hex_29.hex_8a.Thm_GroundTheory_Automorphic_Parabolic_Refines_trans
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.Seg
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SegTwo
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.CompanionTheory.SegTwo
theorem _root_.solution {s N : ℕ} {d : Fin s → ℕ} (e : (Σ a, Fin (d a)) ≃ Fin N) {V Y₀ Y₁ : Type}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup Y₀] [Module ℂ Y₀] [AddCommGroup Y₁] [Module ℂ Y₁]
    {P : Representation ℂ (GL (Fin N) k) V} (hP : IsSmooth P) (hfl : HasFiniteLength P)
    (hne : (⊥ : Subrepresentation P) ≠ ⊤) (hred : ¬ P.IsIrreducible)
    {τ₀ : Representation ℂ (Levi k fun a => Fin (d a)) Y₀}
    {τ₁ : Representation ℂ (Levi k fun a => Fin (d a)) Y₁}
    (h₀ : τ₀.IsIrreducible) (h₁ : τ₁.IsIrreducible)
    (m₀ : jhMult τ₀ (jac e P) ≤ 1) (m₁ : jhMult τ₁ (jac e P) ≤ 1)
    (hcase : ∀ (Y : Type) [AddCommGroup Y] [Module ℂ Y]
      (τ : Representation ℂ (Levi k fun a => Fin (d a)) Y), τ.IsIrreducible → IsSubquotient τ (jac e P) →
        Nonempty (τ.Equiv τ₀) ∨ Nonempty (τ.Equiv τ₁))
    (hF : ∀ S : Subrepresentation P, S.toRepresentation.IsIrreducible →
      ∃ q : (jac e S.toRepresentation).IntertwiningMap τ₀, Function.Surjective q)
    (hQ : ∀ (U : Type) [AddCommGroup U] [Module ℂ U] (Q : Representation ℂ (GL (Fin N) k) U),
      IsSmooth Q → Q.IsIrreducible → IsSubquotient Q P →
        IsSubquotient τ₀ (jac e Q) ∨ IsSubquotient τ₁ (jac e Q))
    (hJ : ∀ S : Subrepresentation P, S.toRepresentation.IsIrreducible →
      HasFiniteLength (jac e S.toRepresentation)) :
    ∃ S : Subrepresentation P, S.toRepresentation.IsIrreducible ∧
      (∀ S' : Subrepresentation P, S'.toRepresentation.IsIrreducible → S' = S) ∧
      Nonempty ((jac e S.toRepresentation).Equiv τ₀) := by
  classical
  have two_le_one : ¬ (2 : ℕ∞) ≤ 1 := by norm_num
  haveI : WellFoundedLT (Subrepresentation P) := ((hasFiniteLength_iff_wellFounded _).1 hfl).2
  haveI : WellFoundedGT (Subrepresentation P) := ((hasFiniteLength_iff_wellFounded _).1 hfl).1
  haveI : IsAtomic (Subrepresentation P) := isAtomic_of_orderBot_wellFounded_lt wellFounded_lt
  obtain ⟨S, hSa, -⟩ := (eq_bot_or_exists_atom_le (⊤ : Subrepresentation P)).resolve_left hne.symm
  have hS : S.toRepresentation.IsIrreducible := GlobalTheory.CuspFactor.irr_of_atom _ S hSa
  have hStop : S ≠ ⊤ := by
    rintro rfl
    exact hred (isSimpleOrder_iff_isAtom_top.2 hSa)
  obtain ⟨C, hC, hSC⟩ := (eq_top_or_exists_le_coatom S).resolve_left hStop
  have hCi : (subQuot ⊤ C).IsIrreducible := isIrreducible_subQuot hC.covBy_top
  have hf := toQuot_surjective P C
  obtain ⟨q, hq⟩ := hF S hS
  have hsub0 : IsSubquotient τ₀ (jac e S.toRepresentation) := .of_surjective q hq
  have hQs : IsSubquotient (subQuot ⊤ C) P := .of_surjective (toQuot P C) hf
  have hSP : IsSubquotient (jac e S.toRepresentation) (jac e P) :=
    .of_injective (jacMap e (incl S)) (GlobalTheory.JacquetExact.jacMap_injective e hP (incl S) (incl_injective S))
  have hz : ∀ z, toQuot P C (incl S z) = 0 := fun z =>
    (toQuot_eq_zero_iff P C _).2 (hSC z.2)
  have hno : ¬ IsSubquotient τ₀ (jac e (subQuot ⊤ C)) := fun h => two_le_one
    ((GlobalTheory.CompanionTheory.SegFine2.two_le_jhMult_of_map e hP (toQuot P C) hf (incl S) (incl_injective S) hz h₀ hsub0 h).trans m₀)
  have hq1 : IsSubquotient τ₁ (jac e (subQuot ⊤ C)) :=
    (hQ _ _ (hQs.isSmooth hP) hCi hQs).resolve_left hno
  have hno1 : ¬ IsSubquotient τ₁ (jac e S.toRepresentation) := fun h => two_le_one
    ((GlobalTheory.CompanionTheory.SegFine2.two_le_jhMult_of_map e hP (toQuot P C) hf (incl S) (incl_injective S) hz h₁ h hq1).trans m₁)
  refine ⟨S, hS, fun S' hS' => ?_, ?_⟩
  · by_contra hne'
    have ha' : IsAtom S' := by
      have h := isAtom_range hS' (incl S') (incl_injective S')
      have e' : (incl S').range = S' := Subrepresentation.toSubmodule_injective (Submodule.range_subtype _)
      rwa [e'] at h
    have hdis : S ⊓ S' = ⊥ := (hSa.disjoint_of_ne ha' (Ne.symm hne')).eq_bot
    let c : S.toRepresentation.IntertwiningMap (subQuot ⊤ S') :=
      ⟨(toQuot P S').toLinearMap ∘ₗ (incl S).toLinearMap, fun g => LinearMap.ext fun v =>
        ((toQuot P S').isIntertwining _ _ g _)⟩
    have hc : Function.Injective c := (injective_iff_map_eq_zero c).2 fun v hv => by
      have h1 : (v : V) ∈ S'.toSubmodule := (toQuot_eq_zero_iff P S' _).1 hv
      have h2 : (v : V) ∈ (S ⊓ S').toSubmodule := ⟨v.2, h1⟩
      rw [hdis] at h2
      exact Subtype.ext h2
    have h2 : IsSubquotient τ₀ (jac e (subQuot ⊤ S')) :=
      hsub0.trans (.of_injective (jacMap e c) (GlobalTheory.JacquetExact.jacMap_injective e
        ((IsSubquotient.of_surjective (toQuot P S') (toQuot_surjective P S')).isSmooth hP) c hc))
    obtain ⟨q', hq'⟩ := hF S' hS'
    exact two_le_one ((GlobalTheory.CompanionTheory.SegFine2.two_le_jhMult_of_map e hP (toQuot P S') (toQuot_surjective P S')
      (incl S') (incl_injective S') (fun z => (toQuot_eq_zero_iff P S' _).2 z.2) h₀
      (.of_surjective q' hq') h2).trans m₀)
  · have hinj : Function.Injective q := by
      let K : Subrepresentation (jac e S.toRepresentation) := ⟨LinearMap.ker q.toLinearMap, fun g x hx => by
        show q (jac e S.toRepresentation g x) = 0
        rw [q.isIntertwining]
        have hx' : q x = 0 := hx
        rw [hx', map_zero]⟩
      by_contra hni
      have hK : K ≠ ⊥ := fun h => hni ((injective_iff_map_eq_zero q).2 fun x hx => by
        have h1 : x ∈ K.toSubmodule := hx
        rw [h] at h1
        exact h1)
      haveI : WellFoundedLT (Subrepresentation (jac e S.toRepresentation)) :=
        ((hasFiniteLength_iff_wellFounded _).1 (hJ S hS)).2
      haveI : IsAtomic (Subrepresentation (jac e S.toRepresentation)) :=
        isAtomic_of_orderBot_wellFounded_lt wellFounded_lt
      obtain ⟨A, hA, hAK⟩ := (eq_bot_or_exists_atom_le K).resolve_left hK
      have hAi : A.toRepresentation.IsIrreducible := GlobalTheory.CuspFactor.irr_of_atom _ A hA
      have hAs : IsSubquotient A.toRepresentation (jac e S.toRepresentation) :=
        .of_injective (incl A) (incl_injective A)
      rcases hcase _ _ hAi (hAs.trans hSP) with ⟨⟨φ⟩⟩ | ⟨⟨φ⟩⟩
      · have hadd := jhMult_exact (incl K) q h₀ (incl_injective K) hq (fun u => u.2)
          (fun v hv => ⟨⟨v, hv⟩, rfl⟩)
        let a : A.toRepresentation.IntertwiningMap K.toRepresentation :=
          ⟨LinearMap.codRestrict K.toSubmodule (incl A).toLinearMap (fun x => hAK x.2), fun g => LinearMap.ext fun x =>
            Subtype.ext ((incl A).isIntertwining _ _ g x)⟩
        have ha : Function.Injective a := fun x y h => incl_injective A (congrArg K.toSubmodule.subtype h)
        have a1 : jhMult τ₀ K.toRepresentation ≠ 0 := jhMult_ne_zero_iff.2
          (IsSubquotient.trans (.of_injective φ.symm.toIntertwiningMap φ.symm.toLinearEquiv.injective)
            (.of_injective a ha))
        have a2 : jhMult τ₀ τ₀ ≠ 0 := jhMult_ne_zero_iff.2 (.refl _)
        have h5 := ENat.one_le_iff_ne_zero.2 a1
        have h6 := ENat.one_le_iff_ne_zero.2 a2
        have h7 : (2 : ℕ∞) ≤ jhMult τ₀ (jac e S.toRepresentation) := by
          rw [hadd]
          exact (by norm_num : (2 : ℕ∞) = 1 + 1).le.trans (add_le_add h5 h6)
        exact two_le_one ((h7.trans (GlobalTheory.CompanionTheory.JmMono.jhMult_le_of_isSubquotient τ₀ hSP)).trans m₀)
      · exact hno1 (IsSubquotient.trans
          (.of_injective φ.symm.toIntertwiningMap φ.symm.toLinearEquiv.injective) hAs)
    exact ⟨LocGL.equivOfBijective q ⟨hinj, hq⟩⟩
end GlobalTheory.CompanionTheory.SegTwo
