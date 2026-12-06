-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Hypotheses__TD_occurs_of_embedding_d045082c327c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:37:02.933523+00:00
-- url     : https://prove2.me/submissions/d5a5a8b8-f291-40dd-beb4-2f2ba2410c10

import Mathlib
import Definitions.hex_2d.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSubquotientCompMulSingle
import Definitions.hex_ec.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LanglandsClassificationCuspidalSupport
import Definitions.hex_ce.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LanglandsDistinctCuspidalPairEmbedding
import Definitions.hex_33.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ParabolicProductEquivProductOfPartitionStatement
import Definitions.hex_e2.hex_32.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CuspidalPairIrreducibleProduct
import Definitions.hex_56.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivProdIrrTw
import Definitions.hex_70.hex_12.Def_CompanionTheory_AutomorphicTheory_HeckeStandardModules_EqZeroOfCompAt
import Definitions.hex_86.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsIrreducibleOfJhMultEqOne
import Theorems.hex_c7.hex_ee.Thm_Formalism_L2_DIV_CoF_val_injective
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_f9.hex_6c.Thm_Formalism_L2_NT_IsTeich_injective
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_f7.hex_d4.Thm_GlobalTheory_AutMult_Contains_of_injective
import Theorems.hex_e8.hex_2c.Thm_GlobalTheory_CuspRep_ParLaws_isSubquotient_comp
import Theorems.hex_be.hex_55.Thm_GlobalTheory_Dec_IsZEigen_smooth
import Theorems.hex_6b.hex_39.Thm_GlobalTheory_Dec_IsZFinite_smooth
import Theorems.hex_9f.hex_7e.Thm_GlobalTheory_IrrSubquot_exists_irreducible_subquotient
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_3c.hex_b2.Thm_GlobalTheory_JHMult_jhMult_ne_zero_iff
import Theorems.hex_64.hex_63.Thm_GlobalTheory_JacquetExact_isSubquotient_jac
import Theorems.hex_37.hex_81.Thm_GlobalTheory_LocGL_HasSupport_isSmooth
import Theorems.hex_da.hex_6a.Thm_GlobalTheory_LocGL_SupportUnique_isSubquotient_comp
import Theorems.hex_a7.hex_2e.Thm_GlobalTheory_LocGL_SupportUnique_isSubquotient_factor
import Theorems.hex_12.hex_67.Thm_GlobalTheory_LocGL_SupportUnique_nonempty_equiv_of_isSubquotient
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_d3.hex_fd.Thm_GlobalTheory_SmGL_IsSubquotient_isSmooth
import Theorems.hex_5d.hex_19.Thm_GlobalTheory_SmGL_IsSubquotient_of_injective
import Theorems.hex_85.hex_54.Thm_GlobalTheory_SmGL_IsSubquotient_of_surjective
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_23.hex_3a.Thm_GlobalTheory_SmGL_Model_nontrivial_of_isIrreducible
import Theorems.hex_dd.hex_8d.Thm_GlobalTheory_SmGL_isSmooth_comp
import Theorems.hex_06.hex_77.Thm_GlobalTheory_SmGL_isSmooth_jac
import Theorems.hex_d4.hex_88.Thm_GlobalTheory_SmGL_isSmooth_parInd
import Theorems.hex_76.hex_5b.Thm_GlobalTheory_T_piExteriorTensor_smoothIrreducible_isIrreducible
import Theorems.hex_1b.hex_1f.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__TD_jhMult_jac_multiProd_0783eae9c113
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_0b.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Holo_smooth
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.TD
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.Published GlobalTheory.LocGL.SupportUnique GlobalTheory.SplitRead GlobalTheory.JHMult
set_option synthInstance.maxHeartbeats 400000
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {V W Y : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [AddCommGroup Y] [Module ℂ Y]
namespace GlobalTheory.CompanionTheory.Hypotheses₂.TD
theorem _root_.solution (hG : GeometricLemma) (hBZ : BernsteinZelevinskyFiniteness) {d : Fin 2 → ℕ}
    (p : ∀ i, Irr k (d i)) {A : Fin 2 → Multiset (IrrGL k)} (hA : ∀ i, HasSupport (p i).π (A i))
    (hAB : ∀ x ∈ A 0, x ∉ A 1) {N : ℕ} (e : (Σ i, Fin (d i)) ≃ Fin N) (Q : Irr k N)
    (hQ : IsSubquotient Q.π (multiProd e fun i => (p i).π))
    {X : Fin 2 → Type} [∀ i, AddCommGroup (X i)] [∀ i, Module ℂ (X i)]
    (F : ∀ i, Representation ℂ (GL (Fin (d i)) k) (X i)) (hFs : ∀ i, IsSmooth (F i))
    (hF : ∀ i (y : IrrRep (GL (Fin (d i)) k)), IsSubquotient y.ρ (F i) → HasSupport y.ρ (A i))
    (φ : Q.π.IntertwiningMap (multiProd e F)) (hφ : Function.Injective φ) :
    IsSubquotient (piTensor fun i => (p i).π) (jac e Q.π) := by
  have hirr : (piTensor fun i => (p i).π).IsIrreducible := GlobalTheory.T.piExteriorTensor_smoothIrreducible_isIrreducible hBZ k _ _ fun i => (p i).toIrrRep
  haveI := GlobalTheory.SmGL.Model.nontrivial_of_isIrreducible Q.irr

  let ψ := Model.evalOne e φ
  have hψ : ∃ x, ψ x ≠ 0 := by
    obtain ⟨v, hv⟩ := exists_ne (0 : Q.V)
    have h1 : φ v ≠ 0 := fun h => hv (hφ (by rw [h, map_zero]))
    obtain ⟨g, hg⟩ : ∃ g, (φ v).1.1 g ≠ 0 := by
      by_contra hn
      push_neg at hn
      exact h1 (Subtype.ext (Subtype.ext (funext hn)))
    refine ⟨Submodule.Quotient.mk (Q.π g v), fun h => hg ?_⟩
    have h2 : (φ (Q.π g v)).1.1 1 = 0 := h
    rw [φ.isIntertwining] at h2
    have h3 : (φ v).1.1 (1 * g) = 0 := h2
    rwa [one_mul] at h3
  obtain ⟨x₀, hx₀⟩ := hψ
  let R : Subrepresentation (piTensor F) := ⟨LinearMap.range ψ.toLinearMap, by
    rintro g _ ⟨x, rfl⟩
    exact ⟨jac e Q.π g x, ψ.isIntertwining _ _ g x⟩⟩
  have hRn : Nontrivial R.toSubmodule :=
    ⟨⟨⟨ψ x₀, ⟨x₀, rfl⟩⟩, 0, fun h => hx₀ (congrArg Subtype.val h)⟩⟩
  have hRF : IsSubquotient R.toRepresentation (piTensor F) :=
    .of_injective ⟨R.toSubmodule.subtype, fun _ => rfl⟩ Subtype.val_injective
  have hRJ : IsSubquotient R.toRepresentation (jac e Q.π) :=
    .of_surjective ⟨LinearMap.codRestrict R.toSubmodule ψ.toLinearMap (fun x => ⟨x, rfl⟩), fun g =>
      LinearMap.ext fun x => Subtype.ext (ψ.isIntertwining _ _ g x)⟩ (by
        rintro ⟨_, x, rfl⟩
        exact ⟨x, rfl⟩)
  obtain ⟨Z, _, _, τ, hτ, hτR⟩ := GlobalTheory.IrrSubquot.exists_irreducible_subquotient _ _ R.toRepresentation hRn
  have hτJ := hτR.trans hRJ
  have hτF := hτR.trans hRF
  have hτs : IsSmooth τ := hτJ.isSmooth (isSmooth_jac e Q.smooth)
  have hy : ∀ j, ∃ y : IrrRep (GL (Fin (d j)) k), IsSubquotient y.ρ
      (τ.comp (MonoidHom.mulSingle (fun j => GL (Fin (d j)) k) j) : Representation ℂ (GL (Fin (d j)) k) Z) := by
    intro j
    obtain ⟨X', _, _, υ, hυ, hυs⟩ := GlobalTheory.IrrSubquot.exists_irreducible_subquotient _ _
      (τ.comp (MonoidHom.mulSingle (fun j => GL (Fin (d j)) k) j))
      (GlobalTheory.SmGL.Model.nontrivial_of_isIrreducible hτ)
    exact ⟨⟨X', υ, hυs.isSmooth (isSmooth_comp hτs _
      (continuous_mulSingle (A := fun j => GL (Fin (d j)) k) j)), hυ⟩, hυs⟩
  choose y hy using hy
  have hys : ∀ j, HasSupport (y j).ρ (A j) := fun j =>
    hF j (y j) (isSubquotient_factor F j (y j).irr ((hy j).trans (isSubquotient_comp hτF _)))
  have h1 := jhMult_jac_multiProd hG hBZ p hA hAB e e hτ hτs y hy hys
  have h2 : jhMult τ (jac e (multiProd e fun i => (p i).π)) ≠ 0 :=
    jhMult_ne_zero_iff.2 (hτJ.trans (GlobalTheory.JacquetExact.isSubquotient_jac e (isSmooth_parInd _ _) hQ))
  rw [h1] at h2
  obtain ⟨θ⟩ := nonempty_equiv_of_isSubquotient hτ hirr (jhMult_ne_zero_iff.1 h2)
  exact (IsSubquotient.of_injective θ.toIntertwiningMap θ.toLinearEquiv.injective).trans hτJ
end GlobalTheory.CompanionTheory.Hypotheses₂.TD
