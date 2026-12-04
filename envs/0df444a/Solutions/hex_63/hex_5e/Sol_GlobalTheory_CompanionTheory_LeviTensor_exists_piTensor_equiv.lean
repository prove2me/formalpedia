-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LeviTensor.exists_piTensor_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T03:26:05.883987+00:00
-- url     : https://prove2.me/submissions/d4665c4b-69f6-45d2-8ff7-57c930db4831

import Mathlib
import Definitions.hex_5e.hex_58.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_FineJacquetModules_SegDefs
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_bf.hex_78.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_SegmentRepresentation
import Definitions.hex_19.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrreducibleAdmissibleDecomposableCompEquiv
import Definitions.hex_53.hex_16.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContractsTensorProductChain
import Definitions.hex_a7.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyEquivProdChosenIrrGLPairDegreeZero
import Definitions.hex_29.hex_75.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ParabolicInductionFiniteLength
import Definitions.hex_8a.hex_d7.Def_GroundTheory_AutomorphicForms_GLnLocal
import Definitions.hex_e7.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdmissibleOfFiniteLengthSubquotients
import Definitions.hex_be.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDimensionalOfSmIndFixed
import Definitions.hex_67.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsIrreducibleOfFixed
import Definitions.hex_bd.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EqZeroOfSumApplyEqZero
import Definitions.hex_4a.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviIrreducibleTensorDecomposition
import Theorems.hex_b5.hex_08.Thm_GlobalTheory_CompanionTheory_LeviTensor_exists_extTensor_equiv
import Theorems.hex_e6.hex_e2.Thm_GlobalTheory_CompanionTheory_LeviTensor_hasCOBasis_pi
import Theorems.hex_8d.hex_9d.Thm_GlobalTheory_CompanionTheory_LeviTensor_piTensor_succ_equiv
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_ab.hex_2d.Thm_GlobalTheory_CuspMult_isAdmissible_comp_equiv
import Theorems.hex_ec.hex_79.Thm_GlobalTheory_CuspMult_isIrreducible_comp_mulEquiv
import Theorems.hex_a0.hex_5f.Thm_GlobalTheory_LocGL_exists_linearEquiv_of_subsingleton
import Theorems.hex_22.hex_a8.Thm_GlobalTheory_OneFunctional_Iso_symm
import Theorems.hex_7e.hex_eb.Thm_GlobalTheory_OneFunctional_Iso_trans
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_9a.hex_9d.Thm_GroundTheory_Automorphic_IsSubquotient_trans
import Theorems.hex_29.hex_8a.Thm_GroundTheory_Automorphic_Parabolic_Refines_trans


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
open scoped TensorProduct Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LeviTensor
variable {V : Type} [AddCommGroup V] [Module ℂ V]
namespace GlobalTheory.CompanionTheory.LeviTensor
theorem _root_.solution : ∀ (s : ℕ) (Γ : Fin s → Type) [∀ a, Group (Γ a)] [∀ a, TopologicalSpace (Γ a)]
    [∀ a, IsTopologicalGroup (Γ a)], (∀ a, HasCOBasis (Γ a)) →
    ∀ {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (∀ a, Γ a) V), IsAdmissible ρ →
    ρ.IsIrreducible → ∃ σ : ∀ a, IrrRep (Γ a), Nonempty ((piTensor fun a => (σ a).ρ).Equiv ρ) := by
  intro s
  induction s with
  | zero =>
    intro Γ _ _ _ _ V _ _ ρ _ hi
    refine ⟨fun a => a.elim0, ?_⟩
    haveI : Subsingleton (∀ a : Fin 0, Γ a) := inferInstance
    obtain ⟨f⟩ := exists_linearEquiv_of_subsingleton hi
    have h1 : ∀ (g : ∀ a : Fin 0, Γ a) (v : V), ρ g v = v := fun g v => by
      rw [Subsingleton.elim g 1, map_one]; rfl
    let L := (PiTensorProduct.isEmptyEquiv (R := ℂ) (Fin 0)
      (s := fun a : Fin 0 => ((a.elim0 : IrrRep (Γ a))).V)).trans f.symm
    refine ⟨.mk L fun g => LinearMap.ext fun x => ?_⟩
    have h2 : piTensor (fun a : Fin 0 => ((a.elim0 : IrrRep (Γ a))).ρ) g = 1 := by
      rw [Subsingleton.elim g 1, map_one]
    show L (piTensor _ g x) = ρ g (L x)
    rw [h2, h1]
    rfl
  | succ s ih =>
    intro Γ _ _ _ hB V _ _ ρ ha hi
    have hPi : HasCOBasis (∀ a : Fin s, Γ a.succ) := hasCOBasis_pi fun a => hB a.succ
    obtain ⟨σ₀, μ, hμ, ⟨E⟩⟩ := exists_extTensor_equiv (hB 0) hPi
      (ρ.comp (splitEquiv Γ).toMulEquiv.toMonoidHom)
      (GlobalTheory.CuspMult.isAdmissible_comp_equiv ρ _ ha)
      (GlobalTheory.CuspMult.isIrreducible_comp_mulEquiv ρ _ hi)
    obtain ⟨σs, ⟨E'⟩⟩ := ih (fun a => Γ a.succ) (fun a => hB a.succ) μ.ρ hμ μ.irr
    refine ⟨Fin.cons (α := fun a => IrrRep (Γ a)) σ₀ σs, ?_⟩
    exact piTensor_succ_equiv Γ (fun a => (Fin.cons (α := fun a => IrrRep (Γ a)) σ₀ σs a).V)
      (fun a => (Fin.cons (α := fun a => IrrRep (Γ a)) σ₀ σs a).ρ) ρ μ.ρ E E'
end GlobalTheory.CompanionTheory.LeviTensor
