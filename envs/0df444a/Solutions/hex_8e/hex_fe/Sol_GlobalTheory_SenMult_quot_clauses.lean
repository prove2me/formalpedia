-- Prove2me | solution 1 for GlobalTheory.SenMult.quot_clauses
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:53:07.276293+00:00
-- url     : https://prove2.me/submissions/53f640f8-0d73-48ac-bc57-2f99e76f01f8

import Mathlib
import Definitions.hex_14.hex_27.Def_Formalism_SharpRestriction_LevelLetterCocycles_InvariantsGenerators
import Definitions.hex_2c.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_JSmul
import Definitions.hex_f5.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharpolyOfDiagWith
import Definitions.hex_3e.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEqOfExhaustive
import Definitions.hex_0a.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EventuallyClosedOfDictClosed
import Definitions.hex_c7.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MapDcrisEqDdRCrystallineUnramified
import Definitions.hex_f0.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankSpanImageEqCard
import Definitions.hex_b4.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanIsLinesOfGraded
import Definitions.hex_3f.hex_23.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsPtPrimitiveRoot
import Definitions.hex_d3.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ISupIndepDdRE
import Definitions.hex_2f.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachExpansionLatticeGradedOfLevelLe
import Definitions.hex_f6.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AevalEqZeroOfDiag
import Theorems.hex_5c.hex_de.Thm_GlobalTheory_SenMult_aeval_comm
import Theorems.hex_9b.hex_a3.Thm_GlobalTheory_SenMult_aeval_eq_zero_of_diag
import Theorems.hex_c9.hex_18.Thm_GlobalTheory_SenMult_finrank_ker_of_diag

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SenMult
open PowerSeries Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.AdmLoc GlobalTheory.IndefiniteRowSideFullHecke.DiagonalQuotientEigen GlobalTheory.SenLines TensorProduct
open GlobalTheory.WachTie.MatF
variable {O F Q : Type} [CommRing O] [Field F] [Algebra O F] [AddCommGroup Q] [Module O Q]
open Classical
theorem solution [IsDomain O] [IsPrincipalIdealRing O] [IsFractionRing O F] (P P' : Submodule O Q)
    (γ : Q →ₗ[O] Q) (hP : ∀ x ∈ P, γ x ∈ P)
    (hs : P'.submoduleOf P ≤ (P'.submoduleOf P).comap (γ.restrict hP))
    [Module.Free O (P ⧸ P'.submoduleOf P)] [Module.Finite O (P ⧸ P'.submoduleOf P)] (S : Multiset F)
    (h : DiagWith ((Submodule.mapQ _ _ _ hs).baseChange F) S) :
    (∀ p : Polynomial O, (∀ s ∈ S, Polynomial.aeval s p = 0) → ∀ m ∈ P, Polynomial.aeval γ p m ∈ P') ∧
    ∀ c : O, Module.finrank O (↥(P ⊓ P'.comap (γ - c • LinearMap.id)) ⧸
      P'.comap (P ⊓ P'.comap (γ - c • LinearMap.id)).subtype) = S.count (algebraMap O F c) := by
  refine ⟨fun p hp m hm => ?_, fun c => ?_⟩
  · have h1 := aeval_comm P.subtype (γ.restrict hP) γ (fun _ => rfl) p ⟨m, hm⟩
    rw [Submodule.subtype_apply, Submodule.subtype_apply] at h1
    rw [← h1]
    refine (Submodule.Quotient.mk_eq_zero (P'.submoduleOf P)).1 ?_
    rw [← Submodule.mkQ_apply, aeval_comm (Submodule.mkQ _) _ (Submodule.mapQ _ _ _ hs) (fun _ => rfl),
      aeval_eq_zero_of_diag (IsFractionRing.injective O F) _ _ h p hp, LinearMap.zero_apply]
  · let φ : ↥(P ⊓ P'.comap (γ - c • LinearMap.id)) →ₗ[O] (P ⧸ P'.submoduleOf P) :=
      (Submodule.mkQ _).comp (Submodule.inclusion inf_le_left)
    have hk : P'.comap (P ⊓ P'.comap (γ - c • LinearMap.id)).subtype = LinearMap.ker φ := by
      ext x
      exact (Submodule.Quotient.mk_eq_zero (P'.submoduleOf P) (x := Submodule.inclusion inf_le_left x)).symm
    have key : ∀ x : P, Submodule.Quotient.mk x ∈ LinearMap.ker (Submodule.mapQ _ _ _ hs - c • LinearMap.id) ↔
        (x : Q) ∈ P'.comap (γ - c • LinearMap.id) := fun x =>
      Submodule.Quotient.mk_eq_zero (P'.submoduleOf P) (x := γ.restrict hP x - c • x)
    have hr : LinearMap.range φ = LinearMap.ker (Submodule.mapQ _ _ _ hs - c • LinearMap.id) := by
      apply le_antisymm
      · rintro _ ⟨x, rfl⟩
        exact (key _).2 x.2.2
      · intro y hy
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
        exact ⟨⟨x, x.2, (key x).1 hy⟩, rfl⟩
    rw [hk, φ.quotKerEquivRange.finrank_eq, hr, finrank_ker_of_diag _ S h]
