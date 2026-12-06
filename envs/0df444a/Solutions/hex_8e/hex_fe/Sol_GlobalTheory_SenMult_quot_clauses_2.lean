-- Prove2me | solution 2 for GlobalTheory.SenMult.quot_clauses
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T22:22:21.625935+00:00
-- url     : https://prove2.me/submissions/bfa27456-146a-4bbc-b3eb-569c0371d629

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
import Theorems.hex_9b.hex_a3.Thm_GlobalTheory_SenMult_aeval_eq_zero_of_diag
import Theorems.hex_5c.hex_de.Thm_GlobalTheory_SenMult_aeval_comm
import Theorems.hex_c9.hex_18.Thm_GlobalTheory_SenMult_finrank_ker_of_diag
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_81.hex_48.Thm_GlobalTheory_CoeffBC_IsCoord_finrank_eq
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict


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
namespace GlobalTheory.SenMult
theorem _root_.solution [IsDomain O] [IsPrincipalIdealRing O] [IsFractionRing O F] (P P' : Submodule O Q)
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
end GlobalTheory.SenMult
