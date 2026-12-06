-- Prove2me | solution 1 for GlobalTheory.SplitDelta.exists_iterate_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T06:38:34.03436+00:00
-- url     : https://prove2.me/submissions/8c928866-76d9-418d-be37-fc4c1882e37c

import Mathlib
import Definitions.hex_e7.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsIsScalar
import Definitions.hex_f7.hex_6c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsIsClassSystem
import Definitions.hex_ba.hex_31.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChangeOfSplittingPair
import Definitions.hex_bb.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__WeilRepresentationUnitaryPair_ea616377c41c0a47
import Definitions.hex_a4.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UniversalAnticyclotomicCharacterLaws
import Definitions.hex_41.hex_8f.Def_Formalism_LocalToGlobal_IndefiniteReal_ZeroPartEigenvalueConvention
import Definitions.hex_36.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjPlNeOfSplit
import Definitions.hex_48.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPlaceOverMoveValCc
import Definitions.hex_aa.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AnticyclotomicTwistRamifiedPlacesSplit
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_32.hex_b3.Thm_GlobalTheory_FinWeil_IsHeis_ne_zero
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_1f.hex_71.Thm_GlobalTheory_SeriesTie_Faithful_injective
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum IsDedekindDomain NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.ExportSeries GlobalTheory.SeriesTie
open Formalism.IndefR.Links
open Neutral.B1 (Ideles)
open GlobalTheory.HeckeGal (Gab toAb IsGlobalArtin)
open Formalism.L2.Host (embLL0)
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SplitDelta
namespace GlobalTheory.SplitDelta
theorem _root_.solution {Ω : Type} [Field Ω] [Algebra ℚ Ω] (τ : Ω ≃+* Ω) {y : Ω} (hy : IsIntegral ℚ y) :
    ∃ n, 0 < n ∧ τ^[n] y = y := by
  set f := minpoly ℚ y
  have hf : f ≠ 0 := minpoly.ne_zero hy
  have hroot : ∀ k, τ^[k] y ∈ f.rootSet Ω := by
    intro k
    induction k with
    | zero => exact (Polynomial.mem_rootSet.2 ⟨hf, minpoly.aeval ℚ y⟩)
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      rw [Polynomial.mem_rootSet] at ih ⊢
      refine ⟨hf, ?_⟩
      have := Polynomial.aeval_algHom_apply (τ : Ω →+* Ω).toRatAlgHom (τ^[k] y) f
      rw [ih.2, map_zero] at this
      exact this
  haveI := (Polynomial.rootSet_finite f Ω).to_subtype
  obtain ⟨i, j, hij, he⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun k : ℕ => (⟨τ^[k] y, hroot k⟩ : f.rootSet Ω))
  have he' : τ^[i] y = τ^[j] y := congrArg Subtype.val he
  rcases lt_or_gt_of_ne hij with h | h
  · refine ⟨j - i, by omega, τ.injective.iterate i ?_⟩
    rw [← Function.iterate_add_apply, show i + (j - i) = j by omega, he']
  · refine ⟨i - j, by omega, τ.injective.iterate j ?_⟩
    rw [← Function.iterate_add_apply, show j + (i - j) = i by omega, he']
end GlobalTheory.SplitDelta
