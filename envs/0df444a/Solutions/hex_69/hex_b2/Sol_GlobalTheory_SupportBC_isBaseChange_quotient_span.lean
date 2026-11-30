-- Prove2me | solution 1 for GlobalTheory.SupportBC.isBaseChange_quotient_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T01:22:16.055817+00:00
-- url     : https://prove2.me/submissions/6fddf9c0-b407-4f9e-82f7-452bc7a94797

import Mathlib
import Definitions.hex_77.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSupportQuotientIff
import Definitions.hex_7f.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSupportQuotientSpanIffOfIsPushout

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits TensorProduct
open GlobalTheory GlobalTheory.SupportBC
namespace GlobalTheory.SupportBC
theorem _root_.solution {R S R' S' : Type*} [CommRing R] [CommRing S] [CommRing R']
    [CommRing S'] [Algebra R S] [Algebra R R'] [Algebra S S'] [Algebra R' S'] [Algebra R S']
    [IsScalarTower R R' S'] [IsScalarTower R S S'] [Algebra.IsPushout R R' S S']
    {ι : Type*} (s : ι → S) :
    ∃ l : (S ⧸ Submodule.span R (Set.range s)) →ₗ[R]
        (S' ⧸ Submodule.span R' (Set.range fun i => algebraMap S S' (s i))), IsBaseChange R' l := by
  classical
  set P := Submodule.span R (Set.range s)
  set P' := Submodule.span R' (Set.range fun i => algebraMap S S' (s i))
  let h₂ : S →ₗ[R] S' := (IsScalarTower.toAlgHom R S S').toLinearMap
  have isb₂ : IsBaseChange R' h₂ := Algebra.IsPushout.out
  let h₁ : (ι →₀ R) →ₗ[R] (ι →₀ R') := Finsupp.mapRange.linearMap (Algebra.linearMap R R')
  have isb₁ : IsBaseChange R' h₁ := IsBaseChange.finsuppPow ι (IsBaseChange.linearMap R R')
  have hle : P ≤ LinearMap.ker ((P'.mkQ.restrictScalars R).comp h₂) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply,
      LinearMap.restrictScalars_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Submodule.subset_span ⟨i, rfl⟩
  let h₃ := P.liftQ ((P'.mkQ.restrictScalars R).comp h₂) hle
  refine ⟨h₃, IsBaseChange.of_right_exact R' h₁ h₂ h₃
    (f := Finsupp.linearCombination R s) (g := P.mkQ)
    (f' := Finsupp.linearCombination R' fun i => algebraMap S S' (s i)) (g' := P'.mkQ)
    ?_ ?_ isb₁ isb₂ ?_ (Submodule.mkQ_surjective P) ?_ (Submodule.mkQ_surjective P')⟩
  · refine Finsupp.lhom_ext fun i r => ?_
    simp only [h₁, h₂, LinearMap.comp_apply, Finsupp.mapRange.linearMap_apply,
      Finsupp.mapRange_single, Finsupp.linearCombination_single, LinearMap.restrictScalars_apply,
      AlgHom.toLinearMap_apply, IsScalarTower.coe_toAlgHom', Algebra.linearMap_apply,
      Algebra.smul_def, map_mul]
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  · exact P.liftQ_mkQ _ hle
  · rw [LinearMap.exact_iff, Submodule.ker_mkQ, Finsupp.range_linearCombination]
  · rw [LinearMap.exact_iff, Submodule.ker_mkQ, Finsupp.range_linearCombination]
end GlobalTheory.SupportBC
