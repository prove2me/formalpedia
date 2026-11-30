-- Prove2me | solution 1 for GlobalTheory.FockDegree.Om_Kset_homog
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T01:48:43.141539+00:00
-- url     : https://prove2.me/submissions/ebb574a2-b368-462b-ab8d-b14485d52fef

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_fc.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockKsetPreservesHomogeneousDegree
import Theorems.hex_c2.hex_f9.Thm_GlobalTheory_FockDegree_inner_Om_eq_zero
import Theorems.hex_e1.hex_0b.Thm_GlobalTheory_FockDegree_one_mem_Kset

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FockDegree
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg
namespace GlobalTheory.FockDegree
theorem _root_.solution : ∀ (p q r s : ℕ) (T0 : GrpData (p * r + q * s) (p * s + q * r)) (T1 : GrpData p q) (T2 : GrpData r s) (F : FockData T0 T1 T2), ∀ k ∈ T0.Kset, ∀ (d : ℕ), ∀ P ∈ homog (Ix p q × Ix r s) d, ∃ Q ∈ homog (Ix p q × Ix r s) d, F.Om k (F.ι P) = F.ι Q := by
  intro p q r s T0 T1 T2 F k hk d P hP
  let E : Submodule ℂ F.H := (homog (Ix p q × Ix r s) d).map F.ι
  haveI : FiniteDimensional ℂ E := inferInstance
  obtain ⟨e, he, w', hw', hw⟩ := E.exists_add_mem_mem_orthogonal (F.Om k (F.ι P))
  obtain ⟨Q, hQ, rfl⟩ := he
  refine ⟨Q, hQ, ?_⟩
  have h0 : ∀ R, inner ℂ (F.ι R) w' = 0 := by
    intro R
    induction R using MvPolynomial.induction_on' with
    | add R S hR hS => rw [map_add, inner_add_left, hR, hS, add_zero]
    | monomial α c =>
      have hm : MvPolynomial.monomial α c ∈ homog (Ix p q × Ix r s) α.degree :=
        MvPolynomial.isHomogeneous_monomial c rfl
      by_cases h : α.degree = d
      · exact hw' _ ⟨_, h ▸ hm, rfl⟩
      · have h1 := inner_Om_eq_zero F k hk h _ hm P hP
        have h2 := inner_Om_eq_zero F 1 (one_mem_Kset T0) h _ hm Q hQ
        rw [map_one, ContinuousLinearMap.one_apply] at h2
        rwa [hw, inner_add_right, h2, zero_add] at h1
  have : w' = 0 := by
    have hc : IsClosed {x : F.H | inner ℂ x w' = 0} :=
      isClosed_eq (by fun_prop) continuous_const
    have hsub : Set.range F.ι ⊆ {x : F.H | inner ℂ x w' = 0} := by
      rintro _ ⟨R, rfl⟩; exact h0 R
    have := hc.closure_subset_iff.2 hsub (F.dense w')
    exact inner_self_eq_zero.1 this
  rw [hw, this, add_zero]
end GlobalTheory.FockDegree
