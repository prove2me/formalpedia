-- Prove2me | solution 1 for Formalism.MainNotions.SelectionLemmas.Pf.valuation_lambda_field_properties
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:08:17.125815+00:00
-- url     : https://prove2.me/submissions/a866634e-8a89-4eb0-ada2-1bb49c23e9b9

import Definitions.hex_c5.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_ColumnWordReductionOfFour
import Definitions.hex_9e.hex_0e.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_ValuationLambdaFieldProperties
import Theorems.hex_2a.hex_85.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_exists_finset_letters
import Theorems.hex_64.hex_09.Thm_Formalism_MainNotions_SelectionLemmas_valuation_lowest_degree_rename
import Theorems.hex_fe.hex_c7.Thm_Formalism_TwoAdicCyclotomicDecomposition_v4


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace
namespace Formalism.MainNotions.SelectionLemmas.Pf
theorem _root_.solution (D : Formalism.BasicNotions.D7) (h : Formalism.MainNotions.CovariantDegrees.ValuationsAdditive D) (R : Type) [Field R] (ι : Type) (n : ℕ) [NeZero n]
    (LL : Letters ι) (S : Set ι) (F G : MvPolynomial (ι × Fin n) R) :
    valS LL S (F * G) = valS LL S F + valS LL S G ∧ min (valS LL S F) (valS LL S G) ≤ valS LL S (F + G) ∧
      lam1S LL S (F * G) = lam1S LL S F + lam1S LL S G ∧
      lam1S LL S (F + G) ≤ max (lam1S LL S F) (lam1S LL S G) := by
  obtain ⟨t, F', G', rfl, rfl⟩ := exists_finset_letters F G
  have hf : Function.Injective (fun i : {x // x ∈ t} => (i : ι)) := Subtype.val_injective
  have T := fun A => Formalism.MainNotions.SelectionLemmas.valuation_lowest_degree_rename R {x // x ∈ t} ι (fun i : {x // x ∈ t} => (i : ι)) n LL S A hf
  obtain ⟨v1, v2, v3, v4, -, -⟩ := h R {x // x ∈ t} (⟨fun i : {x // x ∈ t} => LL.vec i⟩ : Letters {x // x ∈ t}) n
    ((fun i : {x // x ∈ t} => (i : ι)) ⁻¹' S)
  rw [← map_mul, ← map_add, (T _).1, (T _).1, (T _).1, (T _).1, (T _).2, (T _).2, (T _).2, (T _).2]
  exact ⟨v1 _ _, v2 _ _, v3 _ _, v4 _ _⟩
end Formalism.MainNotions.SelectionLemmas.Pf
