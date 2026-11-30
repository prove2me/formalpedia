-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.StandardMonomialSpace.valuation_transport_of_lemma
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T22:31:23.458083+00:00
-- url     : https://prove2.me/submissions/03e65e9b-302d-4d32-9877-c0d50c80ef2f

import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
import Theorems.hex_88.hex_84.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_coord_clauses
import Theorems.hex_86.hex_d0.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_sDegs_det
import Theorems.hex_fa.hex_63.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_valuation_lowest_degree_map_fraction_field
import Theorems.hex_2a.hex_85.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_exists_finset_letters
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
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
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints Formalism.MainNotions.G.Joints.StandardMonomialSpace
open Formalism.MainNotions.G
namespace Formalism.MainNotions.G.Joints.StandardMonomialSpace
theorem _root_.solution (D : Formalism.BasicNotions.D7) (h : Formalism.MainNotions.CovariantDegrees.ValuationsAdditive D) : Formalism.MainNotions.SelectionLemmas.admB2 D := by
  intro O _ _ _ ι n _ LL S
  refine ⟨fun F G => ?_, fun l hl c => coord_clauses LL S l hl c, fun y hinj hy => ?_⟩
  · obtain ⟨t, F', G', rfl, rfl⟩ := exists_finset_letters F G
    have hf : Function.Injective (fun i : {x // x ∈ t} => (i : ι)) := Subtype.val_injective
    have T : ∀ A : MvPolynomial ({x // x ∈ t} × Fin n) O,
        valS LL S (rename (fun v : {x // x ∈ t} × Fin n => ((v.1 : ι), v.2)) A) =
          valS (⟨fun i : {x // x ∈ t} => LL.vec i⟩ : Letters {x // x ∈ t}) ((fun i : {x // x ∈ t} => (i : ι)) ⁻¹' S)
            (MvPolynomial.map (algebraMap O (KK O)) A) ∧
        lam1S LL S (rename (fun v : {x // x ∈ t} × Fin n => ((v.1 : ι), v.2)) A) =
          lam1S (⟨fun i : {x // x ∈ t} => LL.vec i⟩ : Letters {x // x ∈ t}) ((fun i : {x // x ∈ t} => (i : ι)) ⁻¹' S)
            (MvPolynomial.map (algebraMap O (KK O)) A) := by
      intro A
      have h1 := Formalism.MainNotions.SelectionLemmas.valuation_lowest_degree_rename O {x // x ∈ t} ι (fun i : {x // x ∈ t} => (i : ι)) n LL S A hf
      have h2 := valuation_lowest_degree_map_fraction_field O {x // x ∈ t} n (⟨fun i : {x // x ∈ t} => LL.vec i⟩ : Letters {x // x ∈ t})
        ((fun i : {x // x ∈ t} => (i : ι)) ⁻¹' S) A
      exact ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm⟩
    obtain ⟨v1, v2, v3, v4, -, -⟩ := h (KK O) {x // x ∈ t} (⟨fun i : {x // x ∈ t} => LL.vec i⟩ : Letters {x // x ∈ t}) n
      ((fun i : {x // x ∈ t} => (i : ι)) ⁻¹' S)
    rw [← map_mul, ← map_add, (T _).1, (T _).1, (T _).1, (T _).1, (T _).2, (T _).2, (T _).2, (T _).2, map_mul, map_add]
    exact ⟨v1 _ _, v2 _ _, v3 _ _, v4 _ _⟩
  · unfold valS
    rw [sDegs_det LL S _ y hinj hy]
    rfl
end Formalism.MainNotions.G.Joints.StandardMonomialSpace
