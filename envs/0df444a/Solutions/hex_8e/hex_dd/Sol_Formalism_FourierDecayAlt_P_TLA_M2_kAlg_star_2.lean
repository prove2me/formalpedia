-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.TLA.M2.kAlg_star
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T10:15:34.590228+00:00
-- url     : https://prove2.me/submissions/9f8aee34-26b1-4f24-8a7f-0c8d08a27a3f

import Definitions.hex_44.hex_bc.Def_Formalism_HermitianCurvature_StatementTL
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_4a.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StarStartConjugationIdentity
import Theorems.hex_8e.hex_3d.Thm_Formalism_FourierDecayAlt_P_TLA_M2_star_xi
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.TLA Formalism.FourierDecayAlt.P.TLA.M2
open Matrix Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.TL Formalism.FourierDecayAlt.P.RuleGD
noncomputable section
variable {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] {r : ℕ}
namespace Formalism.FourierDecayAlt.P.TLA.M2
theorem _root_.solution {L : LevelData A r} {st : Start A} (h : IsLevelStart L st) {a : A} (ha : a ∈ kAlg st) :
    star a ∈ kAlg st := by
  unfold kAlg at *
  let T : Subalgebra ℂ A :=
    { carrier := {b | star b ∈ Algebra.adjoin ℂ ({a | ∃ Y, star Y = Y ∧ a = st.x Y} ∪ {a | ∃ Y ∈ st.inv, star Y = Y ∧ a = st.xi Y})}
      mul_mem' := fun {x y} hx hy => by
        simp only [Set.mem_setOf_eq, star_mul] at hx hy ⊢
        exact Subalgebra.mul_mem _ hy hx
      one_mem' := by
        simp only [Set.mem_setOf_eq, star_one]
        exact Subalgebra.one_mem _
      add_mem' := fun {x y} hx hy => by
        simp only [Set.mem_setOf_eq, star_add] at hx hy ⊢
        exact Subalgebra.add_mem _ hx hy
      zero_mem' := by
        simp only [Set.mem_setOf_eq, star_zero]
        exact Subalgebra.zero_mem _
      algebraMap_mem' := fun z => by
        simp only [Set.mem_setOf_eq, ← algebraMap_star_comm]
        exact Subalgebra.algebraMap_mem _ _ }
  have hle : Algebra.adjoin ℂ ({a | ∃ Y, star Y = Y ∧ a = st.x Y} ∪ {a | ∃ Y ∈ st.inv, star Y = Y ∧ a = st.xi Y}) ≤ T := by
    rw [Algebra.adjoin_le_iff]
    rintro b (⟨Y, hY, rfl⟩ | ⟨Y, hYi, hY, rfl⟩)
    · change star (st.x Y) ∈ Algebra.adjoin ℂ ({a | ∃ Y, star Y = Y ∧ a = st.x Y} ∪ {a | ∃ Y ∈ st.inv, star Y = Y ∧ a = st.xi Y})
      rw [h.x_star Y hY]
      exact Algebra.subset_adjoin (Set.mem_union_left _ (show st.x Y ∈ {a | ∃ Y, star Y = Y ∧ a = st.x Y} from ⟨Y, hY, rfl⟩))
    · change star (st.xi Y) ∈ Algebra.adjoin ℂ ({a | ∃ Y, star Y = Y ∧ a = st.x Y} ∪ {a | ∃ Y ∈ st.inv, star Y = Y ∧ a = st.xi Y})
      rw [star_xi h hY hYi]
      exact Algebra.subset_adjoin (Set.mem_union_right _ (show st.xi Y ∈ {a | ∃ Y ∈ st.inv, star Y = Y ∧ a = st.xi Y} from ⟨Y, hYi, hY, rfl⟩))
  exact hle ha
end Formalism.FourierDecayAlt.P.TLA.M2
