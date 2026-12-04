-- Prove2me | solution 1 for GlobalTheory.CuspRep.CuspidalL2GL.SpecModel.clauses_of_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T17:27:54.978539+00:00
-- url     : https://prove2.me/submissions/a97ae9a0-dabd-49c2-8a89-7733da512161

import Mathlib
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_65.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemL2AutomorphicCharacter
import Definitions.hex_cd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__NotIsFinitePartOfBot_411f8648bdf7f9f3
import Theorems.hex_e6.hex_39.Thm_GlobalTheory_CuspRep_CuspidalL2GL_SpecModel_finiteVectors_one
import Theorems.hex_26.hex_a1.Thm_GlobalTheory_CuspRep_CuspidalL2GL_SpecModel_finiteVectors_zero
import Theorems.hex_df.hex_9e.Thm_GlobalTheory_CuspRep_CuspidalL2GL_SpecModel_bounded_zero
import Theorems.hex_f5.hex_44.Thm_GlobalTheory_CuspRep_CuspidalL2GL_bounded_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix Formalism.L2.Host
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AutMult GlobalTheory.DiscreteSum GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.IdeleCovolume
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.CuspRep.CuspidalL2GL.SpecModel
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
namespace GlobalTheory.CuspRep.CuspidalL2GL.SpecModel
theorem _root_.solution {a : ℕ} (ha : a ≤ 1) :
    (∀ (μ : Measure (GA E a)) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] (H : Submodule ℂ (L2 (latticeGL E a) μ)),
      H ≤ L2cusp μ → IsIrredSubrep (R (latticeGL E a) μ) H → ∃ π : CuspSub E a, IsFinitePartOf μ π H) ∧
    ∀ φ : Sm E a, IsCuspForm φ → (∀ t g, ‖φ.1 (splitCentre E a t * g)‖ = ‖φ.1 g‖) → ∃ C : ℝ, ∀ g, ‖φ.1 g‖ ≤ C := by
  obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
  · exact ⟨fun μ _ _ H _ hi => ⟨_, finiteVectors_zero μ H hi⟩, fun φ _ _ => bounded_zero φ⟩
  · exact ⟨fun μ _ _ H hH hi => (finiteVectors_one μ H hH hi).elim fun _ h => ⟨_, h⟩, fun _ => bounded_one⟩
end GlobalTheory.CuspRep.CuspidalL2GL.SpecModel
