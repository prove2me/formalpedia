-- Prove2me | solution 1 for GlobalTheory.CuspRep.CuspidalL2GL.SpecModel.not_isFinitePartOf_bot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T16:20:11.190188+00:00
-- url     : https://prove2.me/submissions/858fd1f4-7705-4fa9-97a1-789ec0d07c4e

import Mathlib
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_65.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemL2AutomorphicCharacter
import Definitions.hex_cd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__NotIsFinitePartOfBot_411f8648bdf7f9f3
import Theorems.hex_e4.hex_51.Thm_GlobalTheory_CuspRep_ContAut_continuous_of_isOpen_stab
import Theorems.hex_5a.hex_92.Thm_GlobalTheory_CuspRep_CuspidalL2GL_IsFinitePartOf_classes_le
import Theorems.hex_81.hex_9d.Thm_GlobalTheory_CuspRep_CuspidalL2GL_toL2_mem_classes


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
theorem _root_.solution {a : ℕ} (μ : Measure (GA E a)) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    (π : CuspSub E a) : ¬ IsFinitePartOf μ π ⊥ := fun h => by
  obtain ⟨φ, hφ, h0⟩ := (Submodule.ne_bot_iff _).1 π.ne_bot
  exact toL2_ne_zero (h.finitePartMemL2 φ hφ) (ContAut.continuous_of_isOpen_stab E a φ (π.cusp φ hφ).1.level)
    (fun e => h0 (Subtype.ext e)) (h.classes_le (toL2_mem_classes hφ (h.finitePartMemL2 φ hφ)))
end GlobalTheory.CuspRep.CuspidalL2GL.SpecModel
