-- Prove2me | solution 1 for GlobalTheory.LatFacts.dual_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T02:51:10.464226+00:00
-- url     : https://prove2.me/submissions/8a8a5c81-831d-4d33-9526-3462949f53e1

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_84.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TranslatedLatticeAtInfinityFullCovolumeDual
import Theorems.hex_d6.hex_d6.Thm_GlobalTheory_LatFacts_form_symm
import Theorems.hex_f6.hex_5c.Thm_GlobalTheory_LatFacts_form_nondeg
import Theorems.hex_ab.hex_20.Thm_GlobalTheory_LatFacts_dualAt_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase Module
noncomputable section
open GlobalTheory GlobalTheory.LatFacts
variable (E : Type) [Field E] [NumberField E] (j : ℕ)
namespace GlobalTheory.LatFacts
theorem _root_.solution {ι : Type} [Fintype ι] (b : Basis ι ℝ (VecInf E j)) :
    dualAt E j (dualAt E j (Submodule.span ℤ (Set.range b))) = Submodule.span ℤ (Set.range b) := by
  rw [dualAt_eq, dualAt_eq]
  exact LinearMap.BilinForm.dualSubmodule_dualSubmodule_of_basis _ (form_nondeg E j) (form_symm E j) b
end GlobalTheory.LatFacts
