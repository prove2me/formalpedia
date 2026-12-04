-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LieCurve.exists_curve
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T18:40:41.243821+00:00
-- url     : https://prove2.me/submissions/7b1efd04-40bd-4ece-8fde-f6d6f48cd260

import Mathlib
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_cd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__NotIsFinitePartOfBot_411f8648bdf7f9f3
import Definitions.hex_be.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OneParameterSubgroupExists
import Theorems.hex_05.hex_ff.Thm_GlobalTheory_CompanionTheory_LieCurve_continuous_expUnit
import Theorems.hex_2e.hex_ef.Thm_GlobalTheory_CompanionTheory_LieCurve_expUnit_zero
import Theorems.hex_42.hex_72.Thm_GlobalTheory_CompanionTheory_LieCurve_expUnit_add
import Theorems.hex_98.hex_8a.Thm_GlobalTheory_CompanionTheory_LieCurve_expUnit_mem_unitary
import Theorems.hex_c6.hex_30.Thm_GlobalTheory_CompanionTheory_LieCurve_hasDerivAt_toL

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Topology Matrix GlobalTheory.AutomorphicL2Unitary GlobalTheory.DiscreteSum GlobalTheory.OpTrace GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LieCurve
namespace GlobalTheory.CompanionTheory.LieCurve
theorem _root_.solution (E : Type) [Field E] [NumberField E] (a : ℕ) (X : GlobalTheory.CuspRep.Lie E a) :
    ∃ c : ℝ → GL (Fin a) (Cinf E), Continuous c ∧ c 0 = 1 ∧ (∀ s t, c (s + t) = c s * c t) ∧
      HasDerivAt (fun t => toL (c t).val) X 0 ∧
      ((Matrix.of X)ᴴ = -(Matrix.of X) → ∀ t, (c t).val ∈ Matrix.unitaryGroup (Fin a) (Cinf E)) :=
  ⟨expUnit E a (Matrix.of X), continuous_expUnit E a _, expUnit_zero E a _, expUnit_add E a _,
    hasDerivAt_toL E a _, fun h t => expUnit_mem_unitary E a _ h t⟩
end GlobalTheory.CompanionTheory.LieCurve
