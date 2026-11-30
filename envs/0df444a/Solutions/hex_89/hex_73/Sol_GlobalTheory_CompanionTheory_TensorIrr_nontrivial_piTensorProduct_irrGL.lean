-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TensorIrr.nontrivial_piTensorProduct_irrGL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T05:46:15.370558+00:00
-- url     : https://prove2.me/submissions/8392439b-43c5-406d-b9d4-5dec4ffda61e

import Mathlib
import Definitions.hex_62.hex_8c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_SquareIntegrableTempered_CasselmanCriterion_Zj
import Definitions.hex_9f.hex_41.Def_GroundTheory_AutomorphicForms_SupercuspidalCoefficients
import Definitions.hex_95.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PiTensorIrreducibleNontrivial
import Theorems.hex_41.hex_7e.Thm_GlobalTheory_CompanionTheory_TensorIrr_nontrivial_space_of_isIrreducible
import Theorems.hex_02.hex_8a.Thm_GlobalTheory_CompanionTheory_TensorIrr_nontrivial_piTensorProduct_of_nontrivial

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TensorIrr
namespace GlobalTheory.CompanionTheory.TensorIrr
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k], ∀ {h : ℕ} (x : Fin h → IrrGL k), Nontrivial (PiTensorProduct ℂ (fun a => (x a).2.rep.V)) := by
  intro k _ _ _ _ h x
  have : ∀ a, Nontrivial (x a).2.rep.V := fun a =>
    nontrivial_space_of_isIrreducible _ (x a).2.rep.irr
  exact nontrivial_piTensorProduct_of_nontrivial
end GlobalTheory.CompanionTheory.TensorIrr
