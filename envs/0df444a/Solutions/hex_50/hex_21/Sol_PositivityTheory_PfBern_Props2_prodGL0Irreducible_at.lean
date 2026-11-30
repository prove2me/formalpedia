-- Prove2me | solution 1 for PositivityTheory.PfBern.Props2.prodGL0Irreducible_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:03:35.318134+00:00
-- url     : https://prove2.me/submissions/7014e95a-75d9-4d7a-b6bc-fe731aaa5a59

import Mathlib
import Definitions.hex_d7.hex_f5.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_IrreducibleAdmissibleReps_Assembly
import Definitions.hex_bc.hex_ca.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_IrreducibleAdmissibleReps_UnitaryAdmissibleComplements_IsIrreducibleIffFinrank
import Theorems.hex_90.hex_63.Thm_PositivityTheory_PfBern_Props2_isIrreducible_iff_finrank
import Theorems.hex_4f.hex_91.Thm_PositivityTheory_PfBern_Props2_finrank_smoothPart_ind

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir
open PositivityTheory PositivityTheory.PfBern PositivityTheory.PfBern.Props2
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.PfBern.Props2
theorem _root_.solution (V W : Type) [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (π₁ : Representation ℂ (GL (Fin 0) k) V) (π₂ : Representation ℂ (GL (Fin 0) k) W) :
    π₁.IsIrreducible → π₂.IsIrreducible → (prod₂ π₁ π₂).IsIrreducible := by
  intro h₁ h₂
  haveI : Subsingleton (GL (Fin (0 + 0)) k) := PositivityTheory.PfBern.Props2.subsingleton_GL0
  rw [PositivityTheory.PfBern.Props2.isIrreducible_iff_finrank] at h₁ h₂ ⊢
  erw [PositivityTheory.PfBern.Props2.finrank_smoothPart_ind]
  rw [Module.finrank_tensorProduct (R := ℂ) (S := ℂ), h₁, h₂]
end PositivityTheory.PfBern.Props2
