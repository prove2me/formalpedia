-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Gen.W.exists_finset_of_cofinite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T16:26:44.462783+00:00
-- url     : https://prove2.me/submissions/02fa2fb6-4282-4593-8da4-26aa73c7dabf

import Definitions.hex_ff.hex_80.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerGlobalFactors_UnrPDifferentiable
import Definitions.hex_0f.hex_fe.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerGlobalFactors_ExistsFinsetOfCofinite

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Gen PositivityTheory.SiegelWeilFormula.Gen.W
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory GlobalTheory.Cont PositivityTheory.PfSWUS.Loc PositivityTheory.Rg.Sw Filter
open scoped TensorProduct Matrix
namespace PositivityTheory.SiegelWeilFormula.Gen.W
theorem _root_.solution {α : Type} {p : α → Prop} (h : ∀ᶠ v in Filter.cofinite, p v) :
    ∃ S : Finset α, ∀ v, v ∉ S → p v := by
  refine ⟨(Filter.eventually_cofinite.1 h).toFinset, fun v hv => ?_⟩
  by_contra h'
  exact hv ((Set.Finite.mem_toFinset _).2 h')
end PositivityTheory.SiegelWeilFormula.Gen.W
