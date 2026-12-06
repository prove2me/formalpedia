-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.CG.HeightGrowth.adicAbv_eq_zpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T02:52:19.782012+00:00
-- url     : https://prove2.me/submissions/6369319c-ef6a-4037-a379-4e213076da58

import Definitions.hex_9f.hex_e3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_CompatFub
import Definitions.hex_6f.hex_a2.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_OnlyIsotropic
import Definitions.hex_79.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_EigenvalueSeparation_LeftInv
import Definitions.hex_bb.hex_94.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_Counting
import Definitions.hex_dd.hex_b7.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PGrowth

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CG PositivityTheory.Rg.BcB.CG.HeightGrowth
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace PositivityTheory.Rg.BcB.CG.HeightGrowth
theorem _root_.solution (w : HeightOneSpectrum (𝓞 E)) {α : E} (hα : α ≠ 0) :
    ∃ z : ℤ, NumberField.HeightOneSpectrum.adicAbv E w α = ((Ideal.absNorm w.asIdeal : ℕ) : ℝ) ^ z := by
  have h0 : HeightOneSpectrum.valuation E w α ≠ 0 := (Valuation.ne_zero_iff _).2 hα
  refine ⟨(WithZero.unzero h0).toAdd, ?_⟩
  rw [HeightOneSpectrum.adicAbv_def, WithZeroMulInt.toNNReal_neg_apply _ h0]
  push_cast
  rfl
end PositivityTheory.Rg.BcB.CG.HeightGrowth
