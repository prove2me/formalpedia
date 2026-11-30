-- Prove2me | solution 1 for PositivityTheory.Xgn.TestFactsBaseChange.bc_bc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:42:57.834303+00:00
-- url     : https://prove2.me/submissions/0c318684-3e1b-4f0d-9056-bf7a363bf269

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_8c.hex_97.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_TestFactsBaseChange
import Theorems.hex_23.hex_2e.Thm_PositivityTheory_Xgn_TestFactsBaseChange_span_one
import Theorems.hex_07.hex_06.Thm_PositivityTheory_Xgn_TestFactsBaseChange_span_two

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Num
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.TestFactsBaseChange
namespace PositivityTheory.Xgn.TestFactsBaseChange
theorem _root_.solution {o Ω C : Type} [CommRing o] [Field Ω] [Field C] [Algebra o Ω] [Algebra o C]
    [Algebra Ω C] {F : Type} {n : ℕ} {Sg : Type} {r s : Sg → ℕ} (D : LieLatticeData Ω F n Sg r s)
    (R₁ : Subalgebra o Ω) (RC : Subalgebra o C) (h : ∀ a ∈ R₁, algebraMap Ω C a ∈ RC) :
    (D.bc R₁).bc RC = D.bc RC := by
  simp only [LieLatticeData.bc, span_one R₁ RC h, span_two R₁ RC h]
end PositivityTheory.Xgn.TestFactsBaseChange
