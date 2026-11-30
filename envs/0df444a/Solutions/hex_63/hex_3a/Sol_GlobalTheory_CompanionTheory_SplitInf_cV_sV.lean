-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SplitInf.cV_sV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T00:03:18.983101+00:00
-- url     : https://prove2.me/submissions/90736eda-ba2d-41c8-99ac-3aefc5873c57

import Mathlib
import Definitions.hex_0a.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_NonEllFlag
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_d3.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousCornerGL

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
open PositivityTheory.Rg.BcB PositivityTheory.Rg.Tf.Loc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SplitInf
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
open Classical
namespace GlobalTheory.CompanionTheory.SplitInf
theorem _root_.solution (v w : InfinitePlace E) (x : ℂ) : cV w (sV v x) = (Pi.single v x : InfinitePlace E → ℂ) w :=
  congrFun ((infEq E).symm_apply_apply _) w
end GlobalTheory.CompanionTheory.SplitInf
