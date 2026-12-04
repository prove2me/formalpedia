-- Prove2me | solution 1 for PositivityTheory.jumpWindows.CharacterNondegenerate.sInf_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T18:06:26.966195+00:00
-- url     : https://prove2.me/submissions/8293bdfb-a252-4c86-9936-43de70c653ec

import Definitions.hex_67.hex_f9.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_WhittakerVanishingImpliesZero
import Definitions.hex_59.hex_0d.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_CharacterNondegenerate
import Theorems.hex_5d.hex_7f.Thm_PositivityTheory_jumpWindows_CharacterNondegenerate_pInf_sInf
import Theorems.hex_6e.hex_88.Thm_PositivityTheory_jumpWindows_CharacterNondegenerate_pFin_sInf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter BoundedContinuousFunction
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.AutomorphicL2Unitary GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.LFun Formalism.UG Formalism.L2.Host
open PositivityTheory PositivityTheory.jumpWindows
open PositivityTheory.jumpWindows.CharacterNondegenerate
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace PositivityTheory.jumpWindows.CharacterNondegenerate
theorem _root_.solution (z : Cinf E) (x : Ad E) : sInf E z * x = sInf E (z * pInf E x) := by
  refine ad_ext ?_ ?_
  · rw [map_mul, pInf_sInf, pInf_sInf]
  · rw [map_mul, pFin_sInf, pFin_sInf, zero_mul]
end PositivityTheory.jumpWindows.CharacterNondegenerate
