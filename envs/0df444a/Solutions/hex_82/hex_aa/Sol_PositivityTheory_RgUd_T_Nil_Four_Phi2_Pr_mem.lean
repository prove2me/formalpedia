-- Prove2me | solution 1 for PositivityTheory.RgUd.T.Nil.Four.Phi2.Pr_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-10T08:22:27.23814+00:00
-- url     : https://prove2.me/submissions/a49cde15-137c-464a-a936-2923b35c81e9

import Definitions.hex_f4.hex_35.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_FourierTransforms_CharacteristicFunctionIntegralApply
import Definitions.hex_3a.hex_04.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_FourierTransforms_FourierTransformPreservesCompact
import Theorems.hex_84.hex_f4.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_HC_E_mem
import Theorems.hex_84.hex_90.Thm_PositivityTheory_RgUd_T_Nil_Four_Phi2_E_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory GroundTheory.Automorphic.Whittaker GlobalTheory.SplitWeil
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.T.Nil.Four PositivityTheory.RgUd.T.Nil.Four.Phi2
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
  {Z : Subalgebra k (Matrix (Fin n) (Fin n) k)}
omit [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.RgUd.T.Nil.Four.Phi2
theorem _root_.solution (x : Matrix (Fin n) (Fin n) k) : Pr Z x ∈ B0 Z := E_mem Z _
end PositivityTheory.RgUd.T.Nil.Four.Phi2
