-- Prove2me | solution 1 for Formalism.MainNotions.Lnk.gcode_gOfM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T07:54:48.940039+00:00
-- url     : https://prove2.me/submissions/14d2b758-b809-4468-952f-2e50c90e0193

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_48.hex_95.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_GaloisMapComplexConjugation
import Definitions.hex_7d.hex_4e.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_JointDModelAppliesUnitLattice
import Definitions.hex_e4.hex_41.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_SubThreeMulLogTwoLe
import Definitions.hex_1f.hex_c1.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SumLogPrimeFactorsLe
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Theorems.hex_a2.hex_49.Thm_Formalism_MainNotions_Lnk_sgnZ_ite

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Lnk
open Formalism.BasicNotions Formalism.D5 Formalism.FrobeniusOrbits Formalism.LFunctionChainParameters.LHost Formalism.RankGapBounds.WeightedMeanData
namespace Formalism.MainNotions.Lnk
theorem _root_.solution (e : Formalism.HC.Frame) (ρ : E0 × e.A) (h : InPhi ρ) : gcode e (gOfM e ρ) = mcode e ρ := by
  unfold gcode mcode gOfM hval
  have h1 : ρ.1.1 = 0 := h
  refine Prod.ext (Prod.ext ?_ ?_) rfl
  · show sgnZ 1 = ρ.1.1
    rw [h1]; rfl
  · show sgnZ (if ρ.1.2 = 0 then 1 else -1) = ρ.1.2
    exact sgnZ_ite _
end Formalism.MainNotions.Lnk
