-- Prove2me | solution 1 for Formalism.L2.Th1.G.jetsIn_linForm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T04:11:49.022934+00:00
-- url     : https://prove2.me/submissions/23037cd9-a032-4711-bacc-45407b1b8067

import Definitions.hex_8a.hex_42.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_StatementS
import Definitions.hex_a0.hex_21.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_PairedSquareJets_Hurwitz
import Definitions.hex_f9.hex_23.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_PairedSquareJets_HurwitzB
import Definitions.hex_8c.hex_94.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_FirstLevelFromUniversalLaw
import Definitions.hex_c5.hex_31.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_PairedSquareJets_Several
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_fe.hex_f9.Thm_Formalism_L2_Th1_G_jetsIn_C
import Theorems.hex_2c.hex_0f.Thm_Formalism_L2_Th1_G_jetsIn_X
import Theorems.hex_56.hex_d0.Thm_Formalism_L2_Th1_G_jetsIn_mul
import Theorems.hex_1e.hex_42.Thm_Formalism_L2_Th1_G_jetsIn_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Finset
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.G
open Formalism.L2.Th1.C
open Formalism.G (unitBall)
open Formalism.DworkPowerSeriesWeights (JetsIntegral)
namespace Formalism.L2.Th1.G
theorem _root_.solution {K : Type} [Field K] {R : Subring K} {m : Type} [Fintype m] {v : m → K}
    (hv : ∀ x, v x ∈ R) :
    JetsIn R (∑ x, MvPowerSeries.C (v x) * MvPowerSeries.X x : MvPowerSeries m K) :=
  jetsIn_sum _ _ fun x _ => jetsIn_mul (jetsIn_C (hv x)) (jetsIn_X x)
end Formalism.L2.Th1.G
