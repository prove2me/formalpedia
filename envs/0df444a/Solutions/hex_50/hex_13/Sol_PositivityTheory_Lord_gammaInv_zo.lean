-- Prove2me | solution 1 for PositivityTheory.Lord.gammaInv_zo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:32:59.470864+00:00
-- url     : https://prove2.me/submissions/2b68ccac-0c6f-47e3-acd8-25b4bd9605c7

import Definitions.hex_ae.hex_67.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ZetaEulerProducts_InvGammaRZo
import Definitions.hex_31.hex_cd.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ZetaEulerProducts_SummablePrimesRpow
import Definitions.hex_9e.hex_0e.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ZetaEulerProducts_ZetaOrd
import Theorems.hex_cc.hex_b4.Thm_GlobalTheory_Mem_PosDirichlet_mul
import Theorems.hex_6a.hex_62.Thm_GlobalTheory_Mem_PosDirichlet_pow
import Theorems.hex_f9.hex_3d.Thm_PositivityTheory_Lord_PO_mul
import Theorems.hex_16.hex_39.Thm_PositivityTheory_Lord_ZO_mul
import Theorems.hex_10.hex_66.Thm_PositivityTheory_Lord_ZO_pow
import Theorems.hex_24.hex_ce.Thm_PositivityTheory_Lord_invGammaC_zo
import Theorems.hex_01.hex_61.Thm_PositivityTheory_Lord_invGammaR_zo


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Complex NumberField InfinitePlace
open scoped Real
open PositivityTheory PositivityTheory.Lord
open GroundTheory.Global
namespace PositivityTheory.Lord
theorem _root_.solution (K : Type) [Field K] [NumberField K] (j : ℤ) (hj : j ≤ 0) :
    ZO (fun s => (Gammaℝ s)⁻¹ ^ nrRealPlaces K * (Gammaℂ s)⁻¹ ^ nrComplexPlaces K) (j : ℂ)
      ((if Even j then 1 else 0) * nrRealPlaces K + 1 * nrComplexPlaces K) :=
  ((invGammaR_zo j hj).pow _).mul ((invGammaC_zo j hj).pow _)
end PositivityTheory.Lord
