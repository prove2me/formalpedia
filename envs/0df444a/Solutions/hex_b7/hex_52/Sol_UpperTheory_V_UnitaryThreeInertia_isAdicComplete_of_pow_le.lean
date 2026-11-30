-- Prove2me | solution 1 for UpperTheory.V.UnitaryThreeInertia.isAdicComplete_of_pow_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:42:42.912953+00:00
-- url     : https://prove2.me/submissions/55add409-e34d-4cfa-9686-9eb11519dda3

import Definitions.hex_37.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ResMapBijective
import Definitions.hex_25.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_MvPowerSeriesEvalOfPowMem
import Definitions.hex_d8.hex_16.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_WPresGen
import Theorems.hex_76.hex_7f.Thm_GlobalTheory_NilpotentEval_isHausdorff_of_pow_le
import Theorems.hex_f0.hex_57.Thm_GlobalTheory_NilpotentEval_isPrecomplete_of_pow_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsLocalRing MvPowerSeries UpperTheory.V.Alg
open UpperTheory UpperTheory.V UpperTheory.V.UnitaryThreeInertia
namespace UpperTheory.V.UnitaryThreeInertia
theorem _root_.solution {A : Type} [CommRing A] {K J : Ideal A} {N : ℕ} (h : J ^ N ≤ K) (hKJ : K ≤ J)
    [IsAdicComplete K A] : IsAdicComplete J A := by
  haveI : IsHausdorff J A := GlobalTheory.NilpotentEval.isHausdorff_of_pow_le h
  haveI : IsPrecomplete J A := GlobalTheory.NilpotentEval.isPrecomplete_of_pow_le h hKJ
  exact {}
end UpperTheory.V.UnitaryThreeInertia
