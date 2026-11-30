-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.far_region_inequalities
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:36:40.44113+00:00
-- url     : https://prove2.me/submissions/b7302378-bc96-42fb-ab54-1c380335f7da

import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_7a.hex_0a.Def_Formalism_FlagUnipotentLattices_HalfDeltaL1Bound
import Definitions.hex_d5.hex_fe.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalFunctionIntegrableOfLocal
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData
attribute [instance] CData.hN CData.hI CData.hC CData.sN CData.sI CData.sC CData.sf
open Formalism.HermitianLatticeCounting.S7 (Ydat epsN)
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution {ε h N : ℝ} (hε : 0 < ε) (h1 : 2 * N * ε ≤ 1) (hN : 1 ≤ N) (hb : 64 * N ≤ h * ε ^ 2) :
    32 * (2 * N) ≤ h * ε ∧ 16 ≤ h * ε ^ 2 := by
  have hε1 : ε ≤ 1 := by nlinarith
  have hh : 0 ≤ h := by
    by_contra hneg
    have : h * ε ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hneg) (by positivity)
    linarith
  have h2 : ε ^ 2 ≤ ε := by nlinarith
  have h3 : h * ε ^ 2 ≤ h * ε := mul_le_mul_of_nonneg_left h2 hh
  constructor <;> linarith
end Formalism.MainNotions.BridgeLemma
