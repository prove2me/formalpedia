-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.cn_cnt_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:33:08.998401+00:00
-- url     : https://prove2.me/submissions/957eba89-508f-4a9c-9a2a-f57c882bad23

import Definitions.hex_97.hex_a4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CnMeasurableSetReg
import Definitions.hex_c0.hex_de.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CnMeasurablePsi
import Theorems.hex_de.hex_74.Thm_Formalism_MainNotions_LeviCoordinates_cn_la_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution {a : ℕ} (j : Fin a → ℕ) (n0 f : ℕ) {de : ℝ} (hde : 0 ≤ de) {t : Fin a → ℝ} (ht : t ∈ cn_Reg a) :
    0 ≤ cn_cnt j n0 f de t :=
  Finset.prod_nonneg fun r _ => by have := (cn_la_mem ht r).1; positivity
end Formalism.MainNotions.LeviCoordinates
