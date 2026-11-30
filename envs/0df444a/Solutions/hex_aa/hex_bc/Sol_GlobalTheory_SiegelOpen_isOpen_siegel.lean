-- Prove2me | solution 1 for GlobalTheory.SiegelOpen.isOpen_siegel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:54:36.418975+00:00
-- url     : https://prove2.me/submissions/12c48cff-6722-445e-9297-574778f1e029

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_91.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelPeriodMapSimplyConnected
import Theorems.hex_b6.hex_62.Thm_GlobalTheory_SiegelOpen_continuous_tauU
import Theorems.hex_07.hex_a8.Thm_GlobalTheory_SiegelOpen_isSymm_tauU
import Theorems.hex_49.hex_de.Thm_GlobalTheory_IsSiegel_eventually_isSiegel


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.SiegelOpen
open GlobalTheory
namespace GlobalTheory.SiegelOpen
theorem _root_.solution (g : ℕ) : IsOpen (siegel g) := by
  refine isOpen_iff_mem_nhds.mpr fun s hs => ?_
  filter_upwards [(continuous_tauU g).continuousAt.eventually
    (IsSiegel.eventually_isSiegel hs)] with t ht
  exact ht (isSymm_tauU t)
end GlobalTheory.SiegelOpen
