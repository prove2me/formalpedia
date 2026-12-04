-- Prove2me | solution 1 for GlobalTheory.PSer.Laws.gam_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:25:36.924598+00:00
-- url     : https://prove2.me/submissions/9157fcdc-8498-437d-a101-b056e23b2d7f

import Mathlib
import Definitions.hex_db.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ImportsAlt
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_20.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UntiltFrobeniusLaurentSeriesHasSumBoundFrobenius
import Theorems.hex_23.hex_c3.Thm_GlobalTheory_PSer_Laws_sz_nonneg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.Per Filter Topology
open scoped Formalism.Per
open GlobalTheory GlobalTheory.PSer GlobalTheory.PSer.Laws
variable {l : ℕ} [Fact l.Prime]
theorem solution (h j : ℕ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ gam l h j r := by
  exact Real.iSup_nonneg (sz_nonneg h j hr)
