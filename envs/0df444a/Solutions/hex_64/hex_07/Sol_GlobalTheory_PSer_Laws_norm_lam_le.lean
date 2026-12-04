-- Prove2me | solution 1 for GlobalTheory.PSer.Laws.norm_lam_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T12:14:43.842686+00:00
-- url     : https://prove2.me/submissions/22b53317-0689-429e-a84e-fa70f5120af8

import Mathlib
import Definitions.hex_db.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ImportsAlt
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_20.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UntiltFrobeniusLaurentSeriesHasSumBoundFrobenius
import Theorems.hex_f1.hex_ae.Thm_GlobalTheory_PSer_Laws_norm_term
import Theorems.hex_80.hex_1c.Thm_GlobalTheory_PSer_Laws_sz_mono
import Theorems.hex_36.hex_39.Thm_GlobalTheory_PSer_Laws_bdd_sz
import Theorems.hex_91.hex_89.Thm_GlobalTheory_PSer_Laws_gam_nonneg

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
namespace GlobalTheory.PSer.Laws
theorem _root_.solution {h : ℕ} (hh : 1 ≤ h) (j : ℕ) {x : Fl l} {r : ℝ} (hx : ‖sh x‖ ≤ r) (hr : r < 1) :
    ‖lam h j x‖ ≤ gam l h j r := by
  have h0 : 0 ≤ r := (norm_nonneg _).trans hx
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (gam_nonneg h j h0) fun n => ?_
  rw [norm_term]
  exact (sz_mono h j (norm_nonneg _) hx n).trans (le_ciSup (bdd_sz hh j h0 hr) n)
end GlobalTheory.PSer.Laws
