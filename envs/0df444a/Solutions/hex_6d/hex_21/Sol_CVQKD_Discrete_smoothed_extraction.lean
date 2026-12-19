-- Prove2me | solution 1 for CVQKD.Discrete.smoothed_extraction
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:07:18.339337+00:00
-- url     : https://prove2.me/submissions/5e14414e-63e9-4f96-8a6b-795d5ecd6ba0

import Definitions.hex_b9.hex_fc.Def_CVQKD_Discrete_Protocol_Raw
import Definitions.hex_7e.hex_da.Def_CVQKD_Discrete_Protocol_Smoothing
import Definitions.hex_da.hex_9a.Def_CVQKD_Parallel_Extraction_Blocks
import Definitions.hex_13.hex_47.Def_CVQKD_Parallel_Extraction_Collision
import Definitions.hex_8e.hex_25.Def_CVQKD_Parallel_Extraction_Whitening
import Definitions.hex_4b.hex_d3.Def_CVQKD_Parallel_Reconciliation_PrehashKernel
import Definitions.hex_40.hex_76.Def_CVQKD_Security_PublicKeys
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_53.hex_36.Def_CVQKD_TraceClass_TraceNormCharacterization
import Definitions.hex_a5.hex_99.Def_CVQKD_TraceClass_TraceNormFinite
import Theorems.hex_63.hex_82.Thm_CVQKD_Parallel_Extraction_operator_leftover_hashing
import Theorems.hex_d7.hex_e8.Thm_CVQKD_Parallel_Extraction_secrecyDefect_approximation

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
open scoped BigOperators ComplexOrder Classical ENNReal
open MeasureTheory Filter TopologicalSpace CVQKD.Security
open CVQKD.Parallel.Extraction CVQKD.Parallel.Reconciliation
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
open CVQKD
open CVQKD.Discrete
variable {Z F Key H : Type*} [Fintype Z] [Fintype F] [Fintype Key]
  [DecidableEq Key] [Nonempty Key] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

theorem solution (p : F → ℝ) (hp : ProbabilityWeights p)
    (h : F → Z → Key) (hh : TwoUniversal p h)
    (ω : Z → HermitianTC H) {a : ℝ} (ha : 0 ≤ a) :
    secrecyDefect p h ω ≤ smoothingCost ω a +
      (1/2 : ℝ) * Real.sqrt ((Fintype.card Key : ℝ) * a) := by
  rw [← sub_le_iff_le_add]
  apply le_csInf (smoothing_nonempty ω ha)
  rintro d ⟨W,S,hw,ht,hs,hs',hd,rfl⟩
  have he := operator_leftover_hashing p hp h hh W S hw hs hd
  have hl := mul_le_mul_of_nonneg_left hs' (Nat.cast_nonneg (α := ℝ) (Fintype.card Key))
  have hm := (mul_le_of_le_one_right (mul_nonneg (Nat.cast_nonneg _)
    hs.trace_nonneg) ht).trans hl
  have hx := he.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hm) (by norm_num))
  linarith [secrecyDefect_approximation p hp h ω W]
