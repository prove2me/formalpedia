-- Prove2me | solution 3 for GlobalTheory.FullRankCoinv.UnitMinor.submatrix_mul_left
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:11:48.265954+00:00
-- url     : https://prove2.me/submissions/3372faec-b770-4697-b0ac-c3e20fc1e781

import Mathlib
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Definitions.hex_08.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LastColsVal
import Definitions.hex_64.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitMinorTranslate
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.SplitFlip ValuativeRel
open scoped Matrix
attribute [-instance] Formalism.DoubleCosetMeasures.instMeasGL
noncomputable section
open GlobalTheory GlobalTheory.FullRankCoinv GlobalTheory.FullRankCoinv.UnitMinor
theorem solution {K : Type} [Field K] {n d : ℕ} (B : Matrix (Fin n) (Fin n) K)
    (Y : Matrix (Fin n) (Fin d) K) (g : Fin n ↪ Fin d) :
    (B * Y).submatrix id g = B * Y.submatrix id g := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold submatrix; try unfold Y.submatrix; first | rfl | omega | ring | norm_num | simp_all | grind)
