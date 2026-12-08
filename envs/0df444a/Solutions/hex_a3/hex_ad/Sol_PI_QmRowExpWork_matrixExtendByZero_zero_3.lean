-- Prove2me | solution 3 for PI.QmRowExpWork.matrixExtendByZero_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:28:41.052364+00:00
-- url     : https://prove2.me/submissions/1cfd008a-79d9-4eae-802d-d26e9f180641

import Definitions.hex_2b.hex_58.Def_Formalism_PeriodIntegrals_QmRowExp
import Definitions.hex_97.hex_b1.Def_Formalism_PeriodIntegrals_QmRowForm
import Definitions.hex_bf.hex_5f.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_GeneratorCommutatorQuantumDet
import Definitions.hex_35.hex_1d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RowExpansionMinor_FirstColumnSplitBijective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open PI PI.QmRowExpWork
open Formalism.REAL
theorem solution {m : ℕ} (τ : Equiv.Perm (Fin m)) : ext0 τ 0 = 0 := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold ext0; first | rfl | simp_all | ring | omega | grind | aesop)
