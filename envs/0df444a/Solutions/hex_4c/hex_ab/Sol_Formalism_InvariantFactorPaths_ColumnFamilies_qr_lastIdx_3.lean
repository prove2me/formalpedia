-- Prove2me | solution 3 for Formalism.InvariantFactorPaths.ColumnFamilies.qr_lastIdx
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:19:22.653001+00:00
-- url     : https://prove2.me/submissions/d3ef64b3-68ef-4b88-bef6-abd600dc0803

import Definitions.hex_32.hex_cc.Def_Formalism_ThetaLogCoordinates_DualWeylCoordinates_DualWeylProofs_HighestWeightSpaceFinite
import Definitions.hex_28.hex_5c.Def_Formalism_ThetaLogCoordinates_DualWeylCoordinates_DualWeylProofs_HighestWeightIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.InvariantFactorPaths Formalism.InvariantFactorPaths.ColumnFamilies
theorem solution (m : ℕ) : lastIdx (m + 1) = Fin.last m := by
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
  | (try unfold lastIdx; try unfold Fin.last; first | rfl | omega | ring | norm_num | simp_all | grind)
