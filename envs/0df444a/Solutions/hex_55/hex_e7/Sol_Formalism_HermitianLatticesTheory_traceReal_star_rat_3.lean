-- Prove2me | solution 3 for Formalism.HermitianLatticesTheory.traceReal_star_rat
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:41:13.167631+00:00
-- url     : https://prove2.me/submissions/1e59202e-d503-4796-96b3-367a72769904

import Mathlib
import Definitions.hex_e3.hex_f6.Def_Formalism_HermitianLattices_DefsCS
import Definitions.hex_e3.hex_18.Def_Formalism_HermitianLattices_HermitianLatticesProofs_ThetaSummable
import Definitions.hex_5e.hex_8d.Def_Lemmata_GeneralBFactSecondSide_Imports
import Definitions.hex_80.hex_3a.Def_Formalism_HermitianLattices_HermitianLatticesProofs_TraceReal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module Matrix
noncomputable section
open Formalism Formalism.HermitianLatticesTheory
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
theorem solution (q : ℚ) : starRingEnd K (algebraMap ℚ K q) = algebraMap ℚ K q := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold starRingEnd; try unfold algebraMap; first | rfl | ring | abel | norm_num | simp_all | grind)
