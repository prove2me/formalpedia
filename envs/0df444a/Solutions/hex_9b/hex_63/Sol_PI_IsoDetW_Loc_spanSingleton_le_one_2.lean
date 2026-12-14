-- Prove2me | solution 2 for PI.IsoDetW.Loc.spanSingleton_le_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:32:21.877975+00:00
-- url     : https://prove2.me/submissions/7f43da06-6a82-4364-86c2-092ba4d8cd83

import Mathlib
import Definitions.hex_4a.hex_44.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IsometryDeterminant_AlgebraMapMemCI
import Definitions.hex_d8.hex_a2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IsometryDeterminant_SpanSingletonAlgebraMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.IsoDetW PI.IsoDetW.Loc
open PI.IsoDetDefs IsDedekindDomain
variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
local notation "FI" => FractionalIdeal (nonZeroDivisors R) K
theorem solution (x : R) :
    FractionalIdeal.spanSingleton (nonZeroDivisors R) (algebraMap R K x) ≤ 1 := by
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
  | (try unfold FractionalIdeal.spanSingleton; try unfold nonZeroDivisors; try unfold algebraMap; first | rfl | simp_all | ring | omega | grind | aesop)
