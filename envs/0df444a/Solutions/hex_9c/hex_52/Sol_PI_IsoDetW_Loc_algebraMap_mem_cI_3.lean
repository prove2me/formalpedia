-- Prove2me | solution 3 for PI.IsoDetW.Loc.algebraMap_mem_cI
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:47:41.907723+00:00
-- url     : https://prove2.me/submissions/808145c0-3efd-469b-991f-37fdd9cf2183

import Mathlib
import Definitions.hex_03.hex_03.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IsometryDeterminant_LidxAntisymm
import Definitions.hex_4a.hex_44.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IsometryDeterminant_AlgebraMapMemCI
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
theorem solution {J : Ideal R} {y : R} : algebraMap R K y ∈ cI K J ↔ y ∈ J := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold algebraMap; first | tauto | simp_all | grind | aesop)
