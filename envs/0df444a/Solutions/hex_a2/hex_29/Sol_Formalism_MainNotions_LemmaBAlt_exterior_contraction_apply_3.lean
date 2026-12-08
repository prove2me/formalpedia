-- Prove2me | solution 3 for Formalism.MainNotions.LemmaBAlt.exterior_contraction_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:44:29.918282+00:00
-- url     : https://prove2.me/submissions/967101f9-5cff-49e0-8bcc-f3d8b57a687b

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_f2.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_DividedPowerZeroOfGlActionZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
variable {n : ℕ} {P : Type*} [CommRing P]
theorem solution (m : Fin n) (K : Finset (Fin n) → P) (J : Finset (Fin n)) :
    exteriorContraction P m K J = if m ∈ J then 0 else exteriorSign P J m * K (insert m J) := by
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
  | (try unfold exteriorContraction; try unfold exteriorSign; try unfold insert; first | rfl | simp_all | ring | omega | grind | aesop)
