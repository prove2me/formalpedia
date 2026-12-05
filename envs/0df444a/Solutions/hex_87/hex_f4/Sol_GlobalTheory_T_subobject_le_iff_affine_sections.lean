-- Prove2me | solution 1 for GlobalTheory.T.subobject_le_iff_affine_sections
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:21:27.761251+00:00
-- url     : https://prove2.me/submissions/7d551edd-0f44-423c-8dab-fcc131b57e89

import Mathlib
import Definitions.hex_1b.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubobjectLeIffAffineSections
import Definitions.hex_b2.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowSubSuccLe
import Definitions.hex_78.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubobjectLeIffAffineSectionsStatement
import Theorems.hex_13.hex_a7.Thm_GlobalTheory_CompanionTheory_GE_le_iff_secs_subset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE
set_option maxHeartbeats 1000000
theorem solution : ∀ {X : Scheme.{0}} {E : X.Modules} (S T : Subobject E), S ≤ T ↔ ∀ U : X.affineOpens, secs S (U : X.Opens) ⊆ secs T (U : X.Opens) := by
  first | exact @GlobalTheory.CompanionTheory.GE.le_iff_secs_subset | exact GlobalTheory.CompanionTheory.GE.le_iff_secs_subset | (intros; apply GlobalTheory.CompanionTheory.GE.le_iff_secs_subset <;> assumption)
