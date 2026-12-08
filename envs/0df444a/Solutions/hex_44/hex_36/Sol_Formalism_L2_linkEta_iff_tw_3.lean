-- Prove2me | solution 3 for Formalism.L2.linkEta_iff_tw
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:34:11.632726+00:00
-- url     : https://prove2.me/submissions/2898dd8a-7982-4519-ac02-dad6693bbe90

import Definitions.hex_36.hex_6c.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverThm
import Definitions.hex_37.hex_a9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ThetaScalarFamilyOfEigenvalue
import Definitions.hex_3e.hex_75.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions
open Formalism Formalism.L2
theorem solution {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) : Formalism.MainNotions.LinkEta Fm ↔ LocsCoverTwF Fm := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold Formalism.MainNotions.LinkEta; try unfold LocsCoverTwF; first | tauto | simp_all | grind | aesop)
