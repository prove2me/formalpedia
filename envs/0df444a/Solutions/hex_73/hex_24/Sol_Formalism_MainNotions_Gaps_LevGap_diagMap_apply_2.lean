-- Prove2me | solution 2 for Formalism.MainNotions.Gaps.LevGap.diagMap_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:58:04.226661+00:00
-- url     : https://prove2.me/submissions/16974e79-b984-46fd-829a-e5b5e568a93c

import Mathlib
import Definitions.hex_5b.hex_a9.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapFacts
import Definitions.hex_a8.hex_19.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.LevGap
open NumberField Formalism.UG Formalism.BasicNotions
variable {E : Type} [Field E] [NumberField E] {n : Type} [Fintype n] [DecidableEq n]
theorem solution (a : n → E) (x : n → 𝓞 E) (i : n) :
    diagMap a x i = a i * (x i : E) := by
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
