-- Prove2me | solution 1 for GroundTheory.Automorphic.AutomorphicForm.realCompM_archMatOfComps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T22:00:55.825381+00:00
-- url     : https://prove2.me/submissions/3b71e0e9-8788-443b-a759-389b56baeb83

import Mathlib
import Definitions.hex_97.hex_96.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableCartan
import Definitions.hex_6d.hex_51.Def_GroundTheory_AutomorphicForms_RealGroupsPolar
import Definitions.hex_f2.hex_27.Def_GroundTheory_AutomorphicForms_L2LocalComponents_ArchPolar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.mixedEmbedding NumberField.InfinitePlace Matrix
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.AutomorphicForm
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.AutomorphicForm
theorem _root_.solution (Yr : {w : InfinitePlace K // IsReal w} → Matrix (Fin n) (Fin n) ℝ)
    (Yc : {w : InfinitePlace K // IsComplex w} → Matrix (Fin n) (Fin n) ℂ)
    (v : {w : InfinitePlace K // IsReal w}) : realCompM v (archMatOfComps Yr Yc) = Yr v := by
  ext i j
  rfl
end GroundTheory.Automorphic.AutomorphicForm
