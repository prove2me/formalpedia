-- Prove2me | solution 2 for GroundTheory.Automorphic.AutomorphicForm.complexCompM_archMatOfComps
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T08:31:26.103914+00:00
-- url     : https://prove2.me/submissions/02eff113-f5ff-43ff-805b-6de1b53e69bd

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
theorem solution
    (Yr : {w : InfinitePlace K // IsReal w} → Matrix (Fin n) (Fin n) ℝ)
    (Yc : {w : InfinitePlace K // IsComplex w} → Matrix (Fin n) (Fin n) ℂ)
    (v : {w : InfinitePlace K // IsComplex w}) : complexCompM v (archMatOfComps Yr Yc) = Yc v := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
