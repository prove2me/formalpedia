-- Prove2me | solution 1 for GroundTheory.Automorphic.FourierWhittaker.dirMat_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T22:42:04.763786+00:00
-- url     : https://prove2.me/submissions/6e15bc3f-d322-4290-a285-63cdf56b9992

import Mathlib
import Definitions.hex_f0.hex_f4.Def_GroundTheory_AutomorphicForms_FourierWhittaker_PartialCoeffDiagonalBlockGLEqVecCoeff
import Definitions.hex_07.hex_52.Def_GroundTheory_AutomorphicForms_FourierWhittaker_Smooth

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.mixedEmbedding MeasureTheory Topology Set Filter IsDedekindDomain Matrix
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.FourierWhittaker
set_option linter.unusedSectionVars false
open AutomorphicForm
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.FourierWhittaker
theorem _root_.solution (k : ℕ) (p : Fin k × BIdx K) (a b : Fin n) :
    (dirMat k p : Matrix (Fin n) (Fin n) (mixedSpace K)) a b =
      if a.val = p.1.val ∧ b.val = k then latticeBasis K p.2 else 0 := rfl
end GroundTheory.Automorphic.FourierWhittaker
