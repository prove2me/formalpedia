-- Prove2me | solution 1 for GroundTheory.Automorphic.FourierWhittaker.colGL_torusPt_single_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T22:45:37.75307+00:00
-- url     : https://prove2.me/submissions/9dd60807-12d3-468b-81f3-88930e8f610c

import Mathlib
import Definitions.hex_f0.hex_f4.Def_GroundTheory_AutomorphicForms_FourierWhittaker_PartialCoeffDiagonalBlockGLEqVecCoeff
import Definitions.hex_07.hex_52.Def_GroundTheory_AutomorphicForms_FourierWhittaker_Smooth
import Theorems.hex_07.hex_43.Thm_GroundTheory_Automorphic_FourierWhittaker_expG_smul_dirY
import Theorems.hex_f5.hex_0d.Thm_GroundTheory_Automorphic_FourierWhittaker_infEmb_mul_eq
import Theorems.hex_7f.hex_e1.Thm_GroundTheory_Automorphic_FourierWhittaker_infEmb_expG_dirMat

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
theorem _root_.solution (k : ℕ) (hk : k < n) (g : AdelicGLn.AdelicGL K n)
    (p : Fin k × BIdx K) (s : ℝ) :
    colGL k (torusPt (Pi.single p s)) * g = g * oneParam (dirY k g p) s := by
  rw [oneParam, expG_smul_dirY, ← infEmb_expG_dirMat k hk, infEmb_mul_eq]
end GroundTheory.Automorphic.FourierWhittaker
