-- Prove2me | solution 1 for GroundTheory.Global.Quadratic.LFunction_changeLevel_of_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:04:58.615788+00:00
-- url     : https://prove2.me/submissions/941a31dd-c95e-4473-8cc6-072f8449c9b7

import Mathlib
import Definitions.hex_c1.hex_3a.Def_GroundTheory_GlobalFields_AnalyticClassNumber_QuadraticLegendre
import Definitions.hex_ef.hex_47.Def_GroundTheory_GlobalFields_AnalyticClassNumber_QuadraticDirichletConductor
import Definitions.hex_f6.hex_1f.Def_GroundTheory_GlobalFields_AnalyticClassNumber_QuadraticHurwitzZero
import Definitions.hex_6b.hex_f9.Def_GroundTheory_GlobalFields_Artin_ConductorInduction
import Definitions.hex_ea.hex_02.Def_GroundTheory_GlobalFields_Artin_ConductorOneDim
import Definitions.hex_90.hex_b4.Def_GroundTheory_GlobalFields_AnalyticClassNumber_QuadraticConductor

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open NumberField IsDedekindDomain Module GroundTheory.LocalField NumberField.InfinitePlace NumberField.Units
open scoped Real
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Quadratic
variable (K : Type) [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
variable {N M : ℕ} (h : N = M) (χ : DirichletCharacter ℂ N)
namespace GroundTheory.Global.Quadratic
theorem _root_.solution [NeZero N] [NeZero M] (s : ℂ) :
    DirichletCharacter.LFunction (DirichletCharacter.changeLevel (dvd_of_eq h) χ) s =
      DirichletCharacter.LFunction χ s := by
  subst h
  rw [DirichletCharacter.changeLevel_self]
end GroundTheory.Global.Quadratic
