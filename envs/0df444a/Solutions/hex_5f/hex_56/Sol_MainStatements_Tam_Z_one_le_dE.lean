-- Prove2me | solution 1 for MainStatements.Tam.Z.one_le_dE
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T18:01:34.849042+00:00
-- url     : https://prove2.me/submissions/2f65b06a-20b6-42bb-8a76-71c84315dc49

import Definitions.hex_2d.hex_4f.Def_Development_WeilBound_RepresentationTheoryGL_TubeMeasures_DisjointTubes_TubeSt
import Definitions.hex_d2.hex_f9.Def_Development_WeilBound_RepresentationTheoryGL_TubeMeasures_DisjointTubes_FormalDegreeRankTwo_FinrankEqTwoFdeg
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix GlobalTheory.AdLat GlobalTheory.UCls GlobalTheory.SUVol ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Up
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.StandardLattice Formalism.IndefR.Lev Formalism.IndefR.Datum GlobalTheory.AdelicScalar
open GlobalTheory.CovTop.VolUp
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open MainStatements MainStatements.Tam MainStatements.Tam.Z

theorem solution (E : Type) [Field E] [NumberField E] : 1 ≤ dE E := by
  have h : (NumberField.discr E) ≠ 0 := NumberField.discr_ne_zero E
  unfold dE
  have : (1:ℤ) ≤ |NumberField.discr E| := Int.one_le_abs h
  have h2 : (1:ℝ) ≤ ((|NumberField.discr E| : ℤ) : ℝ) := by exact_mod_cast this
  simpa using h2
