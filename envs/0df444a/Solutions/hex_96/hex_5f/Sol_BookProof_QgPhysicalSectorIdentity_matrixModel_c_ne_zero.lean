-- Prove2me | solution 1 for BookProof.QgPhysicalSectorIdentity.matrixModel_c_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-19T04:22:05.438273+00:00
-- url     : https://prove2.me/submissions/b3c37f78-fefd-4fb9-bb98-1df604a992d8

import Definitions.hex_6f.hex_3b.Def_ChapterFockQuadraticEsa
import Definitions.hex_54.hex_cf.Def_ChapterOperatorSeriesEsa
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
import Definitions.hex_a2.hex_2b.Def_ChapterNavierStokesDeficiency
import Definitions.hex_33.hex_65.Def_ChapterNavierStokesIkebeKato
import Mathlib
import Definitions.hex_26.hex_16.Def_ChapterQgPhysicalSectorIdentity
import Definitions.hex_7d.hex_ed.Def_ChapterGaugeFixing
-- Generated from ChapterQgPhysicalSectorIdentity.lean — theorem BookProof.QgPhysicalSectorIdentity.matrixModel_c_ne_zero
open BookProof.GaugeFixing
open BookProof.QgPhysicalSectorIdentity



open BookProof.GaugeFixing
open BookProof.FockQuadratic
open BookProof.OperatorSeries
open BookProof.FarisLavine
open BookProof.NavierStokesFlow BookProof.NavierStokesFlow.LpNat
open BookProof.NavierStokesFlow.IkebeKato
open scoped ENNReal

variable {F : BiDegree → Type} (S : DerivativeVariableFixingSystem F)


theorem solution : (BookProof.QgPhysicalSectorIdentity.matrixModel.c : Mat2) ≠ 0 := by
  intro h
  have h1 := congrFun (congrFun h 0) 1
  revert h1
  change (-Qm : Mat2) 0 1 = 0 → False
  simp [Qm]

