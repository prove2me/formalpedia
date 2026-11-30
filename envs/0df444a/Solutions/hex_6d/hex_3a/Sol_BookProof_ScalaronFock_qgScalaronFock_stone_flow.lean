-- Prove2me | solution 1 for BookProof.ScalaronFock.qgScalaronFock_stone_flow
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-19T07:46:48.939745+00:00
-- url     : https://prove2.me/submissions/08d2dac3-035b-45b0-b647-7d50be30a135

import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_c5.hex_4e.Def_ChapterStarobinskyPotential
import Definitions.hex_30.hex_53.Def_ChapterScalaronCoreEsa
import Definitions.hex_68.hex_a6.Def_ChapterDirectSumEsa
import Definitions.hex_de.hex_41.Def_ChapterQuantumGravityDensitized
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Mathlib
import Definitions.hex_1f.hex_4c.Def_ChapterScalaronFockEsa
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_70.hex_62.Def_ChapterStoneResolvent
import Theorems.hex_eb.hex_79.Thm_BookProof_StoneBridge_exists_stone_flow_of_esa
import Theorems.hex_22.hex_79.Thm_BookProof_ScalaronFock_qgFockCore_dense
import Theorems.hex_05.hex_b0.Thm_BookProof_ScalaronFock_qgScalaronFock_symmetric
import Theorems.hex_64.hex_22.Thm_BookProof_ScalaronFock_qgScalaronFock_esa
-- Generated from ChapterScalaronFockEsa.lean — theorem BookProof.ScalaronFock.qgScalaronFock_stone_flow
open BookProof.EsaClosure
open BookProof.StoneBridge
open BookProof.ScalaronFock


open Filter Topology MeasureTheory SchwartzMap


open BookProof.FarisLavine BookProof.Starobinsky BookProof.ScalaronEsa
open BookProof.DirectSumEsa BookProof.StoneBridge BookProof.EsaClosure
open BookProof.QuantumGravityDensitized BookProof.ChapterStoneResolvent

noncomputable section

variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℝ (E n)]
  [∀ n, FiniteDimensional ℝ (E n)] [∀ n, MeasurableSpace (E n)] [∀ n, BorelSpace (E n)]


theorem solution (M alpha : ℝ) :
    ∃ (T : UnboundedSelfAdjoint qgFock) (U : ℝ → (qgFock →L[ℂ] qgFock)),
      IsSelfAdjointExtension (qgScalaronFockHamiltonian M alpha) T.op ∧ IsStoneFlow T U := by
  exact BookProof.StoneBridge.exists_stone_flow_of_esa _ BookProof.ScalaronFock.qgFockCore_dense
    (BookProof.ScalaronFock.qgScalaronFock_symmetric M alpha) (BookProof.ScalaronFock.qgScalaronFock_esa M alpha)

