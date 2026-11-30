-- Prove2me | solution 1 for BookProof.ScalaronFock.fockSmoothPotential_symmetric
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-11T09:08:04.828144+00:00
-- url     : https://prove2.me/submissions/8d40f5e7-3ca1-498f-abb6-64ea596bb604

-- Generated from ChapterScalaronFockEsa.lean — solution of BookProof.ScalaronFock.fockSmoothPotential_symmetric
import Mathlib
import Definitions.hex_1f.hex_4c.Def_ChapterScalaronFockEsa
import Theorems.hex_87.hex_ea.Thm_BookProof_DirectSumEsa_dsOp_symmetricOn
import Theorems.hex_73.hex_ab.Thm_BookProof_ScalaronEsa_smoothPotential_symmetric
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_c5.hex_4e.Def_ChapterStarobinskyPotential
import Definitions.hex_68.hex_a6.Def_ChapterDirectSumEsa
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_de.hex_41.Def_ChapterQuantumGravityDensitized
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_30.hex_53.Def_ChapterScalaronCoreEsa
open BookProof.ScalaronFock



open Filter Topology MeasureTheory SchwartzMap


open BookProof.FarisLavine BookProof.Starobinsky BookProof.ScalaronEsa
open BookProof.DirectSumEsa BookProof.StoneBridge BookProof.EsaClosure
open BookProof.QuantumGravityDensitized BookProof.ChapterStoneResolvent

noncomputable section

variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℝ (E n)]
  [∀ n, FiniteDimensional ℝ (E n)] [∀ n, MeasurableSpace (E n)] [∀ n, BorelSpace (E n)]

set_option maxHeartbeats 1000000 in
theorem solution (W : ∀ n, E n → ℝ)
    (hW : ∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (W n)) :
    SymmetricOn (nestedCore E) (fockSmoothPotentialOp W hW) := dsOp_symmetricOn _ (fun n => smoothPotential_symmetric (W n) (hW n))
