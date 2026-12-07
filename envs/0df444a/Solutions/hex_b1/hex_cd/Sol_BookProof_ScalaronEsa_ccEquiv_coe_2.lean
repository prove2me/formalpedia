-- Prove2me | solution 2 for BookProof.ScalaronEsa.ccEquiv_coe
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:57:19.079734+00:00
-- url     : https://prove2.me/submissions/fcc292c6-b156-4f1c-b724-c05cd0d37d22

-- Generated from ChapterScalaronCoreEsa.lean — theorem BookProof.ScalaronEsa.ccEquiv_coe
import Mathlib
import Definitions.hex_30.hex_53.Def_ChapterScalaronCoreEsa
open BookProof.ScalaronEsa


open Filter Topology MeasureTheory SchwartzMap


open BookProof.StrichartzWave BookProof.FarisLavine BookProof.Starobinsky
open BookProof.QuantumGravityDensitized BookProof.StoneBridge BookProof.NavierStokesFlow
open BookProof.ChapterStoneResolvent BookProof.EsaClosure

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
theorem solution (f : ccSchwartz E) :
    ((ccEquiv E f : ccDomain E) : Lp ℂ 2 (volume : Measure E))
      = (f : 𝓢(E, ℂ)).toLp 2 (volume : Measure E) := by 
  rfl
