-- Prove2me | solution 1 for BookProof.ChapterLinftyMaximalAbelian.multOp_algebra_maximal_abelian
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-10T09:59:26.171053+00:00
-- url     : https://prove2.me/submissions/c959e11e-ce27-4164-ab41-2f8f8e55e4d2

-- Generated from ChapterLinftyMaximalAbelian.lean — solution of BookProof.ChapterLinftyMaximalAbelian.multOp_algebra_maximal_abelian
import Mathlib
import Definitions.hex_6a.hex_a9.Def_ChapterLinftyMaximalAbelian
import Theorems.hex_fa.hex_59.Thm_BookProof_ChapterLinftyMaximalAbelian_memLp_top_symbol
import Theorems.hex_ab.hex_f6.Thm_BookProof_ChapterLinftyMaximalAbelian_commutant_eq_multOp
import Definitions.hex_8c.hex_4d.Def_ChapterLinftyMultiplication
open BookProof.ChapterLinftyMaximalAbelian



noncomputable section

open MeasureTheory ENNReal Complex


open BookProof.ChapterLinftyMultiplication

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]

set_option maxHeartbeats 1000000 in
theorem solution (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    (hT : CommutesWithMultOps T) :
    ∃ (ψ : α → ℂ) (hψ : MemLp ψ ⊤ μ), T = multOp ψ hψ := ⟨symbol T, memLp_top_symbol hT, commutant_eq_multOp hT⟩
