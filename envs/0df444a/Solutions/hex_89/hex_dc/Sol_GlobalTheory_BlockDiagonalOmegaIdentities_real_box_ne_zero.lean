-- Prove2me | solution 1 for GlobalTheory.BlockDiagonalOmegaIdentities.real_box_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T18:54:56.333328+00:00
-- url     : https://prove2.me/submissions/dbc06898-bcd9-43d8-9dc0-49e0f0b10037

import Mathlib
import Definitions.hex_a2.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MatchingOfParts
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RankEqCardIffExistsFrameMatrixFirstColumnBlock
import Definitions.hex_a9.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatBoxDecomposition
import Definitions.hex_be.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenStabilizerSchwartzBruhat
import Definitions.hex_2b.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LinearChangeOfVariablesLocalFieldMatrix
import Definitions.hex_1f.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusReciprocityUnitary
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_a0.hex_75.Thm_GlobalTheory_CuspDecay_measure_lt_top
import Theorems.hex_16.hex_3f.Thm_GlobalTheory_RankCoinv_Decomp_mem_box_self
import Theorems.hex_e8.hex_dd.Thm_GlobalTheory_RankCoinv_isClopen_box
import Theorems.hex_25.hex_f4.Thm_GlobalTheory_RankCoinv_isCompact_box
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.WeilM GlobalTheory.SplitFlip GlobalTheory.RankCoinv MeasureTheory ValuativeRel
open scoped Matrix
open GlobalTheory GlobalTheory.BlockDiagonalOmegaIdentities
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {a d : ℕ} [MeasurableSpace (Matrix (Fin a) (Fin d) k)] [BorelSpace (Matrix (Fin a) (Fin d) k)]
  (μ : Measure (Matrix (Fin a) (Fin d) k)) [μ.IsAddHaarMeasure]
namespace GlobalTheory.BlockDiagonalOmegaIdentities
theorem _root_.solution (ϖ : kˣ) (m : ℕ) :
    (μ.real (box ϖ (0 : Matrix (Fin a) (Fin d) k) (fun _ => m)) : ℂ) ≠ 0 := by
  have hpos : 0 < μ (box ϖ 0 (fun _ => m)) :=
    (isClopen_box ϖ 0 _).isOpen.measure_pos μ ⟨0, Decomp.mem_box_self ϖ 0 _⟩
  have hfin : μ (box ϖ 0 (fun _ => m)) < ⊤ := (isCompact_box ϖ 0 _).measure_lt_top
  exact Complex.ofReal_ne_zero.2 (ENNReal.toReal_pos hpos.ne' hfin.ne).ne'
end GlobalTheory.BlockDiagonalOmegaIdentities
