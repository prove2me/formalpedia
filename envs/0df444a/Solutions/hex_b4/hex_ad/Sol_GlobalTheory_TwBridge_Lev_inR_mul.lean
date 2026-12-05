-- Prove2me | solution 1 for GlobalTheory.TwBridge.Lev.inR_mul
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:49:19.048419+00:00
-- url     : https://prove2.me/submissions/29346a52-7f50-45e6-89bd-1274992310c8

import Mathlib
import Definitions.hex_3b.hex_86.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EntryAgree
import Definitions.hex_48.hex_11.Def_Formalism_LocalToGlobal_Columns_ChainTw
import Definitions.hex_29.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ConjSymmEntry
import Definitions.hex_ca.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemStabLIff
import Definitions.hex_0a.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ResiduesOfCompletionAtPrimeWithUniformizer
import Definitions.hex_cb.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ToLocEqMapToMatrix
import Definitions.hex_2a.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SymmetricChainSupportOneOfPattern
import Definitions.hex_3e.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ParahoricLevelsCharactersDoubleCosetsAgreeRation

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.TwBridge
open GlobalTheory.SymBridge (toLoc IsOrd yPos xPos IsCompl)
open GlobalTheory.SymSupport (InR mem_R_of_inR)
noncomputable section
open GlobalTheory GlobalTheory.TwBridge GlobalTheory.TwBridge.Lev
variable {k : Type} [Field k] {n : Type} [Fintype n] [DecidableEq n] {c : ℕ}
theorem solution {g h : Matrix (n ⊕ Fin c) (n ⊕ Fin c) k} (hg : InR g) (hh : InR h) : InR (g * h) := by
  refine ⟨fun l s => ?_, fun r i hl => ?_⟩
  · rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero ?_
    rintro (m | m) -
    · rw [hg.1, zero_mul]
    · rw [hh.1, mul_zero]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (Sum.inr i)]
    · rw [hh.2 _ i le_rfl, Matrix.one_apply_eq, mul_one, hg.2 r i hl]
    · rintro (m | m) - hm
      · rcases r with r | r
        · rw [hh.2 (.inl m) i hl, Matrix.one_apply_ne hm, mul_zero]
        · rw [hg.1, zero_mul]
      · by_cases hmi : i.val ≤ m.val
        · rw [hh.2 (.inr m) i (by simpa [RootEx.lev] using hmi), Matrix.one_apply_ne hm, mul_zero]
        · have h1 : RootEx.lev 1 (Sum.inr m : n ⊕ Fin c) < RootEx.lev 1 r := lt_of_lt_of_le (by simp only [RootEx.lev, Sum.elim_inr]; omega) hl
          rw [hg.2 r m h1.le, Matrix.one_apply_ne (by rintro rfl; exact lt_irrefl _ h1), zero_mul]
    · simp
