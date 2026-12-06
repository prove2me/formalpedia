-- Prove2me | solution 1 for GlobalTheory.SymChain.RowShift.exists_add_row
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:37:46.441256+00:00
-- url     : https://prove2.me/submissions/5c8c8b6f-6317-4d43-86c4-fccfb4418144

import Mathlib
import Definitions.hex_61.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_AllPositions
import Definitions.hex_d2.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IteratedDepthOneLevelCharacterClosedForm
import Definitions.hex_6e.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SymLevelChainTestFunctionAddRow
import Theorems.hex_7a.hex_7e.Thm_GlobalTheory_StepData_IntM_add
import Theorems.hex_a0.hex_f6.Thm_GlobalTheory_StepData_IntM_neg
import Theorems.hex_98.hex_37.Thm_GlobalTheory_StepData_MaxM_neg
import Theorems.hex_cc.hex_71.Thm_GlobalTheory_StepData_exists_mem_KO_of_mul
import Theorems.hex_df.hex_d2.Thm_GlobalTheory_StepData_intM_one
import Theorems.hex_a9.hex_19.Thm_GlobalTheory_StepData_mem_KO
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain
open GlobalTheory GlobalTheory.SymChain GlobalTheory.SymChain.RowShift
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
theorem solution {n : Type} [Fintype n] [DecidableEq n] {g : GL n k} (hg : g ∈ KO k n) (a : n) (w : n → k)
    (hw : ∀ s, w s ∈ 𝒪[k]) (h : valuation k ((w ᵥ* (g⁻¹).val) a) < 1) :
    ∃ g' ∈ KO k n, g'.val = g.val + vecMulVec (Pi.single a 1) w ∧
      ∀ μ : kˣ →* ℂˣ, IsTame μ → μ (Matrix.GeneralLinearGroup.det g') = μ (Matrix.GeneralLinearGroup.det g) := by
  obtain ⟨h1, h2⟩ := mem_KO.1 hg
  have hE : ∀ w : n → k, (∀ s, w s ∈ 𝒪[k]) → IntM (vecMulVec (Pi.single a (1 : k)) w) := fun w hw i j => by
    rw [vecMulVec_apply, Pi.single_apply]
    split_ifs
    · simpa using hw j
    · simp
  set f := w ᵥ* (g⁻¹).val with hf
  have hfi : ∀ s, f s ∈ 𝒪[k] := fun s => sum_mem fun i _ => mul_mem (hw i) (h2 i s)
  set F : Matrix n n k := vecMulVec (Pi.single a 1) f with hF
  have hFF : MaxM (F * F) := fun i j => by
    rw [hF, vecMulVec_mul_vecMulVec, vecMulVec_apply, dotProduct_single, mul_one, Pi.smul_apply, smul_eq_mul,
      Pi.single_apply]
    split_ifs
    · rw [one_mul, map_mul]
      exact mul_lt_one_of_nonneg_of_lt_one_left zero_le h (hfi j)
    · simp
  obtain ⟨u, hu, eu⟩ := exists_mem_KO_of_mul (A := 1 + F) (A' := 1 + -F) (intM_one.add (hE f hfi))
    (intM_one.add (hE f hfi).neg) (by
      have : (1 + F) * (1 + -F) - 1 = -(F * F) := by noncomm_ring
      rw [this]; exact hFF.neg)
  refine ⟨u * g, mul_mem hu hg, ?_, fun μ hμ => ?_⟩
  · rw [Units.val_mul, eu, Matrix.add_mul, Matrix.one_mul, hF, vecMulVec_mul, hf, vecMul_vecMul, Units.inv_mul,
      vecMul_one]
  · rw [map_mul, map_mul, hμ (Matrix.GeneralLinearGroup.det u), one_mul]
    rw [Matrix.GeneralLinearGroup.val_det_apply, eu, hF, vecMulVec_eq Unit,
      det_one_add_replicateCol_mul_replicateRow, dotProduct_single, mul_one, add_sub_cancel_left]
    exact h
