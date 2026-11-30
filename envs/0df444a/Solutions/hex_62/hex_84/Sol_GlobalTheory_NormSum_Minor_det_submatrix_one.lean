-- Prove2me | solution 1 for GlobalTheory.NormSum.Minor.det_submatrix_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T03:05:36.745+00:00
-- url     : https://prove2.me/submissions/be3c6cb8-8833-40b7-8986-e154ab3ee303

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_3c.hex_71.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CardToMultisetEqDegree
import Definitions.hex_7d.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_DifferentiablePolyDeriv
import Definitions.hex_7c.hex_61.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_MulConjTransposeEqOneOfOrthonormal
import Definitions.hex_62.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ApplyAtOriginMinorProductLinear
import Theorems.hex_f4.hex_72.Thm_GlobalTheory_NormSum_Minor_toIncr_bijective
import Theorems.hex_a8.hex_3e.Thm_GlobalTheory_range_subsetEnum
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
open GlobalTheory GlobalTheory.NormSum GlobalTheory.NormSum.Minor
open ReciprocityTheory.ChartRestriction.G Matrix
namespace GlobalTheory.NormSum.Minor
theorem _root_.solution {a d : ℕ} (s s' : Incr a d) :
    ((1 : Matrix (Fin d) (Fin d) ℂ).submatrix s.1 s'.1).det = if s = s' then 1 else 0 := by
  obtain ⟨I, rfl⟩ := toIncr_bijective.2 s
  obtain ⟨J, rfl⟩ := toIncr_bijective.2 s'
  split_ifs with h
  · rw [← h, submatrix_one _ (toIncr I).2.injective, det_one]
  · have h' : I ≠ J := fun e => h (by rw [e])
    obtain ⟨x, hxI, hxJ⟩ := (Set.powersetCard.exists_mem_notMem_iff_ne I J).mp h'
    have h1 : x ∈ Set.range (GlobalTheory.subsetEnum I) := by rw [GlobalTheory.range_subsetEnum]; exact hxI
    have h2 : x ∉ Set.range (GlobalTheory.subsetEnum J) := by rw [GlobalTheory.range_subsetEnum]; exact hxJ
    obtain ⟨i, rfl⟩ := h1
    exact det_eq_zero_of_row_eq_zero i fun j => one_apply_ne fun e => h2 ⟨j, e.symm⟩
end GlobalTheory.NormSum.Minor
