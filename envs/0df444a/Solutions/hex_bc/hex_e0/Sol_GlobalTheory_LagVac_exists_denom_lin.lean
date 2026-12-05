-- Prove2me | solution 1 for GlobalTheory.LagVac.exists_denom_lin
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:06:59.158115+00:00
-- url     : https://prove2.me/submissions/3783252d-1c60-432f-a837-72abbf569adc

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_0d.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SchwartzBruhatMatrixTranslationModulationIrreduc
import Definitions.hex_1e.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSchroedingerEigenvectorCompactCocycle
import Definitions.hex_9c.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchroedingerOperatorHeisenbergPreservesSchwartzBStatement
import Definitions.hex_2e.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsVacuumTransverseLagrangianLocalField
import Theorems.hex_89.hex_09.Thm_GlobalTheory_LagVac_exists_denom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix
open GlobalTheory GlobalTheory.LagVac
open GlobalTheory.WeilM GlobalTheory.VacLoc
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
theorem solution {ι Y Y' : Type} [Fintype ι] [Fintype Y] [Fintype Y'] (l : ι → Matrix Y Y' k →+ k)
    (hl : ∀ i (c : k) u, l i (c • u) = c * l i u) :
    ∃ N : ℕ, 0 < N ∧ ∀ i (u : Matrix Y Y' k), (∀ r q, u r q ∈ 𝒪[k]) → (N : k) * l i u ∈ 𝒪[k] := by
  classical
  obtain ⟨N, hN, h⟩ := exists_denom (fun t : ι × Y × Y' => l t.1 (Matrix.single t.2.1 t.2.2 1))
  refine ⟨N, hN, fun i u hu => ?_⟩
  rw [Matrix.matrix_eq_sum_single u, map_sum, Finset.mul_sum]
  refine Subring.sum_mem _ fun r _ => ?_
  rw [map_sum, Finset.mul_sum]
  refine Subring.sum_mem _ fun q _ => ?_
  rw [show Matrix.single r q (u r q) = u r q • Matrix.single r q (1 : k) by simp, hl, mul_left_comm]
  exact mul_mem (hu r q) (h (i, r, q))
