-- Prove2me | solution 1 for GlobalTheory.FlagPoly.CoinvTop.monomial_mem_pSumIdeal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T18:42:45.397217+00:00
-- url     : https://prove2.me/submissions/b29dc69d-4ea2-4328-86ae-45c7a2a672d4

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_e1.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HighDegreeInPowerSumIdealStatement
import Definitions.hex_0d.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowerSumDecompositionHomogeneous
import Theorems.hex_04.hex_c2.Thm_GlobalTheory_FlagPoly_CoinvTop_rename_mem_pSumIdeal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
open GlobalTheory GlobalTheory.FlagPoly GlobalTheory.FlagPoly.CoinvTop
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}
namespace GlobalTheory.FlagPoly.CoinvTop
theorem _root_.solution (m : ι × Fin N →₀ ℕ) (c : ℝ) (hm : dimFl ι N < ∑ x, m x) :
    (monomial m c : Pol ι N) ∈ pSumIdeal ι N := by
  obtain ⟨τ, hτ⟩ : ∃ τ, N * (N - 1) / 2 < ∑ i, m (τ, i) := by
    by_contra hcon
    push_neg at hcon
    have : ∑ x, m x ≤ dimFl ι N := by
      rw [Fintype.sum_prod_type, dimFl]
      calc _ ≤ ∑ _τ : ι, N * (N - 1) / 2 := Finset.sum_le_sum fun τ _ => hcon τ
        _ = _ := by simp
    omega
  have hP : (∏ i : Fin N, (X i : MvPolynomial (Fin N) ℝ) ^ m (τ, i)).IsHomogeneous (∑ i, m (τ, i)) := by
    refine IsHomogeneous.prod _ _ _ fun i _ => ?_
    simpa using (isHomogeneous_X ℝ i).pow (m (τ, i))
  have h := rename_mem_pSumIdeal τ hP hτ
  simp only [map_prod, map_pow, rename_X] at h
  rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fintype.prod_prod_type,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ τ)]
  exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ h)
end GlobalTheory.FlagPoly.CoinvTop
