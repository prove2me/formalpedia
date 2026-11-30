-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SatPow.latK_mulVec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T23:59:59.120137+00:00
-- url     : https://prove2.me/submissions/db17f416-4a89-4cc1-a048-1c44c626d6da

import Mathlib
import Definitions.hex_6f.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_UnitaryExtremality_SatPowNonvan
import Definitions.hex_c5.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsStrictDom
import Definitions.hex_42.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemIwUIff
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep Formalism.UG GlobalTheory.LFun PositivityTheory.SphericalProduct
open scoped Pointwise
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SatPow
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {σ : L →+* L} {n : ℕ}
namespace GlobalTheory.CompanionTheory.SatPow
theorem _root_.solution {M : Matrix (Fin n) (Fin n) L} (h1 : ∀ i j, Valued.v (M i j) ≤ 1)
    (h2 : ∀ i j, j < i → Valued.v (M i j) < 1) (k : ℕ) {x : Fin n → L} (hx : x ∈ latK L n k) :
    M.mulVec x ∈ latK L n k := by
  have hx1 : ∀ j, Valued.v (x j) ≤ 1 := fun j => by
    have := hx j
    split_ifs at this with h
    · exact this
    · exact this.le
  intro i
  show if i.val < k then Valued.v ((M.mulVec x) i) ≤ 1 else Valued.v ((M.mulVec x) i) < 1
  have e : (M.mulVec x) i = ∑ j, M i j * x j := rfl
  rw [e]
  split_ifs with hik
  · refine Valuation.map_sum_le _ fun j _ => ?_
    rw [map_mul]
    exact (mul_le_of_le_one_right' (hx1 j)).trans (h1 i j)
  · refine Valuation.map_sum_lt _ one_ne_zero fun j _ => ?_
    rw [map_mul]
    by_cases hjk : j.val < k
    · have hji : j < i := by
        rw [Fin.lt_def]; omega
      exact (mul_le_of_le_one_right' (hx1 j)).trans_lt (h2 i j hji)
    · have := hx j
      rw [if_neg hjk] at this
      exact (mul_le_of_le_one_left' (h1 i j)).trans_lt this
end GlobalTheory.CompanionTheory.SatPow
