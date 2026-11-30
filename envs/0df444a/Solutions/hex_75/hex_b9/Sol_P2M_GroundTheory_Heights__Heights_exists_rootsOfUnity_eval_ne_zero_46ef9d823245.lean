-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_exists_rootsOfUnity_eval_ne_zero_46ef9d823245
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T22:12:37.005844+00:00
-- url     : https://prove2.me/submissions/75b795b9-713c-4762-82ea-f4733696d9d6

import Mathlib
import Definitions.hex_19.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_DenseLift

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial
namespace GroundTheory.Heights₂.Heights
theorem _root_.solution {s : ℕ} {c : MvPolynomial (Fin s) ℚ} (hc : c ≠ 0) :
    ∃ (N : ℕ) (y : Fin s → AlgebraicClosure ℚ), 0 < N ∧ (∀ j, y j ^ N = 1) ∧ aeval y c ≠ 0 := by
  classical
  set N := c.totalDegree + 1 with hN
  have hNpos : 0 < N := Nat.succ_pos _
  have : NeZero ((N : ℕ) : ℚ) := ⟨by exact_mod_cast hNpos.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure ℚ) N
  set S := Polynomial.nthRootsFinset N (1 : AlgebraicClosure ℚ)
  have hS : S.card = N := hζ.card_nthRootsFinset
  set c' := MvPolynomial.map (algebraMap ℚ (AlgebraicClosure ℚ)) c
  have hc' : c' ≠ 0 := by
    intro h
    apply hc
    exact MvPolynomial.map_injective _ (algebraMap ℚ (AlgebraicClosure ℚ)).injective
      (h.trans (map_zero _).symm)
  by_contra hcon
  push Not at hcon
  apply hc'
  refine MvPolynomial.eq_zero_of_eval_zero_at_prod_finset c' (fun _ ↦ S) (fun i ↦ ?_) ?_
  · rw [hS]
    calc c'.degreeOf i = c.degreeOf i := by
          simp only [c', MvPolynomial.degreeOf_def,
            MvPolynomial.degrees_map_of_injective _ (algebraMap ℚ (AlgebraicClosure ℚ)).injective]
      _ ≤ c.totalDegree := MvPolynomial.degreeOf_le_totalDegree c i
      _ < N := Nat.lt_succ_self _
  · intro x hx
    have hx' : ∀ j, x j ^ N = 1 := fun j ↦ (Polynomial.mem_nthRootsFinset hNpos 1).mp (hx j)
    have := hcon N x hNpos hx'
    rw [MvPolynomial.eval_map]
    rw [MvPolynomial.aeval_def] at this
    exact this
end GroundTheory.Heights₂.Heights
