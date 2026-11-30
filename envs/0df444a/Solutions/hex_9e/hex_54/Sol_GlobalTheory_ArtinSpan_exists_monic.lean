-- Prove2me | solution 1 for GlobalTheory.ArtinSpan.exists_monic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T10:33:56.267738+00:00
-- url     : https://prove2.me/submissions/92c847ca-11f5-4e3b-9720-44790470f852

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_a8.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialReductionModElementary

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.ArtinSpan
open Polynomial
variable {R Q : Type*} [CommRing R] [CommRing Q] [Algebra R Q] {N : ℕ}
namespace GlobalTheory.ArtinSpan
theorem _root_.solution (x : Fin N → Q) (hx : ∏ l, (X - C (x l)) = (X : Q[X]) ^ N) (j : Fin N) :
    ∃ g : (Algebra.adjoin R (x '' {l | (j : ℕ) + 1 ≤ (l : ℕ)}))[X],
      g.Monic ∧ g.natDegree ≤ (j : ℕ) + 1 ∧ aeval (x j) g = 0 := by
  classical
  set A := Algebra.adjoin R (x '' {l | (j : ℕ) + 1 ≤ (l : ℕ)}) with hA
  let y : Fin N → A := fun l => if h : (j : ℕ) + 1 ≤ (l : ℕ) then
    ⟨x l, Algebra.subset_adjoin ⟨l, h, rfl⟩⟩ else 0
  let q : A[X] := ∏ l ∈ Finset.Ioi j, (X - C (y l))
  have hq : q.Monic := monic_prod_of_monic _ _ fun l _ => monic_X_sub_C _
  have hqm : q.map (algebraMap A Q) = ∏ l ∈ Finset.Ioi j, (X - C (x l)) := by
    simp only [q, Polynomial.map_prod]
    refine Finset.prod_congr rfl fun l hl => ?_
    have h : (j : ℕ) + 1 ≤ (l : ℕ) := Finset.mem_Ioi.1 hl
    have h' : j < l := Finset.mem_Ioi.1 hl
    simp [y, h']
  have hsplit : (∏ l ∈ Finset.Ioi j, (X - C (x l))) * ∏ l ∈ Finset.Iic j, (X - C (x l))
      = (X : Q[X]) ^ N := by
    rw [← hx, ← Finset.prod_union]
    · congr 1
      ext l
      simp [lt_or_ge]
    · rw [Finset.disjoint_left]
      intro l h1 h2
      exact absurd (Finset.mem_Iic.1 h2) (not_le.2 (Finset.mem_Ioi.1 h1))
  have hg : (X ^ N /ₘ q).map (algebraMap A Q) = ∏ l ∈ Finset.Iic j, (X - C (x l)) := by
    rw [map_divByMonic _ hq, Polynomial.map_pow, map_X, ← hsplit, hqm,
      mul_divByMonic_cancel_left]
    exact monic_prod_of_monic _ _ fun l _ => monic_X_sub_C _
  have hinj : Function.Injective (algebraMap A Q) := Subtype.val_injective
  refine ⟨X ^ N /ₘ q, ?_, ?_, ?_⟩
  · apply monic_of_injective hinj
    rw [hg]
    exact monic_prod_of_monic _ _ fun l _ => monic_X_sub_C _
  · rw [← natDegree_map_eq_of_injective hinj, hg]
    refine (natDegree_prod_le _ _).trans ?_
    refine (Finset.sum_le_sum fun l _ => natDegree_X_sub_C_le (x l)).trans ?_
    simp
  · rw [aeval_def, ← eval_map, hg, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_Iic.2 le_rfl) (by simp)
end GlobalTheory.ArtinSpan
