-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.paPD_monomial
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T18:04:57.359712+00:00
-- url     : https://prove2.me/submissions/ce6468ba-8b91-4b0d-85ac-1cebddc3c841

import Definitions.hex_ad.hex_9c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_CardSupportLeAndSumTwoPowLe
import Definitions.hex_d7.hex_66.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GCauchyStatement
import Definitions.hex_37.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GaussianTailBound
import Definitions.hex_f3.hex_c6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_IntegrableNormPowMulExpNegMulNormSq
import Definitions.hex_b7.hex_e9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_PropAA
import Mathlib.Tactic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open MeasureTheory Complex
noncomputable section
variable {ι : Type} [Fintype ι]
open Classical

lemma pdm : ∀ (n : ℕ) (m : Fin n → ι) (β : ι →₀ ℕ) (a : ℂ),
    MvPolynomial.constantCoeff (paPD n m (MvPolynomial.monomial β a)) =
      if Finsupp.toMultiset β = (List.ofFn m : Multiset ι) then a * paFact β else 0 := by
  classical
  intro n
  induction n with
  | zero =>
    intro m β a
    simp only [paPD, List.ofFn_zero, Multiset.coe_nil, MvPolynomial.constantCoeff_monomial]
    by_cases h : β = 0
    · subst h; simp [paFact]
    · rw [if_neg h, if_neg]
      intro h2
      apply h
      exact (Function.LeftInverse.injective Finsupp.toMultiset_toFinsupp) (by rw [h2, map_zero])
  | succ n ih =>
    intro m β a
    simp only [paPD, MvPolynomial.pderiv_monomial]
    rw [ih]
    set i := m (Fin.last n) with hi
    have hof : (List.ofFn m : Multiset ι) = (List.ofFn (Fin.init m) : Multiset ι) + {i} := by
      rw [List.ofFn_succ', List.concat_eq_append, ← Multiset.coe_add]; rfl
    by_cases h0 : β i = 0
    · rw [if_neg (c := Finsupp.toMultiset β = _)]
      · simp [h0]
      · intro h
        have : i ∈ Finsupp.toMultiset β := by rw [h, hof]; simp
        rw [Finsupp.mem_toMultiset, Finsupp.mem_support_iff] at this
        exact this h0
    · have hb : β = (β - Finsupp.single i 1) + Finsupp.single i 1 := by
        ext j
        by_cases hj : j = i
        · subst hj; simp; omega
        · simp [hj]
      have htm : Finsupp.toMultiset β = Finsupp.toMultiset (β - Finsupp.single i 1) + {i} := by
        conv_lhs => rw [hb]
        rw [map_add, Finsupp.toMultiset_single, one_smul]
      have hiff : (Finsupp.toMultiset β = (List.ofFn m : Multiset ι)) ↔ Finsupp.toMultiset (β - Finsupp.single i 1) = (List.ofFn (Fin.init m) : Multiset ι) := by
        rw [htm, hof]; exact add_left_inj _
      have hf : paFact β = β i * paFact (β - Finsupp.single i 1) := by
        unfold paFact
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), ← Finset.mul_prod_erase Finset.univ (fun j => ((β - Finsupp.single i 1 : ι →₀ ℕ) j).factorial) (Finset.mem_univ i), ← mul_assoc]
        congr 1
        · have : (β - Finsupp.single i 1 : ι →₀ ℕ) i = β i - 1 := by simp
          rw [this]; exact (Nat.mul_factorial_pred h0).symm
        · refine Finset.prod_congr rfl fun j hj => ?_
          have hj' := (Finset.mem_erase.mp hj).1
          simp [hj']
      by_cases h : Finsupp.toMultiset β = (List.ofFn m : Multiset ι)
      · rw [if_pos h, if_pos (hiff.mp h), hf]; push_cast; ring
      · rw [if_neg h, if_neg (mt hiff.mpr h)]

theorem _root_.solution (n : ℕ) : ∀ (m : Fin n → ι) (β : ι →₀ ℕ) (a : ℂ),
    MvPolynomial.constantCoeff (paPD n m (MvPolynomial.monomial β a)) =
      if Finsupp.toMultiset β = (List.ofFn m : Multiset ι) then a * paFact β else 0  := by
  exact pdm n
