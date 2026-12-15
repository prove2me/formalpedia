-- Prove2me | solution 1 for HodgeComputer.CycleQ2.gradedLinear_implies_q_character_one_and_degree_ten
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-15T20:02:02.665028+00:00
-- url     : https://prove2.me/submissions/be19a263-7c42-4f17-a5ad-c528b4a2d65d

import Definitions.hex_ae.hex_65.Def_HodgeComputerCycleQ2
import Definitions.hex_90.hex_da.Def_HodgeComputerNormalChart
import Definitions.hex_06.hex_fd.Def_HodgeComputerCycleQ2SparseSource
import Definitions.hex_52.hex_04.Def_HodgeComputerCycleQ2ChartDivergence
import Definitions.hex_84.hex_5c.Def_HodgeComputerCycleQ2GradedLinear
import Definitions.hex_b2.hex_73.Def_HodgeComputerCycleQ2Character
import Definitions.hex_b1.hex_49.Def_HodgeComputerCycleQ2NumeratorCharacter

set_option autoImplicit false
set_option allowUnsafeReducibility true
attribute [reducible] HodgeComputer.CycleQ2.n

noncomputable section
open HodgeComputer HodgeComputer.CycleQ2 MvPolynomial

/-!
# L7 - the redundancy of the `Q`-conditions.

If the graded-linear equation `(C)` holds, and `S` and `W` carry the required
degrees and sixth-root characters, then `Q` automatically has character `1` and is
homogeneous of degree `10`.  The two conditions on `Q` are therefore *redundant*:
they are consequences of the equation, not extra hypotheses.

Two filtrations are used.  The **character filtration** (the sixth-root weight,
modulo `6`) is handled by `IsWeightedHomogeneous` over `ZMod 6`; the **degree
filtration** (total degree) is handled by the same machinery over `ℤ`, so that the
cancellation step `comp_mul_left` - which needs a group, not a mere monoid - applies
unchanged.
-/

namespace P2M_L7

/-! ## 1. Weighted-homogeneous toolkit (as accepted in the character-lift proof) -/

section General

variable {σ : Type*} {M : Type*} [AddCommGroup M]

lemma wh_mul {w : σ → M} {φ ψ : MvPolynomial σ ℂ} {a b c : M}
    (h1 : IsWeightedHomogeneous w φ a) (h2 : IsWeightedHomogeneous w ψ b) (h : a + b = c) :
    IsWeightedHomogeneous w (φ * ψ) c := h ▸ h1.mul h2

lemma wh_add {w : σ → M} {φ ψ : MvPolynomial σ ℂ} {a : M}
    (h1 : IsWeightedHomogeneous w φ a) (h2 : IsWeightedHomogeneous w ψ a) :
    IsWeightedHomogeneous w (φ + ψ) a := h1.add h2

lemma wh_sub {w : σ → M} {φ ψ : MvPolynomial σ ℂ} {a : M}
    (h1 : IsWeightedHomogeneous w φ a) (h2 : IsWeightedHomogeneous w ψ a) :
    IsWeightedHomogeneous w (φ - ψ) a := h1.sub h2

lemma wh_pow {w : σ → M} {φ : MvPolynomial σ ℂ} {a c : M} {k : ℕ}
    (h1 : IsWeightedHomogeneous w φ a) (h : k • a = c) :
    IsWeightedHomogeneous w (φ ^ k) c := h ▸ h1.pow k

lemma wh_X {w : σ → M} {i : σ} {c : M} (h : w i = c) :
    IsWeightedHomogeneous w (X i : MvPolynomial σ ℂ) c := h ▸ isWeightedHomogeneous_X ℂ w i

lemma wh_C {w : σ → M} {r : ℂ} {c : M} (h : 0 = c) :
    IsWeightedHomogeneous w (C r : MvPolynomial σ ℂ) c := h ▸ isWeightedHomogeneous_C w r

lemma wh_pderiv {w : σ → M} {i : σ} {φ : MvPolynomial σ ℂ} {a c : M}
    (h1 : IsWeightedHomogeneous w φ a) (h : a - w i = c) :
    IsWeightedHomogeneous w (pderiv i φ) c := by
  subst h
  intro m hm
  rw [coeff_pderiv] at hm
  have hm' : coeff (m + Finsupp.single i 1) φ ≠ 0 := left_ne_zero_of_mul hm
  have := h1 hm'
  rw [map_add, Finsupp.weight_single, one_smul] at this
  rw [← this]; abel

/-- The weighted-homogeneous component of a product, when one factor is weighted
homogeneous: the component of degree `c` is the factor times the component of
degree `c - a`. -/
lemma comp_mul_left (w : σ → M) {a : M} {A : MvPolynomial σ ℂ}
    (hA : IsWeightedHomogeneous w A a) (c : M) (p : MvPolynomial σ ℂ) :
    weightedHomogeneousComponent w c (A * p) = A * weightedHomogeneousComponent w (c - a) p := by
  classical
  ext m
  rw [coeff_weightedHomogeneousComponent, coeff_mul, coeff_mul]
  split_ifs with h
  · apply Finset.sum_congr rfl
    rintro ⟨u, v⟩ huv
    rw [Finset.mem_antidiagonal] at huv
    rw [coeff_weightedHomogeneousComponent]
    by_cases hu : coeff u A = 0
    · simp [hu]
    · have hwu := hA hu
      have hv : Finsupp.weight w v = c - a := by
        rw [← huv, map_add, hwu] at h
        rw [← h]; abel
      simp [hv]
  · symm
    apply Finset.sum_eq_zero
    rintro ⟨u, v⟩ huv
    rw [Finset.mem_antidiagonal] at huv
    rw [coeff_weightedHomogeneousComponent]
    by_cases hu : coeff u A = 0
    · simp [hu]
    · have hwu := hA hu
      have hv : ¬ Finsupp.weight w v = c - a := by
        intro hv
        apply h
        rw [← huv, map_add, hwu, hv]; abel
      simp [hv]

end General

/-! ## 2. The two filtrations and the two bridges to the platform's predicates -/

/-- The mod-6 character weight. -/
def wt : Fin 6 → ZMod 6 := fun i => (sixthRootWeight i : ZMod 6)

/-- The total-degree weight, valued in `ℤ`: the total degree of a monomial is then
a genuine integer, so that the group-valued toolkit applies. -/
def degw : Fin 6 → ℤ := fun _ => 1

lemma weight_wt (d : Fin 6 →₀ ℕ) :
    Finsupp.weight (M := ZMod 6) (R := ℕ) wt d
      = (Finsupp.weight (M := ℕ) (R := ℕ) sixthRootWeight d : ZMod 6) := by
  rw [Finsupp.weight_eq_sum, Finsupp.weight_eq_sum]
  simp [wt, Nat.cast_sum, nsmul_eq_mul]

lemma weight_degw (d : Fin 6 →₀ ℕ) :
    Finsupp.weight (M := ℤ) (R := ℕ) degw d
      = (Finsupp.weight (M := ℕ) (R := ℕ) (fun _ => (1 : ℕ)) d : ℤ) := by
  rw [Finsupp.weight_eq_sum, Finsupp.weight_eq_sum]
  simp [degw, Nat.cast_sum]

lemma isCharacter_of_wh {χ : ZMod 6} {φ : AmbientPoly 5}
    (h : IsWeightedHomogeneous wt φ χ) : IsCharacter χ φ := by
  intro dd hd
  rw [← h hd]
  rw [Finsupp.weight_eq_sum, Finsupp.weight_eq_sum]
  simp [wt, Nat.cast_sum, nsmul_eq_mul]

lemma isCharacter_iff_wh {χ : ZMod 6} {φ : AmbientPoly 5} :
    IsCharacter χ φ ↔ IsWeightedHomogeneous wt φ χ := by
  constructor
  · intro h d hd
    rw [weight_wt]
    exact h hd
  · exact isCharacter_of_wh

lemma isHomogeneous_iff_degw {φ : AmbientPoly 5} {n : ℕ} :
    φ.IsHomogeneous n ↔ IsWeightedHomogeneous degw φ (n : ℤ) := by
  have hiff : φ.IsHomogeneous n ↔ IsWeightedHomogeneous (fun _ => (1 : ℕ)) φ n := Iff.rfl
  rw [hiff]
  constructor
  · intro h d hd
    have hn := h hd
    rw [weight_degw]
    exact_mod_cast hn
  · intro h d hd
    have hn := h hd
    rw [weight_degw] at hn
    exact_mod_cast hn

lemma numChar_eq (j : Fin 5) : numeratorCharacter j = 5 + wt j.succ := by
  simp [numeratorCharacter, wt]

/-! ## 3. The three fixed polynomials, in both filtrations -/

lemma hF : IsWeightedHomogeneous wt (F : AmbientPoly 5) 0 := by
  unfold F
  repeat (first
    | (apply wh_pow)
    | (apply wh_sub)
    | (apply wh_add)
    | (apply wh_mul)
    | (apply wh_X)
    | (apply wh_C)
    | rfl
    | decide)

lemma hN : IsWeightedHomogeneous wt (NormalChart.normal (F : AmbientPoly 5)) 4 := by
  unfold NormalChart.normal
  exact wh_pderiv hF (by decide)

lemma hsrc : IsWeightedHomogeneous wt (sparseSource : AmbientPoly 5) 1 := by
  unfold sparseSource
  repeat (first
    | (apply wh_pow)
    | (apply wh_sub)
    | (apply wh_add)
    | (apply wh_mul)
    | (apply wh_X)
    | (apply wh_C)
    | rfl
    | decide)

lemma dF : IsWeightedHomogeneous degw (F : AmbientPoly 5) 6 := by
  unfold F
  repeat (first
    | (apply wh_pow)
    | (apply wh_sub)
    | (apply wh_add)
    | (apply wh_mul)
    | (apply wh_X)
    | (apply wh_C)
    | rfl
    | decide)

lemma dN : IsWeightedHomogeneous degw (NormalChart.normal (F : AmbientPoly 5)) 5 := by
  unfold NormalChart.normal
  exact wh_pderiv dF (by decide)

lemma dsrc : IsWeightedHomogeneous degw (sparseSource : AmbientPoly 5) 16 := by
  unfold sparseSource
  repeat (first
    | (apply wh_pow)
    | (apply wh_sub)
    | (apply wh_add)
    | (apply wh_mul)
    | (apply wh_X)
    | (apply wh_C)
    | rfl
    | decide)

lemma F_ne_zero : (F : AmbientPoly 5) ≠ 0 := by
  intro h
  have h1 : MvPolynomial.eval (fun _ => (1 : ℂ)) (F : AmbientPoly 5) = (0 : ℂ) := by
    rw [h]; simp
  have h2 : MvPolynomial.eval (fun _ => (1 : ℂ)) (F : AmbientPoly 5) ≠ (0 : ℂ) := by
    unfold F
    simp [MvPolynomial.eval_add, MvPolynomial.eval_mul, MvPolynomial.eval_pow,
      MvPolynomial.eval_C, MvPolynomial.eval_X]
    norm_num
  exact absurd h1 h2

/-! ## 4. The chart-divergence summand -/

noncomputable def summand (S5 : AmbientPoly 5) (W5 : Fin 5 → AmbientPoly 5) (j : Fin 5) : AmbientPoly 5 :=
  NormalChart.normal (F : AmbientPoly 5) ^ 2 * S5 * pderiv j.succ (W5 j) -
    NormalChart.normal (F : AmbientPoly 5) * S5 * pderiv j.succ (F : AmbientPoly 5) *
      pderiv (0 : Fin 6) (W5 j) +
    (pderiv j.succ (F : AmbientPoly 5) *
        (S5 * pderiv (0 : Fin 6) (NormalChart.normal (F : AmbientPoly 5)) +
          NormalChart.normal (F : AmbientPoly 5) * pderiv (0 : Fin 6) S5) -
      NormalChart.normal (F : AmbientPoly 5) *
        (S5 * pderiv j.succ (NormalChart.normal (F : AmbientPoly 5)) +
          NormalChart.normal (F : AmbientPoly 5) * pderiv j.succ S5)) * (W5 j)

lemma chartDivergence_eq (S : AmbientPoly n) (W : Fin 5 → AmbientPoly n) :
    chartDivergence S W = ∑ j : Fin 5, summand (S : AmbientPoly 5) (fun j => W j) j := by
  simp [chartDivergence, summand]

/-! ## 5. The summand in the character filtration: weight `1` -/

lemma summand_wt (S5 : AmbientPoly 5) (W5 : Fin 5 → AmbientPoly 5) (j : Fin 5)
    (hS : IsWeightedHomogeneous wt S5 0)
    (hW : ∀ k, IsWeightedHomogeneous wt (W5 k) (numeratorCharacter k)) :
    IsWeightedHomogeneous wt (summand S5 W5 j) 1 := by
  have hw0 : wt 0 = 2 := rfl
  have hN5 : IsWeightedHomogeneous wt (NormalChart.normal (F : AmbientPoly 5)) 4 := hN
  have hF5 : IsWeightedHomogeneous wt (F : AmbientPoly 5) 0 := hF
  have hN2 : IsWeightedHomogeneous wt (NormalChart.normal (F : AmbientPoly 5) ^ 2) 8 :=
    wh_pow hN5 rfl
  have hpF : IsWeightedHomogeneous wt (pderiv j.succ (F : AmbientPoly 5)) (0 - wt j.succ) :=
    wh_pderiv hF5 rfl
  have hpN0 : IsWeightedHomogeneous wt
      (pderiv (0 : Fin 6) (NormalChart.normal (F : AmbientPoly 5))) 2 := by
    refine wh_pderiv hN5 ?_
    rw [hw0]; decide
  have hpNj : IsWeightedHomogeneous wt
      (pderiv j.succ (NormalChart.normal (F : AmbientPoly 5))) (4 - wt j.succ) :=
    wh_pderiv hN5 rfl
  have hpS0 : IsWeightedHomogeneous wt (pderiv (0 : Fin 6) S5) 4 := by
    refine wh_pderiv hS ?_
    rw [hw0]; decide
  have hpSj : IsWeightedHomogeneous wt (pderiv j.succ S5) (0 - wt j.succ) :=
    wh_pderiv hS rfl
  have hpWj : IsWeightedHomogeneous wt (pderiv j.succ (W5 j)) 5 := by
    refine wh_pderiv (hW j) ?_
    rw [numChar_eq]
    generalize wt j.succ = x
    revert x
    decide
  have hpW0 : IsWeightedHomogeneous wt (pderiv (0 : Fin 6) (W5 j)) (3 + wt j.succ) := by
    refine wh_pderiv (hW j) ?_
    rw [numChar_eq, hw0]
    generalize wt j.succ = x
    revert x
    decide
  have hIn1 : IsWeightedHomogeneous wt
      (S5 * pderiv (0 : Fin 6) (NormalChart.normal (F : AmbientPoly 5)) +
        NormalChart.normal (F : AmbientPoly 5) * pderiv (0 : Fin 6) S5) 2 := by
    refine wh_add (wh_mul hS hpN0 ?_) (wh_mul hN5 hpS0 ?_)
    all_goals decide
  have hIn2 : IsWeightedHomogeneous wt
      (S5 * pderiv j.succ (NormalChart.normal (F : AmbientPoly 5)) +
        NormalChart.normal (F : AmbientPoly 5) * pderiv j.succ S5) (4 - wt j.succ) := by
    refine wh_add (wh_mul hS hpNj ?_) (wh_mul hN5 hpSj ?_)
    all_goals (generalize wt j.succ = x; revert x; decide)
  have hA : IsWeightedHomogeneous wt
      (pderiv j.succ (F : AmbientPoly 5) *
          (S5 * pderiv (0 : Fin 6) (NormalChart.normal (F : AmbientPoly 5)) +
            NormalChart.normal (F : AmbientPoly 5) * pderiv (0 : Fin 6) S5)) (2 - wt j.succ) := by
    refine wh_mul hpF hIn1 ?_
    generalize wt j.succ = x; revert x; decide
  have hB : IsWeightedHomogeneous wt
      (NormalChart.normal (F : AmbientPoly 5) *
          (S5 * pderiv j.succ (NormalChart.normal (F : AmbientPoly 5)) +
            NormalChart.normal (F : AmbientPoly 5) * pderiv j.succ S5)) (2 - wt j.succ) := by
    refine wh_mul hN5 hIn2 ?_
    generalize wt j.succ = x; revert x; decide
  have hAB : IsWeightedHomogeneous wt
      (pderiv j.succ (F : AmbientPoly 5) *
          (S5 * pderiv (0 : Fin 6) (NormalChart.normal (F : AmbientPoly 5)) +
            NormalChart.normal (F : AmbientPoly 5) * pderiv (0 : Fin 6) S5) -
        NormalChart.normal (F : AmbientPoly 5) *
          (S5 * pderiv j.succ (NormalChart.normal (F : AmbientPoly 5)) +
            NormalChart.normal (F : AmbientPoly 5) * pderiv j.succ S5)) (2 - wt j.succ) := by
    exact wh_sub hA hB
  have hP4 : IsWeightedHomogeneous wt
      ((pderiv j.succ (F : AmbientPoly 5) *
          (S5 * pderiv (0 : Fin 6) (NormalChart.normal (F : AmbientPoly 5)) +
            NormalChart.normal (F : AmbientPoly 5) * pderiv (0 : Fin 6) S5) -
        NormalChart.normal (F : AmbientPoly 5) *
          (S5 * pderiv j.succ (NormalChart.normal (F : AmbientPoly 5)) +
            NormalChart.normal (F : AmbientPoly 5) * pderiv j.succ S5)) * (W5 j)) 1 := by
    refine wh_mul hAB (hW j) ?_
    rw [numChar_eq]
    generalize wt j.succ = x; revert x; decide
  have hP1a : IsWeightedHomogeneous wt
      (NormalChart.normal (F : AmbientPoly 5) ^ 2 * S5) 8 := by
    refine wh_mul hN2 hS ?_
    decide
  have hP1 : IsWeightedHomogeneous wt
      (NormalChart.normal (F : AmbientPoly 5) ^ 2 * S5 * pderiv j.succ (W5 j)) 1 := by
    refine wh_mul hP1a hpWj ?_
    decide
  have hP2a : IsWeightedHomogeneous wt
      (NormalChart.normal (F : AmbientPoly 5) * S5) 4 := by
    refine wh_mul hN5 hS ?_
    decide
  have hP2b : IsWeightedHomogeneous wt
      (NormalChart.normal (F : AmbientPoly 5) * S5 * pderiv j.succ (F : AmbientPoly 5)) (4 - wt j.succ) := by
    refine wh_mul hP2a hpF ?_
    generalize wt j.succ = x; revert x; decide
  have hP2 : IsWeightedHomogeneous wt
      (NormalChart.normal (F : AmbientPoly 5) * S5 * pderiv j.succ (F : AmbientPoly 5) *
        pderiv (0 : Fin 6) (W5 j)) 1 := by
    refine wh_mul hP2b hpW0 ?_
    generalize wt j.succ = x; revert x; decide
  unfold summand
  exact wh_add (wh_sub hP1 hP2) hP4

/-! ## 6. The summand in the degree filtration: degree `22` -/

lemma summand_deg (S5 : AmbientPoly 5) (W5 : Fin 5 → AmbientPoly 5) (j : Fin 5)
    (hS : IsWeightedHomogeneous degw S5 3)
    (hW : ∀ k, IsWeightedHomogeneous degw (W5 k) 10) :
    IsWeightedHomogeneous degw (summand S5 W5 j) 22 := by
  have dN5 : IsWeightedHomogeneous degw (NormalChart.normal (F : AmbientPoly 5)) 5 := dN
  have dN2 : IsWeightedHomogeneous degw (NormalChart.normal (F : AmbientPoly 5) ^ 2) 10 :=
    wh_pow dN5 rfl
  have dpF : IsWeightedHomogeneous degw (pderiv j.succ (F : AmbientPoly 5)) 5 :=
    wh_pderiv dF rfl
  have dpN0 : IsWeightedHomogeneous degw
      (pderiv (0 : Fin 6) (NormalChart.normal (F : AmbientPoly 5))) 4 :=
    wh_pderiv dN5 rfl
  have dpNj : IsWeightedHomogeneous degw
      (pderiv j.succ (NormalChart.normal (F : AmbientPoly 5))) 4 :=
    wh_pderiv dN5 rfl
  have dpS0 : IsWeightedHomogeneous degw (pderiv (0 : Fin 6) S5) 2 :=
    wh_pderiv hS rfl
  have dpSj : IsWeightedHomogeneous degw (pderiv j.succ S5) 2 :=
    wh_pderiv hS rfl
  have dpWj : IsWeightedHomogeneous degw (pderiv j.succ (W5 j)) 9 :=
    wh_pderiv (hW j) rfl
  have dpW0 : IsWeightedHomogeneous degw (pderiv (0 : Fin 6) (W5 j)) 9 :=
    wh_pderiv (hW j) rfl
  have dIn1 : IsWeightedHomogeneous degw
      (S5 * pderiv (0 : Fin 6) (NormalChart.normal (F : AmbientPoly 5)) +
        NormalChart.normal (F : AmbientPoly 5) * pderiv (0 : Fin 6) S5) 7 := by
    refine wh_add (wh_mul hS dpN0 ?_) (wh_mul dN5 dpS0 ?_)
    all_goals decide
  have dIn2 : IsWeightedHomogeneous degw
      (S5 * pderiv j.succ (NormalChart.normal (F : AmbientPoly 5)) +
        NormalChart.normal (F : AmbientPoly 5) * pderiv j.succ S5) 7 := by
    refine wh_add (wh_mul hS dpNj ?_) (wh_mul dN5 dpSj ?_)
    all_goals decide
  have dA : IsWeightedHomogeneous degw
      (pderiv j.succ (F : AmbientPoly 5) *
          (S5 * pderiv (0 : Fin 6) (NormalChart.normal (F : AmbientPoly 5)) +
            NormalChart.normal (F : AmbientPoly 5) * pderiv (0 : Fin 6) S5)) 12 := by
    refine wh_mul dpF dIn1 ?_
    decide
  have dB : IsWeightedHomogeneous degw
      (NormalChart.normal (F : AmbientPoly 5) *
          (S5 * pderiv j.succ (NormalChart.normal (F : AmbientPoly 5)) +
            NormalChart.normal (F : AmbientPoly 5) * pderiv j.succ S5)) 12 := by
    refine wh_mul dN5 dIn2 ?_
    decide
  have dAB : IsWeightedHomogeneous degw
      (pderiv j.succ (F : AmbientPoly 5) *
          (S5 * pderiv (0 : Fin 6) (NormalChart.normal (F : AmbientPoly 5)) +
            NormalChart.normal (F : AmbientPoly 5) * pderiv (0 : Fin 6) S5) -
        NormalChart.normal (F : AmbientPoly 5) *
          (S5 * pderiv j.succ (NormalChart.normal (F : AmbientPoly 5)) +
            NormalChart.normal (F : AmbientPoly 5) * pderiv j.succ S5)) 12 := by
    exact wh_sub dA dB
  have dP4 : IsWeightedHomogeneous degw
      ((pderiv j.succ (F : AmbientPoly 5) *
          (S5 * pderiv (0 : Fin 6) (NormalChart.normal (F : AmbientPoly 5)) +
            NormalChart.normal (F : AmbientPoly 5) * pderiv (0 : Fin 6) S5) -
        NormalChart.normal (F : AmbientPoly 5) *
          (S5 * pderiv j.succ (NormalChart.normal (F : AmbientPoly 5)) +
            NormalChart.normal (F : AmbientPoly 5) * pderiv j.succ S5)) * (W5 j)) 22 := by
    refine wh_mul dAB (hW j) ?_
    decide
  have dP1a : IsWeightedHomogeneous degw
      (NormalChart.normal (F : AmbientPoly 5) ^ 2 * S5) 13 := by
    refine wh_mul dN2 hS ?_
    decide
  have dP1 : IsWeightedHomogeneous degw
      (NormalChart.normal (F : AmbientPoly 5) ^ 2 * S5 * pderiv j.succ (W5 j)) 22 := by
    refine wh_mul dP1a dpWj ?_
    decide
  have dP2a : IsWeightedHomogeneous degw
      (NormalChart.normal (F : AmbientPoly 5) * S5) 8 := by
    refine wh_mul dN5 hS ?_
    decide
  have dP2b : IsWeightedHomogeneous degw
      (NormalChart.normal (F : AmbientPoly 5) * S5 * pderiv j.succ (F : AmbientPoly 5)) 13 := by
    refine wh_mul dP2a dpF ?_
    decide
  have dP2 : IsWeightedHomogeneous degw
      (NormalChart.normal (F : AmbientPoly 5) * S5 * pderiv j.succ (F : AmbientPoly 5) *
        pderiv (0 : Fin 6) (W5 j)) 22 := by
    refine wh_mul dP2b dpW0 ?_
    decide
  unfold summand
  exact wh_add (wh_sub dP1 dP2) dP4

end P2M_L7

open P2M_L7

theorem solution :
    ∀ (S : AmbientPoly n) (W : Fin 5 → AmbientPoly n) (Q : AmbientPoly n),
      S.IsHomogeneous 3 →
      IsCharacter 0 (S : AmbientPoly 5) →
      (∀ j, (W j).IsHomogeneous (3 + 7)) →
      (∀ j, IsCharacter (numeratorCharacter j) (W j : AmbientPoly 5)) →
      gradedLinear S W Q = gradedInhomogeneous S →
      IsCharacter 1 (Q : AmbientPoly 5) ∧ Q.IsHomogeneous (2 * 3 + 4) := by
  intro S W Q hSdeg hSch hWdeg hWch heq
  /- **Step 0: the equation, rearranged.**  From
      `gradedLinear S W Q = gradedInhomogeneous S` one reads
      `F^2 * Q = chartDivergence S W + S^2 * sparseSource`. -/
  have hF2Q : (F : AmbientPoly 5)^2 * (Q : AmbientPoly 5) =
      chartDivergence S W + (S : AmbientPoly 5)^2 * sparseSource := by
    have h := heq
    simp only [gradedLinear, gradedInhomogeneous] at h
    have h2 : chartDivergence S W = (F : AmbientPoly 5)^2 * (Q : AmbientPoly 5) +
        (-1 : AmbientPoly 5) * ((S : AmbientPoly 5)^2 * sparseSource) := by
      have h3 := congrArg (fun x => x + (F : AmbientPoly 5)^2 * (Q : AmbientPoly 5)) h
      rw [sub_add_cancel] at h3
      rw [add_comm] at h3
      exact h3
    have h3 : chartDivergence S W = (F : AmbientPoly 5)^2 * (Q : AmbientPoly 5) -
        (S : AmbientPoly 5)^2 * sparseSource := by
      rw [h2, neg_mul, one_mul, sub_eq_add_neg]
    rw [h3]
    abel
  /- **Step 1: the hypotheses, in the two filtrations.** -/
  have hS_wt : IsWeightedHomogeneous wt (S : AmbientPoly 5) 0 :=
    isCharacter_iff_wh.mp hSch
  have hW_wt : ∀ j, IsWeightedHomogeneous wt (W j : AmbientPoly 5) (numeratorCharacter j) := by
    intro j
    exact isCharacter_iff_wh.mp (hWch j)
  have hS_deg : IsWeightedHomogeneous degw (S : AmbientPoly 5) 3 :=
    isHomogeneous_iff_degw.mp hSdeg
  have hW_deg : ∀ j, IsWeightedHomogeneous degw (W j : AmbientPoly 5) 10 := by
    intro j
    have hj : (W j : AmbientPoly 5).IsHomogeneous (3 + 7) := hWdeg j
    exact isHomogeneous_iff_degw.mp hj
  /- **Step 2: the carrier `P = chartDivergence S W + S^2 * sparseSource`** is of
  weight `1` and of degree `22`, in the two filtrations. -/
  have hdiv_wt : IsWeightedHomogeneous wt (chartDivergence S W) 1 := by
    have h := chartDivergence_eq S W
    rw [h]
    refine IsWeightedHomogeneous.sum Finset.univ _ 1 ?_
    intro j hj
    exact summand_wt (S : AmbientPoly 5) (fun j => W j) j hS_wt hW_wt
  have hdiv_deg : IsWeightedHomogeneous degw (chartDivergence S W) 22 := by
    have h := chartDivergence_eq S W
    rw [h]
    refine IsWeightedHomogeneous.sum Finset.univ _ 22 ?_
    intro j hj
    exact summand_deg (S : AmbientPoly 5) (fun j => W j) j hS_deg hW_deg
  have hS2_wt : IsWeightedHomogeneous wt ((S : AmbientPoly 5)^2) 0 := wh_pow hS_wt rfl
  have hsrc_wt' : IsWeightedHomogeneous wt ((S : AmbientPoly 5)^2 * sparseSource) 1 := by
    refine wh_mul hS2_wt hsrc ?_
    decide
  have hS2_deg : IsWeightedHomogeneous degw ((S : AmbientPoly 5)^2) 6 := wh_pow hS_deg rfl
  have hsrc_deg' : IsWeightedHomogeneous degw ((S : AmbientPoly 5)^2 * sparseSource) 22 := by
    refine wh_mul hS2_deg dsrc ?_
    decide
  have hP_wt : IsWeightedHomogeneous wt
      (chartDivergence S W + (S : AmbientPoly 5)^2 * sparseSource) 1 :=
    wh_add hdiv_wt hsrc_wt'
  have hP_deg : IsWeightedHomogeneous degw
      (chartDivergence S W + (S : AmbientPoly 5)^2 * sparseSource) 22 :=
    wh_add hdiv_deg hsrc_deg'
  /- **Step 3: `F^2` is of weight `0` and of degree `12`, and is a non-zero-divisor.** -/
  have hF2_wt : IsWeightedHomogeneous wt ((F : AmbientPoly 5)^2) 0 := wh_pow hF rfl
  have hF2_deg : IsWeightedHomogeneous degw ((F : AmbientPoly 5)^2) 12 := wh_pow dF rfl
  have hF2_ne : (F : AmbientPoly 5)^2 ≠ 0 := by
    rw [show (F : AmbientPoly 5)^2 = (F : AmbientPoly 5) * (F : AmbientPoly 5) from
      pow_two (F : AmbientPoly 5)]
    exact mul_ne_zero F_ne_zero F_ne_zero
  /- **Step 4: the character of `Q`.**  The weight-`1` component of `F^2 * Q` is
  `F^2` times the weight-`1` component of `Q`; but `F^2 * Q` *is* the weight-`1`
  polynomial `P`, so the component of `Q` is `Q` itself. -/
  have hcomp_wt : weightedHomogeneousComponent wt 1 ((F : AmbientPoly 5)^2 * (Q : AmbientPoly 5)) =
      (F : AmbientPoly 5)^2 * weightedHomogeneousComponent wt 1 (Q : AmbientPoly 5) := by
    exact comp_mul_left wt hF2_wt 1 (Q : AmbientPoly 5)
  have hQ_comp : weightedHomogeneousComponent wt 1 (Q : AmbientPoly 5) = (Q : AmbientPoly 5) := by
    have h1 : (F : AmbientPoly 5)^2 * weightedHomogeneousComponent wt 1 (Q : AmbientPoly 5)
        = (F : AmbientPoly 5)^2 * (Q : AmbientPoly 5) := by
      calc (F : AmbientPoly 5)^2 * weightedHomogeneousComponent wt 1 (Q : AmbientPoly 5)
          = weightedHomogeneousComponent wt 1 ((F : AmbientPoly 5)^2 * (Q : AmbientPoly 5)) := by
            rw [hcomp_wt]
        _ = weightedHomogeneousComponent wt 1
            (chartDivergence S W + (S : AmbientPoly 5)^2 * sparseSource) := by rw [hF2Q]
        _ = chartDivergence S W + (S : AmbientPoly 5)^2 * sparseSource :=
            hP_wt.weightedHomogeneousComponent_same
        _ = (F : AmbientPoly 5)^2 * (Q : AmbientPoly 5) := by rw [hF2Q]
    exact mul_left_cancel₀ hF2_ne h1
  have hQw : IsWeightedHomogeneous wt (Q : AmbientPoly 5) 1 := by
    rw [← hQ_comp]
    exact weightedHomogeneousComponent_isWeightedHomogeneous _ _
  have hQchar : IsCharacter 1 (Q : AmbientPoly 5) := isCharacter_of_wh hQw
  /- **Step 5: the degree of `Q`.**  The same argument in the degree filtration:
  the degree-`22` component of `F^2 * Q` is `F^2` times the degree-`10` component
  of `Q`. -/
  have hcomp_deg : weightedHomogeneousComponent degw 22 ((F : AmbientPoly 5)^2 * (Q : AmbientPoly 5)) =
      (F : AmbientPoly 5)^2 * weightedHomogeneousComponent degw (22 - 12) (Q : AmbientPoly 5) :=
    comp_mul_left degw hF2_deg 22 (Q : AmbientPoly 5)
  have hQ_comp_deg : weightedHomogeneousComponent degw (22 - 12) (Q : AmbientPoly 5) =
      (Q : AmbientPoly 5) := by
    have h1 : (F : AmbientPoly 5)^2 * weightedHomogeneousComponent degw (22 - 12) (Q : AmbientPoly 5)
        = (F : AmbientPoly 5)^2 * (Q : AmbientPoly 5) := by
      calc (F : AmbientPoly 5)^2 * weightedHomogeneousComponent degw (22 - 12) (Q : AmbientPoly 5)
          = weightedHomogeneousComponent degw 22 ((F : AmbientPoly 5)^2 * (Q : AmbientPoly 5)) := by
            rw [← hcomp_deg]
        _ = weightedHomogeneousComponent degw 22
            (chartDivergence S W + (S : AmbientPoly 5)^2 * sparseSource) := by rw [hF2Q]
        _ = chartDivergence S W + (S : AmbientPoly 5)^2 * sparseSource :=
            hP_deg.weightedHomogeneousComponent_same
        _ = (F : AmbientPoly 5)^2 * (Q : AmbientPoly 5) := by rw [hF2Q]
    exact mul_left_cancel₀ hF2_ne h1
  have hQdeg : IsWeightedHomogeneous degw (Q : AmbientPoly 5) (22 - 12) := by
    rw [← hQ_comp_deg]
    exact weightedHomogeneousComponent_isWeightedHomogeneous _ _
  have hQhom : (Q : AmbientPoly 5).IsHomogeneous 10 := by
    rw [isHomogeneous_iff_degw]
    exact hQdeg
  exact ⟨hQchar, hQhom⟩
