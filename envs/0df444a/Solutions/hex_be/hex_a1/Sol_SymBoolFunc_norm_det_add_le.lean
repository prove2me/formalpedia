-- Prove2me | solution 1 for SymBoolFunc.norm_det_add_le
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T20:48:50.673106+00:00
-- url     : https://prove2.me/submissions/ec235c3d-5675-4f2c-8a40-555804f47392

import Mathlib
import Definitions.hex_47.hex_94.Def_SymBoolFunc_Basic
import Definitions.hex_38.hex_e7.Def_SymBoolFunc_Moments
import Definitions.hex_42.hex_d2.Def_SymBoolFunc_Cube
import Definitions.hex_87.hex_21.Def_SymBoolFunc_Multilinear
import Definitions.hex_38.hex_90.Def_SymBoolFunc_Degree
import Definitions.hex_7c.hex_80.Def_SymBoolFunc_BinomialTransform
import Definitions.hex_b0.hex_d4.Def_SymBoolFunc_DegreeMoments
import Definitions.hex_8b.hex_f0.Def_SymBoolFunc_BinomialTilt
import Definitions.hex_18.hex_a6.Def_SymBoolFunc_BinomialWeights
import Definitions.hex_71.hex_b6.Def_SymBoolFunc_Coordinates
import Definitions.hex_98.hex_4c.Def_SymBoolFunc_StandingParameters
import Definitions.hex_3f.hex_7c.Def_SymBoolFunc_HankelRank
import Definitions.hex_f8.hex_27.Def_SymBoolFunc_FiniteRecurrence
import Definitions.hex_cf.hex_7a.Def_SymBoolFunc_TwoSidedRecurrence
import Definitions.hex_97.hex_af.Def_SymBoolFunc_SequencePolynomial
import Definitions.hex_34.hex_21.Def_SymBoolFunc_MinimalPolynomial
import Definitions.hex_62.hex_9b.Def_SymBoolFunc_CircleCoefficients
import Definitions.hex_f5.hex_8c.Def_SymBoolFunc_FlatWindow
import Definitions.hex_4d.hex_bd.Def_SymBoolFunc_FlatteningPolynomial
import Definitions.hex_ea.hex_38.Def_SymBoolFunc_DeterminantSize
import Definitions.hex_e5.hex_2c.Def_SymBoolFunc_AsymptoticParameters
import Definitions.hex_f9.hex_b9.Def_SymBoolFunc_CentralRationalStructure
import Definitions.hex_f8.hex_c3.Def_SymBoolFunc_CentralRecurrenceTheorem
import Definitions.hex_ca.hex_9d.Def_SymBoolFunc_AgreementInterval
import Definitions.hex_62.hex_2a.Def_SymBoolFunc_Companion
import Definitions.hex_24.hex_f3.Def_SymBoolFunc_CoefficientNorm
import Definitions.hex_ab.hex_57.Def_SymBoolFunc_ConfluentProducts
import Definitions.hex_f7.hex_3d.Def_SymBoolFunc_CyclotomicFactorization
import Definitions.hex_aa.hex_09.Def_SymBoolFunc_PadicBounds
import Definitions.hex_e6.hex_69.Def_SymBoolFunc_RecurrenceArithmetic

section

namespace Finset

theorem prod_le_prod₀ {ι R : Type*} [CommMonoidWithZero R] [PartialOrder R] [ZeroLEOneClass R]
    [PosMulMono R] {f g : ι → R} {s : Finset ι} (h0 : ∀ i ∈ s, 0 ≤ f i)
    (h1 : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
  Finset.prod_le_prod h0 h1

end Finset

end

section

namespace SymBoolFunc

open Matrix InnerProductSpace Module
open scoped InnerProductSpace ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Hadamard's inequality in the coordinates of an orthonormal basis. -/
theorem norm_orthonormalBasis_det_le [FiniteDimensional ℂ E] {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℂ E) (v : Fin d → E) :
    ‖b.toBasis.det v‖ ≤ ∏ i, ‖v i‖ := by
  have hdim : Module.finrank ℂ E = Fintype.card (Fin d) := Module.finrank_eq_card_basis b.toBasis
  let c := gramSchmidtOrthonormalBasis hdim v
  have hbc : ‖b.toBasis.det v‖ = ‖c.toBasis.det v‖ := by
    rw [b.toBasis.det.eq_smul_basis_det c.toBasis]
    simp only [AlternatingMap.smul_apply, smul_eq_mul, norm_mul,
      c.coe_toBasis, b.det_to_matrix_orthonormalBasis c, one_mul]
  rw [hbc, gramSchmidtOrthonormalBasis_det hdim v, norm_prod]
  apply Finset.prod_le_prod₀ (fun i _ ↦ norm_nonneg _)
  intro i _
  have h := norm_inner_le_norm (𝕜 := ℂ) (c i) (v i)
  simpa only [c.orthonormal.1 i, one_mul] using h

end SymBoolFunc

end

section

namespace SymBoolFunc

open Matrix Module

theorem norm_det_le_prod_column_norm {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) :
    ‖M.det‖ ≤ ∏ j, Real.sqrt (∑ i, ‖M i j‖ ^ 2) := by
  let b := EuclideanSpace.basisFun (Fin d) ℂ
  let v : Fin d → EuclideanSpace ℂ (Fin d) := fun j ↦ WithLp.toLp 2 (fun i ↦ M i j)
  have h := norm_orthonormalBasis_det_le b v
  have hm : b.toBasis.toMatrix v = M := rfl
  rw [Basis.det_apply, hm] at h
  simpa only [EuclideanSpace.norm_eq] using h

end SymBoolFunc

end

section

namespace SymBoolFunc

open Filter Polynomial Finset

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n}

/-- Row-wise multilinear expansion of `det (A + E)`. -/
theorem det_add_eq_sum_piecewise {d : ℕ} (A E : Matrix (Fin d) (Fin d) ℂ) :
    (A + E).det = ∑ s : Finset (Fin d), (Matrix.of fun i ↦ if i ∈ s then E i else A i).det := by
  classical
  have h := (Matrix.detRowAlternating (n := Fin d) (R := ℂ)).toMultilinearMap.map_add_univ E A
  have key : ∀ s : Finset (Fin d),
      (Matrix.of fun i ↦ if i ∈ s then E i else A i) = s.piecewise E A := by
    intro s; funext i; simp only [Finset.piecewise]; rfl
  calc (A + E).det = (E + A).det := by rw [add_comm]
    _ = ∑ s : Finset (Fin d), Matrix.detRowAlternating (s.piecewise E A) := h
    _ = _ := by
        apply sum_congr rfl; intro s _; rw [key s]; rfl

/-- If `|s| < k` and `rank A ≤ d - k`, the rows of `A` indexed outside `s` are dependent. -/
theorem det_piecewise_eq_zero {d k : ℕ} (hk : k ≤ d) (A E : Matrix (Fin d) (Fin d) ℂ)
    (hrank : A.rank ≤ d - k)
    (s : Finset (Fin d)) (hs : s.card < k) :
    (Matrix.of fun i ↦ if i ∈ s then E i else A i).det = 0 := by
  classical
  apply Matrix.det_eq_zero_of_not_linearIndependent_rows
  intro hli
  let ι := {i : Fin d // i ∉ s}
  have hsub : LinearIndependent ℂ (fun i : ι ↦ A i.1) := by
    have := hli.comp (fun i : ι ↦ i.1) Subtype.val_injective
    convert this using 1 <;> try with_reducible_and_instances rfl
    funext i
    change A i.1 = (if i.1 ∈ s then E i.1 else A i.1)
    simp [i.2]
  have hcard := finrank_span_eq_card hsub
  have hle : Module.finrank ℂ (Submodule.span ℂ (Set.range fun i : ι ↦ A i.1)) ≤ A.rank := by
    rw [Matrix.rank_eq_finrank_span_row]
    apply Submodule.finrank_mono
    apply Submodule.span_mono
    rintro _ ⟨i, rfl⟩
    exact ⟨i.1, rfl⟩
  have hι : Fintype.card ι = d - s.card := by
    simp only [ι, Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin]
  rw [hcard, hι] at hle
  omega

/-- Hadamard's inequality by rows. -/
theorem norm_det_le_prod_row_norm {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) :
    ‖M.det‖ ≤ ∏ i, Real.sqrt (∑ j, ‖M i j‖ ^ 2) := by
  rw [← Matrix.det_transpose]
  exact norm_det_le_prod_column_norm _

theorem sqrt_sum_le_of_entry_le {d : ℕ} {v : Fin d → ℂ} {c : ℝ} (hc : 0 ≤ c)
    (hv : ∀ j, ‖v j‖ ≤ c) : Real.sqrt (∑ j, ‖v j‖ ^ 2) ≤ c * Real.sqrt d := by
  rw [← Real.sqrt_sq hc, ← Real.sqrt_mul (sq_nonneg c)]
  apply Real.sqrt_le_sqrt
  calc ∑ j, ‖v j‖ ^ 2 ≤ ∑ _j : Fin d, c ^ 2 :=
        sum_le_sum fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hv j) 2
    _ = c ^ 2 * d := by simp; ring

/-- The determinant estimate in the proof of Corollary `cor:small-component-root-count`. -/
theorem norm_det_add_le__sol {d k : ℕ} (hk : k ≤ d) (A E : Matrix (Fin d) (Fin d) ℂ)
    (hrank : A.rank ≤ d - k) {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hA : ∀ i j, ‖A i j‖ ≤ 2) (hE : ∀ i j, ‖E i j‖ ≤ ε) :
    ‖(A + E).det‖ ≤ (4 * Real.sqrt d) ^ d * ε ^ k := by
  classical
  rw [det_add_eq_sum_piecewise]
  have hd0 : 0 ≤ Real.sqrt d := Real.sqrt_nonneg _
  have hterm : ∀ s : Finset (Fin d),
      ‖(Matrix.of fun i ↦ if i ∈ s then E i else A i).det‖ ≤ (2 * Real.sqrt d) ^ d * ε ^ k := by
    intro s
    by_cases hs : s.card < k
    · rw [det_piecewise_eq_zero hk A E hrank s hs, norm_zero]; positivity
    push Not at hs
    refine (norm_det_le_prod_row_norm _).trans ?_
    have hrow : ∀ i, Real.sqrt (∑ j, ‖(Matrix.of fun i ↦ if i ∈ s then E i else A i) i j‖ ^ 2) ≤
        if i ∈ s then ε * Real.sqrt d else 2 * Real.sqrt d := by
      intro i
      by_cases hi : i ∈ s
      · simp only [hi, ite_true]
        exact sqrt_sum_le_of_entry_le hε fun j ↦ by simpa [Matrix.of_apply, hi] using hE i j
      · simp only [hi, ite_false]
        exact sqrt_sum_le_of_entry_le (by norm_num) fun j ↦ by
          simpa [Matrix.of_apply, hi] using hA i j
    calc ∏ i, Real.sqrt (∑ j, ‖(Matrix.of fun i ↦ if i ∈ s then E i else A i) i j‖ ^ 2)
        ≤ ∏ i, (if i ∈ s then ε * Real.sqrt d else 2 * Real.sqrt d) := by
          gcongr with i _
          exact hrow i
      _ = (ε * Real.sqrt d) ^ s.card * (2 * Real.sqrt d) ^ (d - s.card) := by
          rw [prod_ite, prod_const, prod_const, filter_mem_eq_inter, univ_inter]
          congr 2
          have : (univ.filter fun x ↦ x ∉ s) = sᶜ := by ext; simp
          rw [this, card_compl, Fintype.card_fin]
      _ ≤ (2 * Real.sqrt d) ^ d * ε ^ k := by
          have h1 : (ε * Real.sqrt d) ^ s.card ≤ ε ^ k * (2 * Real.sqrt d) ^ s.card := by
            rw [mul_pow]
            have : ε ^ s.card ≤ ε ^ k := pow_le_pow_of_le_one hε hε1 hs
            have : Real.sqrt d ^ s.card ≤ (2 * Real.sqrt d) ^ s.card :=
              pow_le_pow_left₀ hd0 (by linarith) _
            nlinarith [pow_nonneg hε s.card, pow_nonneg hd0 s.card]
          calc (ε * Real.sqrt d) ^ s.card * (2 * Real.sqrt d) ^ (d - s.card)
              ≤ ε ^ k * (2 * Real.sqrt d) ^ s.card * (2 * Real.sqrt d) ^ (d - s.card) := by
                gcongr
            _ = (2 * Real.sqrt d) ^ d * ε ^ k := by
                have hc : s.card ≤ d := by simpa using card_le_univ s
                rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hc]
                ring
  calc ‖∑ s : Finset (Fin d), (Matrix.of fun i ↦ if i ∈ s then E i else A i).det‖
      ≤ ∑ s : Finset (Fin d), ‖(Matrix.of fun i ↦ if i ∈ s then E i else A i).det‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _s : Finset (Fin d), (2 * Real.sqrt d) ^ d * ε ^ k := sum_le_sum fun s _ ↦ hterm s
    _ = (4 * Real.sqrt d) ^ d * ε ^ k := by
        rw [sum_const, card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        rw [show (4 * Real.sqrt d) ^ d = 2 ^ d * (2 * Real.sqrt d) ^ d by rw [← mul_pow]; ring]
        ring

end SymBoolFunc

end

theorem solution : type_of% @SymBoolFunc.norm_det_add_le__sol := @SymBoolFunc.norm_det_add_le__sol
