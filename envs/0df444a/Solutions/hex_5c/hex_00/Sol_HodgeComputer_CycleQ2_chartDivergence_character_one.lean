-- Prove2me | solution 1 for HodgeComputer.CycleQ2.chartDivergence_character_one
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-01T12:19:04.206811+00:00
-- url     : https://prove2.me/submissions/c9428e1b-9c9f-4cba-9a7c-91d32c877eaf

import Definitions.hex_ae.hex_65.Def_HodgeComputerCycleQ2
import Definitions.hex_90.hex_da.Def_HodgeComputerNormalChart
import Definitions.hex_06.hex_fd.Def_HodgeComputerCycleQ2SparseSource
import Definitions.hex_52.hex_04.Def_HodgeComputerCycleQ2ChartDivergence
import Definitions.hex_84.hex_5c.Def_HodgeComputerCycleQ2GradedLinear
import Definitions.hex_b2.hex_73.Def_HodgeComputerCycleQ2Character
import Definitions.hex_b1.hex_49.Def_HodgeComputerCycleQ2NumeratorCharacter

set_option autoImplicit false
set_option allowUnsafeReducibility true
noncomputable section
open HodgeComputer HodgeComputer.CycleQ2 MvPolynomial
open scoped BigOperators

/-!
# The character lemma for `chartDivergence`

Partial differentiation *removes* one factor of the differentiated variable, so it shifts
the sixth-root character by `-w_i`.  This file formalises the resulting character calculus
and proves that `chartDivergence S W` is a character-`1` polynomial whenever `S` has
character `0` and every numerator `W j` has character `numeratorCharacter j`.
-/

attribute [reducible] HodgeComputer.CycleQ2.n

namespace CycleQ2Chart

/-! ### 1. The sixth-root character of a monomial -/

/-- The sixth-root character of the monomial with exponent vector `d`. -/
def monCharacter (d : Fin 6 →₀ ℕ) : ZMod 6 :=
  (Finsupp.weight (R := ℕ) sixthRootWeight d : ZMod 6)

lemma isCharacter_iff {χ : ZMod 6} {φ : AmbientPoly 5} :
    IsCharacter χ φ ↔ ∀ ⦃d : Fin 6 →₀ ℕ⦄, coeff d φ ≠ 0 → monCharacter d = χ := Iff.rfl

lemma monCharacter_add (d e : Fin 6 →₀ ℕ) :
    monCharacter (d + e) = monCharacter d + monCharacter e := by
  have h : Finsupp.weight (M := ℕ) (R := ℕ) sixthRootWeight (d + e)
      = Finsupp.weight (M := ℕ) (R := ℕ) sixthRootWeight d
        + Finsupp.weight (M := ℕ) (R := ℕ) sixthRootWeight e :=
    (Finsupp.weight (M := ℕ) (R := ℕ) sixthRootWeight).map_add d e
  simp only [monCharacter]
  rw [h, Nat.cast_add]

lemma monCharacter_single (i : Fin 6) (a : ℕ) :
    monCharacter (Finsupp.single i a) = (a : ZMod 6) * (sixthRootWeight i : ZMod 6) := by
  have h := Finsupp.weight_single (M := ℕ) (R := ℕ) sixthRootWeight i a
  simp only [monCharacter] at h ⊢
  rw [h]
  simp

lemma monCharacter_single_one (i : Fin 6) :
    monCharacter (Finsupp.single i 1) = (sixthRootWeight i : ZMod 6) := by
  have h := monCharacter_single i 1
  simp only [monCharacter] at h ⊢
  rw [h, Nat.cast_one, one_mul]

/-! ### 2. Closure of `IsCharacter` -/

lemma isCharacter_of_eq {χ χ' : ZMod 6} {φ : AmbientPoly 5} (h : IsCharacter χ φ)
    (heq : χ = χ') : IsCharacter χ' φ := heq ▸ h

lemma isCharacter_apply {χ : ZMod 6} {φ : AmbientPoly 5} (h : IsCharacter χ φ)
    {d : Fin 6 →₀ ℕ} (hd : coeff d φ ≠ 0) : monCharacter d = χ := h hd

lemma charMul {χ ψ : ZMod 6} {φ φ' : AmbientPoly 5}
    (hφ : IsCharacter χ φ) (hφ' : IsCharacter ψ φ') : IsCharacter (χ + ψ) (φ * φ') := by
  rw [isCharacter_iff]
  intro d hd
  rw [MvPolynomial.coeff_mul] at hd
  obtain ⟨x, hx, hxne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  have h1 : coeff x.1 φ ≠ 0 := by
    intro h; rw [h, zero_mul] at hxne; exact hxne rfl
  have h2 : coeff x.2 φ' ≠ 0 := by
    intro h; rw [h, mul_zero] at hxne; exact hxne rfl
  have hde : x.1 + x.2 = d := Finset.mem_antidiagonal.mp hx
  rw [← hde, monCharacter_add, isCharacter_apply hφ h1, isCharacter_apply hφ' h2]

lemma charAdd {χ : ZMod 6} {φ φ' : AmbientPoly 5}
    (hφ : IsCharacter χ φ) (hφ' : IsCharacter χ φ') : IsCharacter χ (φ + φ') := by
  rw [isCharacter_iff]
  intro d hd
  rw [MvPolynomial.coeff_add] at hd
  by_cases h1 : coeff d φ = 0
  · have h2 : coeff d φ' ≠ 0 := by
      intro hh; rw [h1, hh, add_zero] at hd; exact hd rfl
    exact hφ' h2
  · exact hφ h1

lemma charNeg {χ : ZMod 6} {φ : AmbientPoly 5} (hφ : IsCharacter χ φ) :
    IsCharacter χ (-φ) := by
  have hneg : (-φ : AmbientPoly 5) = ((-1 : ℤ) • φ : AmbientPoly 5) := by
    rw [neg_smul]; simp
  rw [isCharacter_iff]
  intro d hd
  rw [hneg, MvPolynomial.coeff_smul] at hd
  have h : coeff d φ ≠ 0 := by
    intro hh; rw [hh, smul_zero] at hd; exact hd rfl
  exact hφ h

lemma charSub {χ : ZMod 6} {φ φ' : AmbientPoly 5}
    (hφ : IsCharacter χ φ) (hφ' : IsCharacter χ φ') : IsCharacter χ (φ - φ') :=
  charAdd hφ (charNeg hφ')

lemma charPderiv {χ : ZMod 6} {φ : AmbientPoly 5} (hφ : IsCharacter χ φ) (i : Fin 6) :
    IsCharacter (χ - (sixthRootWeight i : ZMod 6)) (MvPolynomial.pderiv i φ) := by
  rw [isCharacter_iff]
  intro d hd
  rw [MvPolynomial.coeff_pderiv] at hd
  have hne : coeff (d + Finsupp.single i 1) φ ≠ 0 := by
    intro h; rw [h, zero_mul] at hd; exact hd rfl
  have hw := isCharacter_apply hφ hne
  rw [monCharacter_add, monCharacter_single_one] at hw
  exact eq_sub_of_add_eq hw

lemma charSum {χ : ZMod 6} {f : Fin 5 → AmbientPoly 5} (h : ∀ j, IsCharacter χ (f j)) :
    IsCharacter χ (∑ j : Fin 5, f j) := by
  rw [isCharacter_iff]
  intro d hd
  rw [MvPolynomial.coeff_sum] at hd
  obtain ⟨j, hj, hjne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  exact h j hjne

/-! ### 3. The character of the sextic `F` -/

/-- A monomial of the ambient ring, written as a product of powers of the six variables. -/
noncomputable def mono (m : Fin 6 →₀ ℕ) : AmbientPoly 5 :=
  ∏ i ∈ ({0, 1, 2, 3, 4, 5} : Finset (Fin 6)), (X i : AmbientPoly 5) ^ (m i)

lemma hall : ∀ i : Fin 6, i ∈ ({0, 1, 2, 3, 4, 5} : Finset (Fin 6)) := by
  intro i
  have hv : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 := by omega
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rcases hv with h | h | h | h | h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext h)))))

lemma coeff_mono (d m : Fin 6 →₀ ℕ) : coeff d (mono m) = if d = m then 1 else 0 := by
  rw [mono, MvPolynomial.coeff_prod_X_pow]
  have h : (Finsupp.indicator ({0, 1, 2, 3, 4, 5} : Finset (Fin 6)) (fun i _ => m i)) = m := by
    apply Finsupp.ext
    intro i
    rw [Finsupp.indicator_apply, dif_pos (hall i)]
  rw [h]

lemma F_eq_monomials :
    (F : AmbientPoly 5) =
      MvPolynomial.C 1 * mono (Finsupp.single 0 6)
    + MvPolynomial.C (1 / 2 : ℂ) *
        mono (Finsupp.single 0 3 + Finsupp.single 1 1 + Finsupp.single 3 1 + Finsupp.single 4 1)
    + MvPolynomial.C (1 / 2 : ℂ) *
        mono (Finsupp.single 0 1 + Finsupp.single 2 3 + Finsupp.single 3 1 + Finsupp.single 5 1)
    + MvPolynomial.C 1 * mono (Finsupp.single 1 6)
    + MvPolynomial.C (1 / 2 : ℂ) *
        mono (Finsupp.single 1 3 + Finsupp.single 2 1 + Finsupp.single 4 1 + Finsupp.single 5 1)
    + MvPolynomial.C 1 * mono (Finsupp.single 2 6)
    + MvPolynomial.C 1 * mono (Finsupp.single 3 6)
    + MvPolynomial.C 1 * mono (Finsupp.single 4 6)
    + MvPolynomial.C 1 * mono (Finsupp.single 5 6) := by
  simp [F, mono]
  ring

lemma charCMulMono {χ : ZMod 6} {m : Fin 6 →₀ ℕ} {c : ℂ} (_hc : c ≠ 0)
    (hm : monCharacter m = χ) : IsCharacter χ (MvPolynomial.C c * mono m) := by
  rw [isCharacter_iff]
  intro d hd
  rw [MvPolynomial.coeff_C_mul, coeff_mono] at hd
  by_cases h : d = m
  · rw [if_pos h] at hd
    rw [h]
    exact hm
  · rw [if_neg h] at hd
    exfalso
    rw [mul_zero] at hd
    exact hd rfl

/-- The sextic `F` is of sixth-root character `0`. -/
lemma isCharacter_zero_F : IsCharacter 0 (F : AmbientPoly 5) := by
  have hm1 : monCharacter (Finsupp.single 0 6) = 0 := by
    rw [monCharacter_single]; decide
  have hm2 : monCharacter (Finsupp.single 0 3 + Finsupp.single 1 1 + Finsupp.single 3 1
      + Finsupp.single 4 1) = 0 := by
    rw [monCharacter_add, monCharacter_add, monCharacter_add, monCharacter_single,
      monCharacter_single, monCharacter_single, monCharacter_single]
    decide
  have hm3 : monCharacter (Finsupp.single 0 1 + Finsupp.single 2 3 + Finsupp.single 3 1
      + Finsupp.single 5 1) = 0 := by
    rw [monCharacter_add, monCharacter_add, monCharacter_add, monCharacter_single,
      monCharacter_single, monCharacter_single, monCharacter_single]
    decide
  have hm4 : monCharacter (Finsupp.single 1 6) = 0 := by
    rw [monCharacter_single]; decide
  have hm5 : monCharacter (Finsupp.single 1 3 + Finsupp.single 2 1 + Finsupp.single 4 1
      + Finsupp.single 5 1) = 0 := by
    rw [monCharacter_add, monCharacter_add, monCharacter_add, monCharacter_single,
      monCharacter_single, monCharacter_single, monCharacter_single]
    decide
  have hm6 : monCharacter (Finsupp.single 2 6) = 0 := by
    rw [monCharacter_single]; decide
  have hm7 : monCharacter (Finsupp.single 3 6) = 0 := by
    rw [monCharacter_single]; decide
  have hm8 : monCharacter (Finsupp.single 4 6) = 0 := by
    rw [monCharacter_single]; decide
  have hm9 : monCharacter (Finsupp.single 5 6) = 0 := by
    rw [monCharacter_single]; decide
  have h1 : IsCharacter 0 (MvPolynomial.C 1 * mono (Finsupp.single 0 6)) :=
    charCMulMono (by norm_num) hm1
  have h2 : IsCharacter 0 (MvPolynomial.C (1 / 2 : ℂ) * mono (Finsupp.single 0 3
      + Finsupp.single 1 1 + Finsupp.single 3 1 + Finsupp.single 4 1)) :=
    charCMulMono (by norm_num) hm2
  have h3 : IsCharacter 0 (MvPolynomial.C (1 / 2 : ℂ) * mono (Finsupp.single 0 1
      + Finsupp.single 2 3 + Finsupp.single 3 1 + Finsupp.single 5 1)) :=
    charCMulMono (by norm_num) hm3
  have h4 : IsCharacter 0 (MvPolynomial.C 1 * mono (Finsupp.single 1 6)) :=
    charCMulMono (by norm_num) hm4
  have h5 : IsCharacter 0 (MvPolynomial.C (1 / 2 : ℂ) * mono (Finsupp.single 1 3
      + Finsupp.single 2 1 + Finsupp.single 4 1 + Finsupp.single 5 1)) :=
    charCMulMono (by norm_num) hm5
  have h6 : IsCharacter 0 (MvPolynomial.C 1 * mono (Finsupp.single 2 6)) :=
    charCMulMono (by norm_num) hm6
  have h7 : IsCharacter 0 (MvPolynomial.C 1 * mono (Finsupp.single 3 6)) :=
    charCMulMono (by norm_num) hm7
  have h8 : IsCharacter 0 (MvPolynomial.C 1 * mono (Finsupp.single 4 6)) :=
    charCMulMono (by norm_num) hm8
  have h9 : IsCharacter 0 (MvPolynomial.C 1 * mono (Finsupp.single 5 6)) :=
    charCMulMono (by norm_num) hm9
  have h12 := charAdd h1 h2
  have h123 := charAdd h12 h3
  have h1234 := charAdd h123 h4
  have h12345 := charAdd h1234 h5
  have h123456 := charAdd h12345 h6
  have h1234567 := charAdd h123456 h7
  have h12345678 := charAdd h1234567 h8
  rw [F_eq_monomials]
  exact charAdd h12345678 h9

/-! ### 4. The character of `chartDivergence` -/

/-- The `j`-th summand of `chartDivergence`. -/
noncomputable def summand (S : AmbientPoly 5) (W : Fin 5 → AmbientPoly 5) (j : Fin 5) :
    AmbientPoly 5 :=
  NormalChart.normal (F : AmbientPoly 5) ^ 2 * S * MvPolynomial.pderiv j.succ (W j) -
    NormalChart.normal (F : AmbientPoly 5) * S * MvPolynomial.pderiv j.succ (F : AmbientPoly 5) *
      MvPolynomial.pderiv (0 : Fin 6) (W j) +
    (MvPolynomial.pderiv j.succ (F : AmbientPoly 5) *
        (S * MvPolynomial.pderiv (0 : Fin 6) (NormalChart.normal (F : AmbientPoly 5)) +
          NormalChart.normal (F : AmbientPoly 5) * MvPolynomial.pderiv (0 : Fin 6) S) -
      NormalChart.normal (F : AmbientPoly 5) *
        (S * MvPolynomial.pderiv j.succ (NormalChart.normal (F : AmbientPoly 5)) +
          NormalChart.normal (F : AmbientPoly 5) * MvPolynomial.pderiv j.succ S)) * W j

lemma chartDivergence_eq_sum (S : AmbientPoly n) (W : Fin 5 → AmbientPoly n) :
    chartDivergence S W = ∑ j : Fin 5, summand (S : AmbientPoly 5) (fun j => W j) j := by
  rfl

lemma isCharacter_summand {S : AmbientPoly 5} {W : Fin 5 → AmbientPoly 5}
    (hS : IsCharacter 0 S) (hW : ∀ j, IsCharacter (numeratorCharacter j) (W j)) :
    ∀ j : Fin 5, IsCharacter 1 (summand S W j) := by
  intro j
  have hF : IsCharacter 0 (F : AmbientPoly 5) := isCharacter_zero_F
  have hw0 : (sixthRootWeight (0 : Fin 6) : ZMod 6) = 2 := by
    unfold sixthRootWeight; decide
  have hnum : numeratorCharacter j = 5 + (sixthRootWeight j.succ : ZMod 6) := rfl
  have hN : IsCharacter (0 - 2) (NormalChart.normal (F : AmbientPoly 5)) := by
    have h := charPderiv hF (0 : Fin 6)
    rw [hw0] at h
    simpa [NormalChart.normal] using h
  have hNF0 : IsCharacter ((0 - 2) - 2)
      (MvPolynomial.pderiv (0 : Fin 6) (NormalChart.normal (F : AmbientPoly 5))) := by
    have h := charPderiv hN (0 : Fin 6)
    rw [hw0] at h
    simpa [NormalChart.normal] using h
  have hNFj : IsCharacter ((0 - 2) - (sixthRootWeight j.succ : ZMod 6))
      (MvPolynomial.pderiv j.succ (NormalChart.normal (F : AmbientPoly 5))) := by
    have h := charPderiv hN j.succ
    simpa [NormalChart.normal] using h
  have hFj : IsCharacter (0 - (sixthRootWeight j.succ : ZMod 6))
      (MvPolynomial.pderiv j.succ (F : AmbientPoly 5)) := by
    have h := charPderiv hF j.succ
    simpa using h
  have hS0 : IsCharacter (0 - 2) (MvPolynomial.pderiv (0 : Fin 6) S) := by
    have h := charPderiv hS (0 : Fin 6)
    rw [hw0] at h
    simpa using h
  have hSj : IsCharacter (0 - (sixthRootWeight j.succ : ZMod 6))
      (MvPolynomial.pderiv j.succ S) := by
    have h := charPderiv hS j.succ
    simpa using h
  have hWpj : IsCharacter (numeratorCharacter j - (sixthRootWeight j.succ : ZMod 6))
      (MvPolynomial.pderiv j.succ (W j)) := by
    have h := charPderiv (hW j) j.succ
    simpa using h
  have hWp0j : IsCharacter (numeratorCharacter j - 2)
      (MvPolynomial.pderiv (0 : Fin 6) (W j)) := by
    have h := charPderiv (hW j) (0 : Fin 6)
    rw [hw0] at h
    simpa using h
  -- first term: `normal F ^ 2 * S * pderiv (j+1) (W j)`
  have hN2 : IsCharacter ((0 - 2) + (0 - 2))
      (NormalChart.normal (F : AmbientPoly 5) ^ 2) := by
    have h := charMul hN hN
    simpa [pow_two] using h
  have hT1 : IsCharacter
      (((0 - 2) + (0 - 2)) + 0 + (numeratorCharacter j - (sixthRootWeight j.succ : ZMod 6)))
      (NormalChart.normal (F : AmbientPoly 5) ^ 2 * S * MvPolynomial.pderiv j.succ (W j)) := by
    exact charMul (charMul hN2 hS) hWpj
  have hc1 : (((0 - 2) + (0 - 2)) + 0 +
      (numeratorCharacter j - (sixthRootWeight j.succ : ZMod 6))) = 1 := by
    rw [hnum]; ring
  have hT1' : IsCharacter 1
      (NormalChart.normal (F : AmbientPoly 5) ^ 2 * S * MvPolynomial.pderiv j.succ (W j)) := by
    rw [hc1] at hT1
    exact hT1
  -- second term: `- normal F * S * pderiv (j+1) F * pderiv 0 (W j)`
  have hT2 : IsCharacter
      ((((0 - 2) + 0) + (0 - (sixthRootWeight j.succ : ZMod 6))) + (numeratorCharacter j - 2))
      (NormalChart.normal (F : AmbientPoly 5) * S * MvPolynomial.pderiv j.succ (F : AmbientPoly 5) *
        MvPolynomial.pderiv (0 : Fin 6) (W j)) := by
    exact charMul (charMul (charMul hN hS) hFj) hWp0j
  have hc2 : ((((0 - 2) + 0) + (0 - (sixthRootWeight j.succ : ZMod 6))) +
      (numeratorCharacter j - 2)) = 1 := by
    rw [hnum]; ring
  have hT2' : IsCharacter 1
      (NormalChart.normal (F : AmbientPoly 5) * S * MvPolynomial.pderiv j.succ (F : AmbientPoly 5) *
        MvPolynomial.pderiv (0 : Fin 6) (W j)) := by
    rw [hc2] at hT2
    exact hT2
  -- third term: `(A - B) * W j`
  have hB1a : IsCharacter ((0 - 2) + (0 - 2))
      (S * MvPolynomial.pderiv (0 : Fin 6) (NormalChart.normal (F : AmbientPoly 5))) := by
    have h := charMul hS hNF0
    exact isCharacter_of_eq h (by ring)
  have hB1b : IsCharacter ((0 - 2) + (0 - 2))
      (NormalChart.normal (F : AmbientPoly 5) * MvPolynomial.pderiv (0 : Fin 6) S) := by
    exact charMul hN hS0
  have hB1 : IsCharacter ((0 - 2) + (0 - 2))
      (S * MvPolynomial.pderiv (0 : Fin 6) (NormalChart.normal (F : AmbientPoly 5)) +
        NormalChart.normal (F : AmbientPoly 5) * MvPolynomial.pderiv (0 : Fin 6) S) :=
    charAdd hB1a hB1b
  have hA : IsCharacter ((0 - (sixthRootWeight j.succ : ZMod 6)) + ((0 - 2) + (0 - 2)))
      (MvPolynomial.pderiv j.succ (F : AmbientPoly 5) *
        (S * MvPolynomial.pderiv (0 : Fin 6) (NormalChart.normal (F : AmbientPoly 5)) +
          NormalChart.normal (F : AmbientPoly 5) * MvPolynomial.pderiv (0 : Fin 6) S)) :=
    charMul hFj hB1
  have hB2a : IsCharacter ((0 - 2) + (0 - (sixthRootWeight j.succ : ZMod 6)))
      (S * MvPolynomial.pderiv j.succ (NormalChart.normal (F : AmbientPoly 5))) := by
    have h := charMul hS hNFj
    exact isCharacter_of_eq h (by ring)
  have hB2b : IsCharacter ((0 - 2) + (0 - (sixthRootWeight j.succ : ZMod 6)))
      (NormalChart.normal (F : AmbientPoly 5) * MvPolynomial.pderiv j.succ S) := by
    exact charMul hN hSj
  have hB2 : IsCharacter ((0 - 2) + (0 - (sixthRootWeight j.succ : ZMod 6)))
      (S * MvPolynomial.pderiv j.succ (NormalChart.normal (F : AmbientPoly 5)) +
        NormalChart.normal (F : AmbientPoly 5) * MvPolynomial.pderiv j.succ S) :=
    charAdd hB2a hB2b
  have hB : IsCharacter ((0 - 2) + ((0 - 2) + (0 - (sixthRootWeight j.succ : ZMod 6))))
      (NormalChart.normal (F : AmbientPoly 5) *
        (S * MvPolynomial.pderiv j.succ (NormalChart.normal (F : AmbientPoly 5)) +
          NormalChart.normal (F : AmbientPoly 5) * MvPolynomial.pderiv j.succ S)) :=
    charMul hN hB2
  have hB' : IsCharacter ((0 - (sixthRootWeight j.succ : ZMod 6)) + ((0 - 2) + (0 - 2)))
      (NormalChart.normal (F : AmbientPoly 5) *
        (S * MvPolynomial.pderiv j.succ (NormalChart.normal (F : AmbientPoly 5)) +
          NormalChart.normal (F : AmbientPoly 5) * MvPolynomial.pderiv j.succ S)) :=
    isCharacter_of_eq hB (by ring)
  have hT3 : IsCharacter
      (((0 - (sixthRootWeight j.succ : ZMod 6)) + ((0 - 2) + (0 - 2))) + numeratorCharacter j)
      ((MvPolynomial.pderiv j.succ (F : AmbientPoly 5) *
          (S * MvPolynomial.pderiv (0 : Fin 6) (NormalChart.normal (F : AmbientPoly 5)) +
            NormalChart.normal (F : AmbientPoly 5) * MvPolynomial.pderiv (0 : Fin 6) S) -
        NormalChart.normal (F : AmbientPoly 5) *
          (S * MvPolynomial.pderiv j.succ (NormalChart.normal (F : AmbientPoly 5)) +
            NormalChart.normal (F : AmbientPoly 5) * MvPolynomial.pderiv j.succ S)) * (W j)) := by
    exact charMul (charSub hA hB') (hW j)
  have hc3 : (((0 - (sixthRootWeight j.succ : ZMod 6)) + ((0 - 2) + (0 - 2))) +
      numeratorCharacter j) = 1 := by
    rw [hnum]; ring
  have hT3' : IsCharacter 1
      ((MvPolynomial.pderiv j.succ (F : AmbientPoly 5) *
          (S * MvPolynomial.pderiv (0 : Fin 6) (NormalChart.normal (F : AmbientPoly 5)) +
            NormalChart.normal (F : AmbientPoly 5) * MvPolynomial.pderiv (0 : Fin 6) S) -
        NormalChart.normal (F : AmbientPoly 5) *
          (S * MvPolynomial.pderiv j.succ (NormalChart.normal (F : AmbientPoly 5)) +
            NormalChart.normal (F : AmbientPoly 5) * MvPolynomial.pderiv j.succ S)) * (W j)) := by
    rw [hc3] at hT3
    exact hT3
  -- assemble the summand
  have hAll : IsCharacter 1
      (NormalChart.normal (F : AmbientPoly 5) ^ 2 * S * MvPolynomial.pderiv j.succ (W j) -
        NormalChart.normal (F : AmbientPoly 5) * S * MvPolynomial.pderiv j.succ (F : AmbientPoly 5) *
          MvPolynomial.pderiv (0 : Fin 6) (W j) +
        (MvPolynomial.pderiv j.succ (F : AmbientPoly 5) *
            (S * MvPolynomial.pderiv (0 : Fin 6) (NormalChart.normal (F : AmbientPoly 5)) +
              NormalChart.normal (F : AmbientPoly 5) * MvPolynomial.pderiv (0 : Fin 6) S) -
          NormalChart.normal (F : AmbientPoly 5) *
            (S * MvPolynomial.pderiv j.succ (NormalChart.normal (F : AmbientPoly 5)) +
              NormalChart.normal (F : AmbientPoly 5) * MvPolynomial.pderiv j.succ S)) * (W j)) := by
    exact charAdd (charSub hT1' hT2') hT3'
  exact hAll

end CycleQ2Chart

/-! ### 5. The theorem -/

/-- The `chartDivergence` of a character-`0` denominator with numerators in the
characters `numeratorCharacter j` is a character-`1` polynomial. -/
theorem solution :
    ∀ (S : AmbientPoly n) (W : Fin 5 → AmbientPoly n),
      IsCharacter 0 (S : AmbientPoly 5) →
      (∀ j, IsCharacter (numeratorCharacter j) (W j : AmbientPoly 5)) →
      IsCharacter 1 (chartDivergence S W : AmbientPoly 5) := by
  intro S W hS hW
  rw [CycleQ2Chart.chartDivergence_eq_sum S W]
  exact CycleQ2Chart.charSum (fun j => CycleQ2Chart.isCharacter_summand hS hW j)
