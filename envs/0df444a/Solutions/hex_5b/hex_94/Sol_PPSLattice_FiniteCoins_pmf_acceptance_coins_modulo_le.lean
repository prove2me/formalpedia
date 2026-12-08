-- Prove2me | solution 1 for PPSLattice.FiniteCoins.pmf_acceptance_coins_modulo_le
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-08T22:28:00.078624+00:00
-- url     : https://prove2.me/submissions/7cc949e0-3c39-44d6-8b0f-6a949c7ed2b0

import Definitions.hex_8f.hex_96.Def_AvgPHETH_uniformDist
import Definitions.hex_11.hex_ad.Def_PPSLattice_decBin
import Definitions.hex_87.hex_cb.Def_PPSLattice_encBin
import Definitions.hex_c3.hex_f7.Def_AvoidPlast_fixedBits

open QAlgorithms.Complexity

namespace PPSLattice

@[simp] theorem decBin_encBin_checked (n : ℕ) : decBin (encBin n) = n := by
  induction n using Nat.binaryRec with
  | zero => rfl
  | bit b n ih =>
    by_cases h : n = 0 ∧ b = false
    · obtain ⟨rfl,rfl⟩ := h
      rfl
    · have hb (hn : n = 0) : b = true := by
        cases b <;> simp_all
      change decBin (Nat.bit b n).bits = _
      rw [Nat.bits_append_bit n b hb]
      change Nat.bit b (decBin (encBin n)) = _
      rw [ih]

private theorem fixedBits_succ (w n : ℕ) :
    AvoidPlast.fixedBits (w + 1) n = n.testBit 0 :: AvoidPlast.fixedBits w (n/2) := by
  simp [AvoidPlast.fixedBits, List.range_succ_eq_map, List.map_map, Function.comp_def, Nat.testBit_succ]

theorem decBin_fixedBits_of_lt (w n : ℕ) (hn : n < 2^w) :
    decBin (AvoidPlast.fixedBits w n) = n := by
  induction w generalizing n with
  | zero =>
    have he : n = 0 := by simpa using hn
    subst n
    rfl
  | succ w ih =>
    rw [fixedBits_succ]
    change Nat.bit (n.testBit 0) (decBin (AvoidPlast.fixedBits w (n/2))) = n
    have hdiv : n/2 < 2^w := by rw [pow_succ] at hn; omega
    rw [ih _ hdiv]
    exact Nat.bit_testBit_zero_shiftRight_one n


end PPSLattice

open scoped BigOperators
set_option autoImplicit false

namespace PPSLattice.FiniteCoins

private theorem sum_periods (m : ℕ) (hm : 0 < m) (f : Fin m → ℝ) (periods : ℕ) :
    (∑ i ∈ Finset.range (m * periods), f ⟨i % m, Nat.mod_lt i hm⟩) =
      (periods : ℝ) * ∑ j : Fin m, f j := by
  have base : (∑ i ∈ Finset.range m, f ⟨i % m, Nat.mod_lt i hm⟩) = ∑ j : Fin m, f j := by
    let g (i : ℕ) := f ⟨i % m, Nat.mod_lt i hm⟩
    have hFG : ∀ j : Fin m, g j = f j := fun j => congrArg f (Fin.ext (Nat.mod_eq_of_lt j.isLt))
    calc
      (∑ i ∈ Finset.range m, g i) = ∑ j : Fin m, g j := (Fin.sum_univ_eq_sum_range g m).symm
      _ = _ := Finset.sum_congr rfl (fun _ _ => hFG _)
  induction periods with
  | zero => simp
  | succ periods ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Nat.cast_succ]
    have shift (i : ℕ) : (m * periods + i) % m = i % m := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_left]
    have eq : (∑ i ∈ Finset.range m, f ⟨(m*periods+i) % m, Nat.mod_lt _ hm⟩) = ∑ j : Fin m, f j := by
      rw [← base]
      exact Finset.sum_congr rfl (fun i _ => congrArg f (Fin.ext (shift i)))
    rw [eq, add_mul, one_mul]

private theorem sum_mod_quotient (m D : ℕ) (hm : 0 < m) (f : Fin m → ℝ) :
    (∑ i ∈ Finset.range D, f ⟨i % m, Nat.mod_lt i hm⟩) =
      ((D / m : ℕ) : ℝ) * (∑ j : Fin m, f j) +
        ∑ i ∈ Finset.range (D % m), f ⟨i % m, Nat.mod_lt i hm⟩ := by
  have hD : m * (D / m) + D % m = D := by rw [Nat.add_comm, Nat.mod_add_div]
  rw (occs := [1]) [← hD]
  simp only [Finset.sum_range_add, sum_periods _ hm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg f
  apply Fin.ext
  change (m * (D / m) + i) % m = i % m
  rw [Nat.add_comm, Nat.add_mul_mod_self_left]

/-- Reducing a uniform finite draw modulo `m` changes the mean of any `[0,1]` test by
at most the fraction of input points in the incomplete last block. -/
theorem abs_mean_mod_sub_uniform_le (m D : ℕ) (hm : 0 < m) (hD : 0 < D) (f : Fin m → ℝ)
    (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 1) :
    |(∑ i ∈ Finset.range D, f ⟨i % m, Nat.mod_lt i hm⟩) / D - (∑ j : Fin m, f j) / m| ≤
      ((D % m : ℕ) : ℝ) / D := by
  let U := ∑ j : Fin m, f j
  let R := ∑ i ∈ Finset.range (D % m), f ⟨i % m, Nat.mod_lt i hm⟩
  let A : ℝ := U / m
  have hU0 : 0 ≤ U := Finset.sum_nonneg (fun _ _ => (hf _).1)
  have hU1 : U ≤ (m : ℝ) := by
    calc
      U ≤ ∑ _ : Fin m, (1 : ℝ) := Finset.sum_le_sum (fun _ _ => (hf _).2)
      _ = _ := by simp
  have hR0 : 0 ≤ R := Finset.sum_nonneg (fun _ _ => (hf _).1)
  have hR1 : R ≤ ((D % m : ℕ) : ℝ) := by
    calc
      R ≤ ∑ _ ∈ Finset.range (D % m), (1 : ℝ) := Finset.sum_le_sum (fun _ _ => (hf _).2)
      _ = _ := by simp
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hDR : 0 < (D : ℝ) := by exact_mod_cast hD
  have hA0 : 0 ≤ A := div_nonneg hU0 hmR.le
  have hA1 : A ≤ 1 := (div_le_one hmR).mpr hU1
  have hU : U = (m : ℝ) * A := by
    dsimp [A]
    field_simp
  have hDq : (D : ℝ) = (m : ℝ) * ((D / m : ℕ) : ℝ) + ((D % m : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mod_add_div D m).symm.trans (Nat.add_comm _ _)
  have hS : ((D / m : ℕ) : ℝ) * U + R - (D : ℝ) * A = R - ((D % m : ℕ) : ℝ) * A := by
    rw [hU, hDq]
    ring
  have hB : |R - ((D % m : ℕ) : ℝ) * A| ≤ ((D % m : ℕ) : ℝ) := by
    have hp : 0 ≤ ((D % m : ℕ) : ℝ) * A := mul_nonneg (by positivity) hA0
    have hmA : ((D % m : ℕ) : ℝ) * A ≤ ((D % m : ℕ) : ℝ) := by
      simpa using mul_le_mul_of_nonneg_left hA1 (by positivity : (0 : ℝ) ≤ ((D % m : ℕ) : ℝ))
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [sum_mod_quotient _ _ hm]
  change |(((D / m : ℕ) : ℝ) * U + R) / D - A| ≤ _
  rw [div_sub' (ne_of_gt hDR), hS, abs_div, abs_of_pos hDR]
  exact div_le_div_of_nonneg_right hB hDR.le

/-- With `k` fair bits available, the bias of modulo sampling is bounded by `m / 2^k`. -/
theorem abs_mean_mod_dyadic_le (m k : ℕ) (hm : 0 < m) (f : Fin m → ℝ)
    (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 1) :
    |(∑ i ∈ Finset.range (2 ^ k), f ⟨i % m, Nat.mod_lt i hm⟩) / (2 ^ k : ℕ) -
      (∑ j : Fin m, f j) / m| ≤ (m : ℝ) / (2 ^ k : ℕ) := by
  apply (abs_mean_mod_sub_uniform_le m (2^k) hm (by positivity) f hf).trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast (Nat.mod_lt (2^k) hm).le

/-- A public range of size `m` can be sampled with bias at most `2^(-lam)` using
`clog 2 m + lam` bits, uniformly for every real-valued `[0,1]` test. -/
theorem abs_mean_mod_extra_bits_le (m lam : ℕ) (hm : 0 < m) (f : Fin m → ℝ)
    (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 1) :
    let k := Nat.clog 2 m + lam
    |(∑ i ∈ Finset.range (2 ^ k), f ⟨i % m, Nat.mod_lt i hm⟩) / (2 ^ k : ℕ) -
      (∑ j : Fin m, f j) / m| ≤ (1 : ℝ) / (2 ^ lam : ℕ) := by
  dsimp only
  apply (abs_mean_mod_dyadic_le m _ hm f hf).trans
  rw [Nat.pow_add, Nat.cast_mul]
  have hNat := Nat.le_pow_clog (by decide : 1 < 2) m
  have hReal : (m : ℝ) ≤ ((2 ^ Nat.clog 2 m : ℕ) : ℝ) := by exact_mod_cast hNat
  have hp : 0 < ((2 ^ Nat.clog 2 m : ℕ) : ℝ) := by positivity
  have hL : 0 < ((2 ^ lam : ℕ) : ℝ) := by positivity
  rw [div_le_div_iff₀ (mul_pos hp hL) hL, one_mul]
  exact mul_le_mul_of_nonneg_right hReal hL.le


end PPSLattice.FiniteCoins

open scoped BigOperators
set_option autoImplicit false

namespace PPSLattice.FiniteCoins

private theorem uniform_acceptance (n : ℕ) [NeZero n] (test : Fin n → Bool) :
    (((PMF.uniformOfFintype (Fin n)).map test) true).toReal =
      (∑ i : Fin n, if test i then (1 : ℝ) else 0) / n := by
  classical
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
  · rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    cases h : test i <;> simp [h, PMF.uniformOfFintype_apply, one_div]
  · intro i _
    cases h : test i <;> simp [h, PMF.uniformOfFintype_apply, ENNReal.inv_ne_top, hn.ne']

/-- Every Boolean test sees bias at most `2^(-lam)` when a uniform draw on `Fin m` is
replaced by modulo reduction of `clog 2 m + lam` fair bits. -/
theorem pmf_acceptance_uniform_modulo_le (m lam : ℕ) [NeZero m] (test : Fin m → Bool) :
    let D := 2 ^ (Nat.clog 2 m + lam)
    letI : NeZero D := ⟨pow_ne_zero _ (by decide)⟩
    let approximate := (PMF.uniformOfFintype (Fin D)).map (fun i =>
      test ⟨i.val % m, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne m))⟩)
    let exactLaw := (PMF.uniformOfFintype (Fin m)).map test
    |(approximate true).toReal - (exactLaw true).toReal| ≤ (1 : ℝ) / (2 ^ lam : ℕ) := by
  dsimp only
  rw [uniform_acceptance, uniform_acceptance]
  let f (i : Fin m) : ℝ := if test i then 1 else 0
  change |(∑ i : Fin (2 ^ (Nat.clog 2 m + lam)), f ⟨i.val % m, _⟩) / _ - (∑ i : Fin m, f i) / m| ≤ _
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => f ⟨i % m, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne m))⟩)]
  exact abs_mean_mod_extra_bits_le m lam (Nat.pos_of_ne_zero (NeZero.ne m)) f (fun j => by
    dsimp [f]
    split <;> norm_num)


end PPSLattice.FiniteCoins

open QAlgorithms.Complexity
set_option autoImplicit false

namespace PPSLattice.FiniteCoins

private theorem decBin_lt_pow (w : Str) : decBin w < 2 ^ w.length := by
  induction w with
  | nil => decide
  | cons b w ih =>
    have h : decBin (b :: w) = 2 * decBin w + b.toNat := by cases b <;> rfl
    cases b <;> simp only [h, Bool.toNat_false, Bool.toNat_true, List.length_cons, pow_succ'] <;> omega

private def readCoins (k : ℕ) (c : Fin k → Bool) : Fin (2 ^ k) :=
  ⟨decBin (List.ofFn c), by simpa using decBin_lt_pow (List.ofFn c)⟩

private theorem readCoins_bijective (k : ℕ) : Function.Bijective (readCoins k) := by
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  refine ⟨?_, by simp⟩
  intro a
  refine ⟨fun j => a.val.testBit j.val, ?_⟩
  apply Fin.ext
  have h : List.ofFn (fun j : Fin k => a.val.testBit j.val) = AvoidPlast.fixedBits k a.val := by
    apply List.ext_getElem
    · simp [AvoidPlast.fixedBits]
    · intro i hi₁ hi₂
      simp [AvoidPlast.fixedBits]
  change decBin (List.ofFn _) = _
  rw [h, decBin_fixedBits_of_lt _ _ a.isLt]

private theorem map_uniform_equiv {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    (e : α ≃ β) : (PMF.uniformOfFintype α).map e = PMF.uniformOfFintype β := by
  classical
  ext b
  rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single (e.symm b)]
  · simp [Fintype.card_congr e]
  · intro a _ ha
    have hn : b ≠ e a := by
      intro hb
      apply ha
      exact e.apply_eq_iff_eq_symm_apply.mp hb.symm
    simp [hn]
  · simp

private theorem readCoins_map (k : ℕ) :
    (PMF.uniformOfFintype (Fin k → Bool)).map (readCoins k) = PMF.uniformOfFintype (Fin (2 ^ k)) := by
  letI : NeZero (2 ^ k : ℕ) := ⟨by positivity⟩
  exact map_uniform_equiv (Equiv.ofBijective _ (readCoins_bijective k))

/-- The public fair-bit law gives at most `2^(-lam)` bias for any Boolean test after
binary decoding and reduction into a positive range of size `m`. -/
theorem _root_.solution (m lam : ℕ) [NeZero m] (test : Fin m → Bool) :
    let k := Nat.clog 2 m + lam
    let approximate := (AvgPHETH.uniformDist k).map (fun w =>
      test ⟨decBin w % m, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne m))⟩)
    let ideal := (PMF.uniformOfFintype (Fin m)).map test
    |(approximate true).toReal - (ideal true).toReal| ≤ (1 : ℝ) / (2 ^ lam : ℕ) := by
  let k := Nat.clog 2 m + lam
  letI : NeZero (2 ^ k : ℕ) := ⟨by positivity⟩
  let modTest (i : Fin (2 ^ k)) := test ⟨i.val % m, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne m))⟩
  have h : (AvgPHETH.uniformDist k).map (fun w =>
      test ⟨decBin w % m, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne m))⟩) =
      (PMF.uniformOfFintype (Fin (2 ^ k))).map modTest := by
    rw [← readCoins_map k, PMF.map_comp, AvgPHETH.uniformDist, PMF.map_comp]
    rfl
  dsimp only
  rw [h]
  exact pmf_acceptance_uniform_modulo_le m lam test


end PPSLattice.FiniteCoins

#print axioms solution
