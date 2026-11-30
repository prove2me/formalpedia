-- Prove2me | solution 1 for ChvatalOneHard398.SAT.lemma_25
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T13:08:14.368405+00:00
-- url     : https://prove2.me/submissions/74d652dd-df92-469a-ac51-6ca5b2b2379b

import Mathlib
import Definitions.hex_61.hex_59.Def_ChvatalOneHard398_SAT_Rounding
import Definitions.hex_3f.hex_fc.Def_LARLLL_CurrentData
import Definitions.hex_da.hex_b0.Def_InfoLossLAR_WorstCase_LatticeProblems
import Theorems.hex_d9.hex_d2.Thm_ChvatalOneHard398_SAT_lll_reduced_columns
import Theorems.hex_f5.hex_fa.Thm_InfoLossLAR_WorstCase_NativeLLL_basis_lattice_eq
import Definitions.hex_ce.hex_f1.Def_ChvatalOneHard398_SAT_Codec
import Definitions.hex_31.hex_b4.Def_ChvatalOneHard398_SAT_PolyBridge
import Theorems.hex_a2.hex_2c.Thm_FptBridge_poly_foldl
import Theorems.hex_83.hex_c1.Thm_FptBridge_poly_foldl_grow
import Theorems.hex_b0.hex_45.Thm_InfoLossLAR_WorstCase_NativeLLL_Uniform_exists_reduce
import Theorems.hex_9b.hex_55.Thm_InfoLossLAR_WorstCase_RegevSketch_native_integer_determinant
import Theorems.hex_e3.hex_de.Thm_ChvatalOneHard398_SAT_Bridge_polyTime_of_poly
section
namespace ChvatalOneHard398.SAT.L25
open scoped BigOperators RealInnerProductSpace
open Finset
theorem coeff_recursion {n : ℕ} (y : Fin n → ℝ) (ξ : ℝ) (hξ : 0 ≤ ξ)
    (h : ∀ k : Fin n, |y k| ≤ ξ + (1/2) * ∑ l ∈ univ.filter (fun l => k < l), |y l|) :
    ∑ k, |y k| ≤ 2 * ξ * (3/2 : ℝ)^n := by
  have key : ∀ m : ℕ, m ≤ n →
      ∑ l ∈ univ.filter (fun l : Fin n => n - m ≤ l.val), |y l| ≤ 2*ξ*((3/2:ℝ)^m - 1) := by
    intro m
    induction m with
    | zero =>
      intro _
      have : univ.filter (fun l : Fin n => n - 0 ≤ l.val) = ∅ := by
        apply Finset.filter_false_of_mem
        intro l _
        have := l.isLt
        omega
      rw [this]
      simp
    | succ m ih =>
      intro hm
      have ih' := ih (by omega)
      let k : Fin n := ⟨n - (m+1), by omega⟩
      have hset : univ.filter (fun l : Fin n => n - (m+1) ≤ l.val) =
          insert k (univ.filter (fun l : Fin n => n - m ≤ l.val)) := by
        ext l
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, k]
        constructor
        · intro hl
          by_cases hlk : l.val = n - (m+1)
          · left; exact Fin.ext hlk
          · right; omega
        · rintro (hl | hl)
          · rw [hl]
          · omega
      have hnot : k ∉ univ.filter (fun l : Fin n => n - m ≤ l.val) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, k]
        omega
      have hk := h k
      have hset2 : univ.filter (fun l : Fin n => k < l) =
          univ.filter (fun l : Fin n => n - m ≤ l.val) := by
        ext l
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, k, Fin.lt_def]
        omega
      rw [hset2] at hk
      rw [hset, Finset.sum_insert hnot]
      have hp : (3/2:ℝ)^(m+1) = (3/2)^m * (3/2) := pow_succ _ _
      nlinarith
  have hall := key n le_rfl
  have : univ.filter (fun l : Fin n => n - n ≤ l.val) = univ := by
    apply Finset.filter_true_of_mem
    intro l _
    omega
  rw [this] at hall
  have hpow : (0:ℝ) ≤ (3/2:ℝ)^n := by positivity
  nlinarith
section GS
variable {n : ℕ} (b g : Fin n → E n)
theorem inner_span_zero {k : Fin n} (horth : ∀ j k, j ≠ k → inner ℝ (g j) (g k) = 0)
    {s : Set (Fin n)} (hs : k ∉ s) {w : E n} (hw : w ∈ Submodule.span ℝ (g '' s)) :
    inner ℝ (w) (g k) = 0 := by
  obtain ⟨c, hc, f, rfl⟩ := (Submodule.mem_span_image_iff_exists_fun ℝ).mp hw
  rw [sum_inner]
  apply Finset.sum_eq_zero
  intro i _
  have hi : (i : Fin n) ∈ s := hc i.2
  rw [real_inner_smul_left, horth i k (fun h => hs (h ▸ hi)), mul_zero]
theorem inner_b_g_lt (horth : ∀ j k, j ≠ k → inner ℝ (g j) (g k) = 0)
    (hspan : ∀ k, b k - g k ∈ Submodule.span ℝ (g '' Set.Iio k))
    {l k : Fin n} (hlk : l < k) : inner ℝ (b l) (g k) = 0 := by
  have h1 := inner_span_zero g horth (s := Set.Iio l) (k := k)
    (fun h => lt_asymm hlk (Set.mem_Iio.mp h)) (hspan l)
  rw [inner_sub_left, horth l k (ne_of_lt hlk)] at h1
  linarith
theorem inner_b_g_self (horth : ∀ j k, j ≠ k → inner ℝ (g j) (g k) = 0)
    (hspan : ∀ k, b k - g k ∈ Submodule.span ℝ (g '' Set.Iio k)) (k : Fin n) :
    inner ℝ (b k) (g k) = ‖g k‖^2 := by
  have h1 := inner_span_zero g horth (s := Set.Iio k) (k := k)
    (fun h => lt_irrefl k (Set.mem_Iio.mp h)) (hspan k)
  rw [inner_sub_left, real_inner_self_eq_norm_sq] at h1
  linarith
theorem inner_comb (horth : ∀ j k, j ≠ k → inner ℝ (g j) (g k) = 0)
    (hspan : ∀ k, b k - g k ∈ Submodule.span ℝ (g '' Set.Iio k))
    (y : Fin n → ℝ) (k : Fin n) :
    inner ℝ (∑ j, y j • b j) (g k) =
      y k * ‖g k‖^2 + ∑ j ∈ univ.filter (fun j => k < j), y j * inner ℝ (b j) (g k) := by
  rw [sum_inner]
  simp only [real_inner_smul_left]
  rw [← Finset.sum_filter_add_sum_filter_not univ (fun j => k < j), add_comm]
  congr 1
  rw [Finset.sum_eq_single k]
  · rw [inner_b_g_self b g horth hspan]
  · intro j hj hjk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
    rw [inner_b_g_lt b g horth hspan (lt_of_le_of_ne hj hjk), mul_zero]
  · intro hk
    simp at hk
theorem coeff_bound (horth : ∀ j k, j ≠ k → inner ℝ (g j) (g k) = 0)
    (hspan : ∀ k, b k - g k ∈ Submodule.span ℝ (g '' Set.Iio k))
    (hg0 : ∀ k, g k ≠ 0)
    (hsize : ∀ j k : Fin n, j < k → |inner ℝ (b k) (g j)| ≤ 1/2 * ‖g j‖^2)
    (y : Fin n → ℝ) (ξ : ℝ) (hξ0 : 0 ≤ ξ)
    (hξ : ∀ k, |inner ℝ (∑ j, y j • b j) (g k)| ≤ ξ * ‖g k‖^2) :
    ∑ k, |y k| ≤ 2 * ξ * (3/2 : ℝ)^n := by
  apply coeff_recursion y ξ hξ0
  intro k
  have hpos : 0 < ‖g k‖^2 := by have := norm_pos_iff.mpr (hg0 k); positivity
  have he := inner_comb b g horth hspan y k
  have hsum : |∑ j ∈ univ.filter (fun j => k < j), y j * inner ℝ (b j) (g k)| ≤
      (1/2 * ‖g k‖^2) * ∑ l ∈ univ.filter (fun l => k < l), |y l| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hsize k j hj) (abs_nonneg _)
  have hyk : |y k| * ‖g k‖^2 ≤ ξ * ‖g k‖^2 +
      (1/2 * ‖g k‖^2) * ∑ l ∈ univ.filter (fun l => k < l), |y l| := by
    have h1 : y k * ‖g k‖^2 = inner ℝ (∑ j, y j • b j) (g k) -
        ∑ j ∈ univ.filter (fun j => k < j), y j * inner ℝ (b j) (g k) := by linarith
    have h2 : |y k| * ‖g k‖^2 = |y k * ‖g k‖^2| := by
      rw [abs_mul, abs_of_pos hpos]
    rw [h2, h1]
    exact (abs_sub _ _).trans (add_le_add (hξ k) hsum)
  have : |y k| * ‖g k‖^2 ≤ (ξ + 1/2 * ∑ l ∈ univ.filter (fun l => k < l), |y l|) * ‖g k‖^2 := by
    nlinarith
  exact le_of_mul_le_mul_right this hpos
theorem norm_ge_of_int (horth : ∀ j k, j ≠ k → inner ℝ (g j) (g k) = 0)
    (hspan : ∀ k, b k - g k ∈ Submodule.span ℝ (g '' Set.Iio k))
    (hg0 : ∀ k, g k ≠ 0)
    (y : Fin n → ℤ) (hy : y ≠ 0) :
    ∃ k, ‖g k‖ ≤ ‖∑ j, (y j : ℝ) • b j‖ := by
  classical
  have hne : (univ.filter (fun j => y j ≠ 0)).Nonempty := by
    by_contra hcon
    apply hy
    funext j
    by_contra hj
    exact hcon ⟨j, by simpa using hj⟩
  let k := (univ.filter (fun j => y j ≠ 0)).max' hne
  have hkmem := Finset.max'_mem _ hne
  have hyk : y k ≠ 0 := by simpa using hkmem
  have hzero : ∀ j, k < j → y j = 0 := by
    intro j hj
    by_contra hj0
    have : j ≤ k := Finset.le_max' _ j (by simp [hj0])
    exact absurd hj (not_lt.mpr this)
  refine ⟨k, ?_⟩
  have he := inner_comb b g horth hspan (fun j => (y j : ℝ)) k
  have hs : ∑ j ∈ univ.filter (fun j => k < j), (y j : ℝ) * inner ℝ (b j) (g k) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    rw [hzero j hj]; simp
  rw [hs, add_zero] at he
  have hpos : 0 < ‖g k‖ := norm_pos_iff.mpr (hg0 k)
  have hcs := abs_real_inner_le_norm (∑ j, (y j : ℝ) • b j) (g k)
  rw [he, abs_mul] at hcs
  have h1 : (1:ℝ) ≤ |(y k : ℝ)| := by
    have : (1:ℤ) ≤ |y k| := Int.one_le_abs hyk
    exact_mod_cast this
  have h2 : ‖g k‖ * ‖g k‖ ≤ ‖∑ j, (y j : ℝ) • b j‖ * ‖g k‖ := by
    rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ ‖g k‖^2)] at hcs
    nlinarith
  exact le_of_mul_le_mul_right h2 hpos
theorem inner_span_zero' {s : Set (Fin n)} {d w : E n}
    (hd : ∀ i ∈ s, inner ℝ (g i) d = 0) (hw : w ∈ Submodule.span ℝ (g '' s)) :
    inner ℝ w d = 0 := by
  obtain ⟨c, hc, f, rfl⟩ := (Submodule.mem_span_image_iff_exists_fun ℝ).mp hw
  rw [sum_inner]
  apply Finset.sum_eq_zero
  intro i _
  rw [real_inner_smul_left, hd i (hc i.2), mul_zero]
theorem gs_unique (g' : Fin n → E n)
    (horth : ∀ j k, j ≠ k → inner ℝ (g j) (g k) = 0)
    (hspan : ∀ k, b k - g k ∈ Submodule.span ℝ (g '' Set.Iio k))
    (horth' : ∀ j k, j ≠ k → inner ℝ (g' j) (g' k) = 0)
    (hspan' : ∀ k, b k - g' k ∈ Submodule.span ℝ (g' '' Set.Iio k)) : g = g' := by
  have key : ∀ m : ℕ, ∀ k : Fin n, k.val = m → g k = g' k := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro k hk
      have himg : g '' Set.Iio k = g' '' Set.Iio k := by
        apply Set.image_congr
        intro j hj
        exact ih j.val (by rw [← hk]; exact hj) j rfl
      have hd : g k - g' k ∈ Submodule.span ℝ (g '' Set.Iio k) := by
        have h1 := hspan' k
        rw [← himg] at h1
        have := Submodule.sub_mem _ h1 (hspan k)
        simpa using this
      have hzero : ∀ i ∈ Set.Iio k, inner ℝ (g i) (g k - g' k) = 0 := by
        intro i hi
        have hik : i ≠ k := ne_of_lt hi
        have hgi : g i = g' i := ih i.val (by rw [← hk]; exact hi) i rfl
        rw [inner_sub_right, horth i k hik]
        nth_rewrite 1 [hgi]
        rw [horth' i k hik, sub_zero]
      have hself := inner_span_zero' g hzero hd
      rw [real_inner_self_eq_norm_sq] at hself
      have : g k - g' k = 0 := by
        have h2 : ‖g k - g' k‖ = 0 := by
          have := sq_eq_zero_iff.mp hself
          exact this
        exact norm_eq_zero.mp h2
      exact sub_eq_zero.mp this
  funext k
  exact key k.val k rfl
end GS
section Lam
open RegevLWE.SmoothingLB
theorem lambda1_ge {n : ℕ} (L : Submodule ℤ (E n)) (a : ℝ) (hne : ∃ v ∈ L, v ≠ 0)
    (h : ∀ v ∈ L, v ≠ 0 → a ≤ ‖v‖) : a ≤ lambda1 L := by
  obtain ⟨v, hv, hv0⟩ := hne
  apply le_csInf ⟨‖v‖, (show ‖v‖ ∈ {r : ℝ | ∃ v ∈ L, v ≠ 0 ∧ ‖v‖ = r} from ⟨v, hv, hv0, rfl⟩)⟩
  rintro r ⟨w, hw, hw0, rfl⟩
  exact h w hw hw0
theorem lambda1_le {n : ℕ} (L : Submodule ℤ (E n)) (v : E n) (hv : v ∈ L) (hv0 : v ≠ 0) :
    lambda1 L ≤ ‖v‖ := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro r ⟨w, _, _, rfl⟩
    exact norm_nonneg _
  · exact (show ‖v‖ ∈ {r : ℝ | ∃ v ∈ L, v ≠ 0 ∧ ‖v‖ = r} from ⟨v, hv, hv0, rfl⟩)
def col {n : ℕ} (Bm : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) : E n :=
  WithLp.toLp 2 (fun i => Bm i j)
theorem comb_apply {n : ℕ} (Bm : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ) (i : Fin n) :
    (∑ j, y j • col Bm j).ofLp i = ∑ j, Bm i j * y j := by
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  simp [col, mul_comm]
theorem lattice_eq_col {n : ℕ} (Bm : Matrix (Fin n) (Fin n) ℝ) :
    lattice Bm = Submodule.span ℤ (Set.range (col Bm)) := rfl
theorem mem_lattice_iff {n : ℕ} (Bm : Matrix (Fin n) (Fin n) ℝ) (v : E n) :
    v ∈ lattice Bm ↔ ∃ c : Fin n → ℤ, ∑ j, ((c j : ℝ)) • col Bm j = v := by
  rw [lattice_eq_col, Submodule.mem_span_range_iff_exists_fun]
  simp only [Int.cast_smul_eq_zsmul]
theorem comb_mem {n : ℕ} (Bm : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℤ) :
    ∑ j, ((c j : ℝ)) • col Bm j ∈ lattice Bm := (mem_lattice_iff Bm _).mpr ⟨c, rfl⟩
theorem norm_le_sqrt_mul {n : ℕ} (x : E n) (a : ℝ) (ha : 0 ≤ a) (h : ∀ i, |x.ofLp i| ≤ a) :
    ‖x‖ ≤ Real.sqrt n * a := by
  rw [EuclideanSpace.norm_eq]
  have hs : ∑ i, ‖x i‖^2 ≤ n * a^2 := by
    calc ∑ i, ‖x i‖^2 ≤ ∑ _i : Fin n, a^2 := by
          apply Finset.sum_le_sum
          intro i _
          rw [Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2
      _ = n * a^2 := by simp
  calc Real.sqrt (∑ i, ‖x i‖^2) ≤ Real.sqrt (n * a^2) := Real.sqrt_le_sqrt hs
    _ = Real.sqrt n * a := by
      rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq ha]
theorem abs_apply_le_norm {n : ℕ} (x : E n) (i : Fin n) : |x.ofLp i| ≤ ‖x‖ := by
  have := PiLp.norm_apply_le x i
  simpa [Real.norm_eq_abs] using this
end Lam
end ChvatalOneHard398.SAT.L25
end
section
namespace ChvatalOneHard398.SAT.L25
open scoped BigOperators RealInnerProductSpace
open Finset RegevLWE.SmoothingLB
theorem comb_apply_int {n : ℕ} (M0 : Matrix (Fin n) (Fin n) ℤ) (y : Fin n → ℝ) (i : Fin n) :
    (∑ j, y j • col (fun a b => (M0 a b : ℝ)) j).ofLp i = ∑ j, (M0 i j : ℝ) * y j :=
  comb_apply _ y i
theorem round_core {n : ℕ} (hn : 0 < n) (Bm : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → E n)
    (horth : ∀ j k, j ≠ k → inner ℝ (g j) (g k) = 0)
    (hspan : ∀ k, col Bm k - g k ∈ Submodule.span ℝ (g '' Set.Iio k))
    (hg0 : ∀ k, g k ≠ 0)
    (hsize : ∀ j k : Fin n, j < k → |inner ℝ (col Bm k) (g j)| ≤ 1/2 * ‖g j‖^2)
    (hlov : ∀ k : Fin n, ‖g ⟨0, hn⟩‖^2 ≤ 2^(k : ℕ) * ‖g k‖^2)
    (τ s ν : ℝ) (hτ : 0 < τ) (hτle : ∀ k, τ ≤ ‖g k‖) (hτeq : ∃ k, ‖g k‖ = τ)
    (hs1 : 1 ≤ s * τ) (hs2 : s * τ ≤ 2) (hν : Real.sqrt n < ν)
    (t v0 : E n) (hβ : ∀ k, |inner ℝ (t - v0) (g k)| ≤ 1/2 * ‖g k‖^2)
    (M0 : Matrix (Fin n) (Fin n) ℤ)
    (hM : ∀ i j, |(M0 i j : ℝ) - ν * (3/2)^n * s * Bm i j| ≤ 1/2)
    (t' : Fin n → ℤ)
    (ht : ∀ i, |(t' i : ℝ) - ν * (3/2)^n * s * (t - v0).ofLp i| ≤ 1/2) :
    ν * (3/2 : ℝ)^n ≤ (ν * (3/2)^n * s) * lambda1 (lattice Bm) ∧
    (ν * (3/2)^n * s) * lambda1 (lattice Bm) ≤ ν * (3/2 : ℝ)^n * (2 : ℝ)^(((n : ℝ) + 1) / 2) ∧
    M0.det ≠ 0 ∧
    (1 - Real.sqrt n / ν) * (ν * (3/2)^n * s) * lambda1 (lattice Bm) ≤ lambda1 (zLattice M0) ∧
    ∀ (ystar : Fin n → ℤ) (vstar : E n),
      vstar = v0 + WithLp.toLp 2 (fun i => ∑ j, Bm i j * (ystar j : ℝ)) →
      ∀ i, |((t' i - ∑ j, M0 i j * ystar j : ℤ) : ℝ)| ≤
        (1 + 1/ν) * (ν * (3/2)^n * s) * ‖t - vstar‖ + 1/2 + 1/2 * (3/2 : ℝ)^n := by
  set S := ν * (3/2 : ℝ)^n * s with hS
  set lam := lambda1 (lattice Bm) with hlam
  have hsqrt0 : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
  have hν0 : 0 < ν := lt_of_le_of_lt hsqrt0 hν
  have hs0 : 0 < s := by
    by_contra h
    push Not at h
    nlinarith
  have hpow0 : (0:ℝ) < (3/2 : ℝ)^n := by positivity
  have hS0 : 0 < S := by positivity
  let z0 : Fin n := ⟨0, hn⟩
  have hb0 : col Bm z0 = g z0 := by
    have h := hspan z0
    have hempty : g '' Set.Iio z0 = ∅ := by
      apply Set.image_eq_empty.mpr
      apply Set.eq_empty_of_forall_notMem
      intro j hj
      have : j.val < 0 := hj
      omega
    rw [hempty, Submodule.span_empty, Submodule.mem_bot, sub_eq_zero] at h
    exact h
  have hb0ne : col Bm z0 ≠ 0 := by rw [hb0]; exact hg0 z0
  have hcol_mem : ∀ j, col Bm j ∈ lattice Bm := fun j =>
    Submodule.subset_span ⟨j, rfl⟩
  have hlow : ∀ v ∈ lattice Bm, v ≠ 0 → τ ≤ ‖v‖ := by
    intro v hv hv0
    obtain ⟨c, rfl⟩ := (mem_lattice_iff Bm v).mp hv
    have hc : c ≠ 0 := by
      rintro rfl
      apply hv0
      simp
    obtain ⟨k, hk⟩ := norm_ge_of_int (col Bm) g horth hspan hg0 c hc
    exact (hτle k).trans hk
  have hlamlow : τ ≤ lam := lambda1_ge _ τ ⟨_, hcol_mem z0, hb0ne⟩ hlow
  have hlamup : lam ≤ ‖g z0‖ := by
    rw [← hb0]; exact lambda1_le _ _ (hcol_mem z0) hb0ne
  have hlam0 : 0 < lam := lt_of_lt_of_le hτ hlamlow
  have hg0sq : ‖g z0‖^2 ≤ 2^(n-1) * τ^2 := by
    obtain ⟨k, hk⟩ := hτeq
    have h1 := hlov k
    rw [hk] at h1
    have h2 : (2:ℝ)^(k:ℕ) ≤ 2^(n-1) := pow_le_pow_right₀ (by norm_num) (by omega)
    nlinarith [sq_nonneg τ]
  have hslam_sq : (s * lam)^2 ≤ 2^(n+1) := by
    have h1 : (s * lam)^2 ≤ s^2 * ‖g z0‖^2 := by
      rw [mul_pow]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg s)
      exact pow_le_pow_left₀ hlam0.le hlamup 2
    have h2 : s^2 * ‖g z0‖^2 ≤ s^2 * (2^(n-1) * τ^2) :=
      mul_le_mul_of_nonneg_left hg0sq (sq_nonneg s)
    have h3 : (s * τ)^2 ≤ 4 := by nlinarith
    have h4 : (2:ℝ)^(n+1) = 4 * 2^(n-1) := by
      rw [show n + 1 = (n - 1) + 2 by omega, pow_add]; ring
    nlinarith [pow_pos (by norm_num : (0:ℝ) < 2) (n-1)]
  have hrpow : (2 : ℝ)^(((n : ℝ) + 1) / 2) = Real.sqrt (2^(n+1)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1
    push_cast
    ring
  have hslam_up : s * lam ≤ (2 : ℝ)^(((n : ℝ) + 1) / 2) := by
    rw [hrpow]
    apply Real.le_sqrt_of_sq_le hslam_sq
  have hcoef : ∀ y : Fin n → ℝ, ∑ k, |y k| ≤ 2 * (‖∑ j, y j • col Bm j‖ / τ) * (3/2 : ℝ)^n := by
    intro y
    apply coeff_bound (col Bm) g horth hspan hg0 hsize y _ (by positivity)
    intro k
    have hgk := hτle k
    have hcs := abs_real_inner_le_norm (∑ j, y j • col Bm j) (g k)
    have hgk0 : 0 ≤ ‖g k‖ := norm_nonneg _
    have hv0 : 0 ≤ ‖∑ j, y j • col Bm j‖ := norm_nonneg _
    calc |inner ℝ (∑ j, y j • col Bm j) (g k)| ≤ ‖∑ j, y j • col Bm j‖ * ‖g k‖ := hcs
      _ = (‖∑ j, y j • col Bm j‖ / τ) * (τ * ‖g k‖) := by field_simp
      _ ≤ (‖∑ j, y j • col Bm j‖ / τ) * ‖g k‖^2 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          nlinarith
  have hMy : ∀ y : Fin n → ℤ, y ≠ 0 →
      (1 - Real.sqrt n / ν) * S * lam ≤ ‖∑ j, (y j : ℝ) • col (fun a b => (M0 a b : ℝ)) j‖ := by
    intro y hy
    set v := ∑ j, (y j : ℝ) • col Bm j with hv
    set w := ∑ j, (y j : ℝ) • col (fun a b => (M0 a b : ℝ)) j with hw
    have hvmem : v ∈ lattice Bm := comb_mem Bm y
    have hvτ : τ ≤ ‖v‖ := by
      obtain ⟨k, hk⟩ := norm_ge_of_int (col Bm) g horth hspan hg0 y hy
      exact (hτle k).trans hk
    have hv0 : v ≠ 0 := by
      intro h; rw [h, norm_zero] at hvτ; linarith
    have hvlam : lam ≤ ‖v‖ := lambda1_le _ _ hvmem hv0
    have hy1 := hcoef (fun j => (y j : ℝ))
    have hdiff : ‖w - S • v‖ ≤ Real.sqrt n * (1/2 * ∑ j, |(y j : ℝ)|) := by
      apply norm_le_sqrt_mul _ _ (by positivity)
      intro i
      have he : (w - S • v).ofLp i = ∑ j, ((M0 i j : ℝ) - S * Bm i j) * (y j : ℝ) := by
        simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        rw [hw, hv, comb_apply_int, comb_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro j _
        ring
      rw [he, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
      intro j _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hM i j) (abs_nonneg _)
    have hkey : Real.sqrt n * (1/2 * ∑ j, |(y j : ℝ)|) ≤ Real.sqrt n / ν * S * ‖v‖ := by
      have h1 : 1/2 * ∑ j, |(y j : ℝ)| ≤ (3/2 : ℝ)^n * ‖v‖ / τ := by
        have := hy1
        have : 2 * (‖v‖ / τ) * (3/2 : ℝ)^n = 2 * ((3/2 : ℝ)^n * ‖v‖ / τ) := by ring
        linarith
      have h2 : (3/2 : ℝ)^n * ‖v‖ / τ ≤ (3/2 : ℝ)^n * ‖v‖ * s := by
        rw [div_le_iff₀ hτ]
        have : 0 ≤ (3/2 : ℝ)^n * ‖v‖ := by positivity
        nlinarith
      have h3 : Real.sqrt n / ν * S * ‖v‖ = Real.sqrt n * ((3/2 : ℝ)^n * ‖v‖ * s) := by
        rw [hS]; field_simp
      rw [h3]
      exact mul_le_mul_of_nonneg_left (h1.trans h2) hsqrt0
    have htri : S * ‖v‖ ≤ ‖w‖ + ‖w - S • v‖ := by
      have := norm_sub_le w (w - S • v)
      rw [sub_sub_cancel, norm_smul, Real.norm_eq_abs, abs_of_pos hS0] at this
      linarith
    have hfac : 0 ≤ 1 - Real.sqrt n / ν := by
      rw [sub_nonneg, div_le_one hν0]; exact hν.le
    calc (1 - Real.sqrt n / ν) * S * lam ≤ (1 - Real.sqrt n / ν) * S * ‖v‖ := by
          apply mul_le_mul_of_nonneg_left hvlam; positivity
      _ = S * ‖v‖ - Real.sqrt n / ν * S * ‖v‖ := by ring
      _ ≤ ‖w‖ := by linarith
  have hfacpos : 0 < (1 - Real.sqrt n / ν) * S * lam := by
    have : 0 < 1 - Real.sqrt n / ν := by
      rw [sub_pos, div_lt_one hν0]; exact hν
    positivity
  have hcolM_apply : ∀ y : Fin n → ℤ, ∀ i, (∑ j, (y j : ℝ) • col (fun a b => (M0 a b : ℝ)) j).ofLp i =
      ((M0.mulVec y) i : ℝ) := by
    intro y i
    rw [comb_apply_int]
    simp [Matrix.mulVec, dotProduct]
  have hdet : M0.det ≠ 0 := by
    intro h0
    obtain ⟨y, hy, hmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have h1 := hMy y hy
    have h2 : ∑ j, (y j : ℝ) • col (fun a b => (M0 a b : ℝ)) j = 0 := by
      ext i
      rw [hcolM_apply, hmul]
      simp
    rw [h2, norm_zero] at h1
    linarith
  refine ⟨?_, ?_, hdet, ?_, ?_⟩
  · have : 1 ≤ s * lam := hs1.trans (mul_le_mul_of_nonneg_left hlamlow hs0.le)
    have h := mul_le_mul_of_nonneg_left this (le_of_lt (mul_pos hν0 hpow0))
    calc ν * (3/2 : ℝ)^n = ν * (3/2)^n * 1 := by ring
      _ ≤ ν * (3/2)^n * (s * lam) := h
      _ = S * lam := by rw [hS]; ring
  · have h := mul_le_mul_of_nonneg_left hslam_up (le_of_lt (mul_pos hν0 hpow0))
    calc S * lam = ν * (3/2)^n * (s * lam) := by rw [hS]; ring
      _ ≤ _ := h
  · apply lambda1_ge
    · let y0 : Fin n → ℤ := Pi.single z0 1
      have hy0 : y0 ≠ 0 := by
        intro h
        have := congrFun h z0
        simp [y0] at this
      refine ⟨∑ j, (y0 j : ℝ) • col (fun a b => (M0 a b : ℝ)) j, comb_mem _ y0, ?_⟩
      intro h
      have := hMy y0 hy0
      rw [h, norm_zero] at this
      linarith
    · intro v hv hv0
      obtain ⟨c, rfl⟩ := (mem_lattice_iff _ v).mp hv
      have hc : c ≠ 0 := by
        rintro rfl; apply hv0; simp
      exact hMy c hc
  · intro ystar vstar hvstar i
    set w := ∑ j, (ystar j : ℝ) • col Bm j with hw
    have hwv : w = vstar - v0 := by
      rw [hvstar, add_sub_cancel_left]
      ext k
      rw [hw, comb_apply]
    set ρ := ‖t - vstar‖ with hρ
    have hρ0 : 0 ≤ ρ := norm_nonneg _
    have hy1 : ∑ k, |(ystar k : ℝ)| ≤ 2 * (1/2 + ρ / τ) * (3/2 : ℝ)^n := by
      apply coeff_bound (col Bm) g horth hspan hg0 hsize _ _ (by positivity)
      intro k
      have hsplit : w = (t - v0) - (t - vstar) := by rw [hwv]; abel
      rw [← hw, hsplit, inner_sub_left]
      have h1 := hβ k
      have h2 := abs_real_inner_le_norm (t - vstar) (g k)
      have hgk := hτle k
      have hgk0 : 0 < ‖g k‖ := lt_of_lt_of_le hτ hgk
      have h3 : ρ * ‖g k‖ ≤ ρ / τ * ‖g k‖^2 := by
        have : ρ * ‖g k‖ = ρ / τ * (τ * ‖g k‖) := by field_simp
        rw [this]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        nlinarith
      calc |inner ℝ (t - v0) (g k) - inner ℝ (t - vstar) (g k)|
          ≤ |inner ℝ (t - v0) (g k)| + |inner ℝ (t - vstar) (g k)| := abs_sub _ _
        _ ≤ 1/2 * ‖g k‖^2 + ρ / τ * ‖g k‖^2 := by
            apply add_le_add h1 (h2.trans h3)
        _ = (1/2 + ρ / τ) * ‖g k‖^2 := by ring
    have hcoord : (t - v0).ofLp i - w.ofLp i = (t - vstar).ofLp i := by
      rw [hwv]; simp
    have hwi : w.ofLp i = ∑ j, Bm i j * (ystar j : ℝ) := by rw [hw, comb_apply]
    have hsum : ∑ j, (S * Bm i j - (M0 i j : ℝ)) * (ystar j : ℝ) =
        S * ∑ j, Bm i j * (ystar j : ℝ) - ∑ j, (M0 i j : ℝ) * (ystar j : ℝ) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    set A := (t' i : ℝ) - S * (t - v0).ofLp i with hA
    set B := S * (t - vstar).ofLp i with hB
    set C := ∑ j, (S * Bm i j - (M0 i j : ℝ)) * (ystar j : ℝ) with hC
    have hcast : ((t' i - ∑ j, M0 i j * ystar j : ℤ) : ℝ) = A + B + C := by
      push_cast
      linear_combination -hA - hB - hC - hsum + S * hcoord + S * hwi
    have hE : |C| ≤ 1/2 * ∑ j, |(ystar j : ℝ)| := by
      rw [hC, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
      intro j _
      rw [abs_mul, abs_sub_comm]
      exact mul_le_mul_of_nonneg_right (hM i j) (abs_nonneg _)
    have hti : |B| ≤ S * ρ := by
      rw [hB, abs_mul, abs_of_pos hS0]
      exact mul_le_mul_of_nonneg_left (abs_apply_le_norm _ i) hS0.le
    have hrt : (3/2 : ℝ)^n * ρ / τ ≤ S * ρ / ν := by
      rw [div_le_div_iff₀ hτ hν0]
      have h1 := mul_le_mul_of_nonneg_left hs1 (by positivity : 0 ≤ ν * (3/2 : ℝ)^n * ρ)
      have e : S * ρ * τ = ν * (3/2 : ℝ)^n * ρ * (s * τ) := by rw [hS]; ring
      rw [e]
      linarith
    have h3 : 1/2 * ∑ j, |(ystar j : ℝ)| ≤ 1/2 * (2 * (1/2 + ρ / τ) * (3/2 : ℝ)^n) := by
      linarith
    have hAbs : |A + B + C| ≤ |A| + |B| + |C| := abs_add_three A B C
    have hsum2 : |A| + |B| + |C| ≤ 1/2 + S * ρ + 1/2 * (2 * (1/2 + ρ / τ) * (3/2 : ℝ)^n) :=
      add_le_add (add_le_add (ht i) hti) (hE.trans h3)
    have e1 : (1 + 1/ν) * S * ρ = S * ρ + S * ρ / ν := by field_simp
    have e2 : 1/2 * (2 * (1/2 + ρ / τ) * (3/2 : ℝ)^n) = 1/2 * (3/2 : ℝ)^n + (3/2 : ℝ)^n * ρ / τ := by
      field_simp
    have hfin : 1/2 + S * ρ + 1/2 * (2 * (1/2 + ρ / τ) * (3/2 : ℝ)^n) ≤
        (1 + 1/ν) * S * ρ + 1/2 + 1/2 * (3/2 : ℝ)^n := by linarith
    exact (le_of_eq (congrArg abs hcast)).trans (hAbs.trans (hsum2.trans hfin))
end ChvatalOneHard398.SAT.L25
end
section
namespace ChvatalOneHard398.SAT.L25
open scoped BigOperators RealInnerProductSpace
open Finset
section GramCramer
variable {n : ℕ} (C : Matrix (Fin n) (Fin n) ℤ)
def gram (k : ℕ) (hk : k ≤ n) : Matrix (Fin k) (Fin k) ℤ :=
  fun a b => ∑ i, C i (Fin.castLE hk a) * C i (Fin.castLE hk b)
def rvec (k : Fin n) : Fin k.val → ℤ :=
  fun a => ∑ i, C i (Fin.castLE k.isLt.le a) * C i k
def kap (k : Fin n) (a : Fin k.val) : ℚ :=
  ((Matrix.cramer (gram C k.val k.isLt.le) (rvec C k) a : ℤ) : ℚ) /
    ((gram C k.val k.isLt.le).det : ℚ)
def gsv (k : Fin n) : Fin n → ℚ :=
  fun i => (C i k : ℚ) - ∑ a : Fin k.val, kap C k a * (C i (Fin.castLE k.isLt.le a) : ℚ)
theorem sum_castLE {k : ℕ} (hk : k ≤ n) (f : Fin n → ℤ) (x : Fin k → ℤ) :
    ∑ j : Fin n, f j * (fun j : Fin n => if h : j.val < k then x ⟨j.val, h⟩ else 0) j =
      ∑ a : Fin k, f (Fin.castLE hk a) * x a := by
  have hsub : (Finset.univ.map (Fin.castLEEmb hk)) ⊆ (Finset.univ : Finset (Fin n)) :=
    fun j _ => Finset.mem_univ _
  rw [← Finset.sum_subset hsub, Finset.sum_map]
  · apply Finset.sum_congr rfl
    intro a _
    simp [Fin.castLEEmb]
  · intro j _ hj
    have : ¬ j.val < k := by
      intro hlt
      apply hj
      rw [Finset.mem_map]
      exact ⟨⟨j.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
    simp [this]
theorem gram_det_ne_zero (hC : C.det ≠ 0) (k : ℕ) (hk : k ≤ n) :
    (gram C k hk).det ≠ 0 := by
  intro h
  obtain ⟨x, hx0, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  let x' : Fin n → ℤ := fun j => if h : j.val < k then x ⟨j.val, h⟩ else 0
  have hx'0 : x' ≠ 0 := by
    intro h0
    apply hx0
    funext a
    have := congrFun h0 (Fin.castLE hk a)
    simpa [x', a.isLt] using this
  apply hC
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨x', hx'0, ?_⟩
  have hw : ∀ i, (C.mulVec x') i = ∑ a : Fin k, C i (Fin.castLE hk a) * x a := by
    intro i
    simp only [Matrix.mulVec, dotProduct]
    exact sum_castLE hk (fun j => C i j) x
  have hsq : ∑ i, ((C.mulVec x') i)^2 = 0 := by
    have e1 : ∑ i, ((C.mulVec x') i)^2 =
        ∑ a : Fin k, x a * ∑ b : Fin k, gram C k hk a b * x b := by
      simp only [hw, sq, gram, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [e1]
    apply Finset.sum_eq_zero
    intro a _
    have := congrFun hx a
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at this
    rw [this, mul_zero]
  funext i
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ((C.mulVec x') i))).mp hsq i
    (Finset.mem_univ _)
  simpa using h0
theorem gram_symm (k : ℕ) (hk : k ≤ n) (a b : Fin k) : gram C k hk a b = gram C k hk b a := by
  simp only [gram]
  apply Finset.sum_congr rfl
  intro i _
  ring
theorem gram_kap (hC : C.det ≠ 0) (k : Fin n) (a : Fin k.val) :
    ∑ b : Fin k.val, (gram C k.val k.isLt.le a b : ℚ) * kap C k b = (rvec C k a : ℚ) := by
  have hD := gram_det_ne_zero C hC k.val k.isLt.le
  have hm := congrFun (Matrix.mulVec_cramer (gram C k.val k.isLt.le) (rvec C k)) a
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hm
  have hq := congrArg (fun z : ℤ => (z : ℚ)) hm
  simp only [Int.cast_sum, Int.cast_mul] at hq
  simp only [kap, mul_div_assoc', ← Finset.sum_div]
  rw [hq]
  field_simp
theorem gsv_orth_col (hC : C.det ≠ 0) (k : Fin n) (a : Fin k.val) :
    ∑ i, gsv C k i * (C i (Fin.castLE k.isLt.le a) : ℚ) = 0 := by
  have h := gram_kap C hC k a
  simp only [gsv, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
  have e1 : ∑ i, (C i k : ℚ) * (C i (Fin.castLE k.isLt.le a) : ℚ) = (rvec C k a : ℚ) := by
    simp only [rvec]; push_cast
    apply Finset.sum_congr rfl; intro i _; ring
  have e2 : ∑ i, ∑ b : Fin k.val, kap C k b * (C i (Fin.castLE k.isLt.le b) : ℚ) *
      (C i (Fin.castLE k.isLt.le a) : ℚ) =
      ∑ b : Fin k.val, (gram C k.val k.isLt.le a b : ℚ) * kap C k b := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    simp only [gram]; push_cast
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro i _; ring
  rw [e1, e2, h, sub_self]
def qv (v : Fin n → ℚ) : E n := WithLp.toLp 2 (fun i => (v i : ℝ))
theorem qv_inner (u v : Fin n → ℚ) : inner ℝ (qv u) (qv v) = ((∑ i, u i * v i : ℚ) : ℝ) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [qv, dotProduct, star_trivial]
  push_cast
  apply Finset.sum_congr rfl; intro i _; ring
def cq (k : Fin n) : Fin n → ℚ := fun i => (C i k : ℚ)
theorem gsv_orth (hC : C.det ≠ 0) (j k : Fin n) (hjk : j ≠ k) :
    inner ℝ (qv (gsv C j)) (qv (gsv C k)) = 0 := by
  have key : ∀ j k : Fin n, j < k → ∑ i, gsv C k i * gsv C j i = 0 := by
    intro j k hjk
    have hcol : ∀ b : Fin n, b.val < k.val → ∑ i, gsv C k i * (C i b : ℚ) = 0 := by
      intro b hb
      have := gsv_orth_col C hC k ⟨b.val, hb⟩
      simpa using this
    have e : ∑ i, gsv C k i * gsv C j i = ∑ i, gsv C k i * (C i j : ℚ) -
        ∑ a : Fin j.val, kap C j a * ∑ i, gsv C k i * (C i (Fin.castLE j.isLt.le a) : ℚ) := by
      simp only [gsv, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro i _
      ring
    rw [e, hcol j hjk]
    rw [Finset.sum_eq_zero]
    · ring
    intro a _
    rw [hcol (Fin.castLE j.isLt.le a) (by simp; omega), mul_zero]
  rw [qv_inner]
  rcases lt_or_gt_of_ne hjk with h | h
  · rw [show (∑ i, gsv C j i * gsv C k i) = ∑ i, gsv C k i * gsv C j i from
      Finset.sum_congr rfl (fun i _ => mul_comm _ _), key j k h]; simp
  · rw [key k j h]; simp
theorem gsv_span (hC : C.det ≠ 0) (k : Fin n) :
    qv (cq C k) - qv (gsv C k) ∈ Submodule.span ℝ ((fun j => qv (gsv C j)) '' Set.Iio k) := by
  have hcol : ∀ m : ℕ, ∀ j : Fin n, j.val = m →
      qv (cq C j) ∈ Submodule.span ℝ ((fun j => qv (gsv C j)) '' Set.Iic j) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro j hj
      have he : qv (cq C j) = qv (gsv C j) +
          ∑ a : Fin j.val, (kap C j a : ℝ) • qv (cq C (Fin.castLE j.isLt.le a)) := by
        ext i
        simp only [qv, cq, gsv, WithLp.ofLp_add, WithLp.ofLp_sum, WithLp.ofLp_smul,
          Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_toLp]
        push_cast
        try ring
      rw [he]
      apply Submodule.add_mem
      · exact Submodule.subset_span ⟨j, Set.mem_Iic.mpr le_rfl, rfl⟩
      · apply Submodule.sum_mem
        intro a _
        apply Submodule.smul_mem
        have hlt : (Fin.castLE j.isLt.le a).val < m := by simp; omega
        have h1 := ih _ hlt (Fin.castLE j.isLt.le a) rfl
        refine Submodule.span_mono ?_ h1
        apply Set.image_mono
        intro l hl
        simp only [Set.mem_Iic] at hl ⊢
        exact hl.trans (le_of_lt (by rw [Fin.lt_def]; simp))
  have he : qv (cq C k) - qv (gsv C k) =
      ∑ a : Fin k.val, (kap C k a : ℝ) • qv (cq C (Fin.castLE k.isLt.le a)) := by
    ext i
    simp only [qv, cq, gsv, WithLp.ofLp_sub, WithLp.ofLp_sum, WithLp.ofLp_smul,
      Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_toLp]
    push_cast
    try ring
  rw [he]
  apply Submodule.sum_mem
  intro a _
  apply Submodule.smul_mem
  have h1 := hcol _ (Fin.castLE k.isLt.le a) rfl
  refine Submodule.span_mono ?_ h1
  apply Set.image_mono
  intro l hl
  simp only [Set.mem_Iic, Set.mem_Iio] at hl ⊢
  exact lt_of_le_of_lt hl (by rw [Fin.lt_def]; simp)
end GramCramer
end ChvatalOneHard398.SAT.L25
end
section
namespace ChvatalOneHard398.SAT.L25
open scoped BigOperators
open Finset
def rnd (q : ℚ) : ℤ := ⌊q + 1/2⌋
theorem rnd_spec (q : ℚ) : |(rnd q : ℚ) - q| ≤ 1/2 := by
  unfold rnd
  have h1 := Int.floor_le (q + 1/2)
  have h2 := Int.lt_floor_add_one (q + 1/2)
  rw [abs_le]; constructor <;> linarith
def clampZ (K : ℚ) (z : ℤ) : ℤ := if ((|z| : ℤ) : ℚ) ≤ K then z else 0
theorem count_downclosed (P : ℕ → Prop) [DecidablePred P]
    (hdown : ∀ i j, i ≤ j → P j → P i) (M : ℕ) (hM : ¬ P M) :
    ∀ j, P j ↔ j < ((List.range M).filter (fun j => decide (P j))).length := by
  induction M with
  | zero =>
    intro j
    simp only [List.range_zero, List.filter_nil, List.length_nil, Nat.not_lt_zero, iff_false]
    exact fun hj => hM (hdown 0 j (Nat.zero_le _) hj)
  | succ M ih =>
    rw [List.range_succ, List.filter_append]
    by_cases hPM : P M
    · have hall : (List.range M).filter (fun j => decide (P j)) = List.range M := by
        rw [List.filter_eq_self]
        intro j hj
        simp only [decide_eq_true_eq]
        exact hdown j M (le_of_lt (List.mem_range.mp hj)) hPM
      rw [hall]
      simp only [List.filter_cons, List.filter_nil, hPM, decide_true, ite_true,
        List.length_append, List.length_range, List.length_cons, List.length_nil]
      intro j
      constructor
      · intro hj
        by_contra hc
        exact hM (hdown (M+1) j (by omega) hj)
      · intro hj
        exact hdown j M (by omega) hPM
    · have := ih hPM
      simp only [List.filter_cons, List.filter_nil, hPM, decide_false]
      simpa using this
def kUp (q : ℚ) : ℕ :=
  ((List.range (Nat.size q.num.natAbs)).filter (fun j => decide ((4:ℚ)^(j+1) ≤ q))).length
def kDown (q : ℚ) : ℕ :=
  ((List.range (Nat.size q.den + 1)).filter (fun j => decide ((4:ℚ)^j * q < 1))).length
def kk (q : ℚ) : ℤ := if 1 ≤ q then -(kUp q : ℤ) else (kDown q : ℤ)
theorem four_pow_ge (m : ℕ) : (2:ℚ)^m ≤ 4^m := by
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) m
theorem kk_spec (q : ℚ) (hq : 0 < q) :
    1 ≤ (4:ℚ)^(kk q) * q ∧ (4:ℚ)^(kk q) * q < 4 := by
  unfold kk
  split_ifs with h1
  · 
    have hdown : ∀ i j, i ≤ j → (4:ℚ)^(j+1) ≤ q → (4:ℚ)^(i+1) ≤ q := by
      intro i j hij hj
      exact le_trans (pow_le_pow_right₀ (by norm_num) (by omega)) hj
    have hnum : q ≤ (q.num.natAbs : ℚ) := by
      have hpos : 0 < q.num := Rat.num_pos.mpr hq
      have h := Rat.num_div_den q
      have hd : (1:ℚ) ≤ q.den := by exact_mod_cast q.den_pos
      have : (q.num.natAbs : ℚ) = (q.num : ℚ) := by
        rw [Nat.cast_natAbs, Int.cast_abs, abs_of_pos (by exact_mod_cast hpos)]
      rw [this]
      nth_rewrite 1 [← h]
      rw [div_le_iff₀ (by positivity)]
      have : (0:ℚ) < q.num := by exact_mod_cast hpos
      nlinarith
    have hM : ¬ (4:ℚ)^(Nat.size q.num.natAbs + 1) ≤ q := by
      intro h
      have h2 : (q.num.natAbs : ℚ) < 2^(Nat.size q.num.natAbs) := by
        exact_mod_cast Nat.lt_size_self _
      have h3 := four_pow_ge (Nat.size q.num.natAbs + 1)
      have h4 : (2:ℚ)^(Nat.size q.num.natAbs) ≤ 2^(Nat.size q.num.natAbs + 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    have hc := count_downclosed (fun j => (4:ℚ)^(j+1) ≤ q) hdown _ hM
    set c := kUp q with hcdef
    have hc' : ∀ j, (4:ℚ)^(j+1) ≤ q ↔ j < c := hc
    rw [zpow_neg, zpow_natCast]
    have h4c : (0:ℚ) < 4^c := by positivity
    constructor
    · rw [inv_mul_eq_div, le_div_iff₀ h4c, one_mul]
      rcases Nat.eq_zero_or_pos c with h0 | hpos
      · rw [h0]; simpa using h1
      · have := (hc' (c-1)).mpr (by omega)
        rwa [show c - 1 + 1 = c by omega] at this
    · rw [inv_mul_eq_div, div_lt_iff₀ h4c]
      have := (hc' c).not.mpr (lt_irrefl c)
      push Not at this
      calc q < 4^(c+1) := this
        _ = 4 * 4^c := by ring
  · 
    push Not at h1
    have hdown : ∀ i j, i ≤ j → (4:ℚ)^j * q < 1 → (4:ℚ)^i * q < 1 := by
      intro i j hij hj
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hij)
        hq.le) hj
    have hM : ¬ (4:ℚ)^(Nat.size q.den + 1) * q < 1 := by
      intro h
      have hpos : 0 < q.num := Rat.num_pos.mpr hq
      have hq' : (1:ℚ) / q.den ≤ q := by
        have h := Rat.num_div_den q
        nth_rewrite 2 [← h]
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact_mod_cast hpos
      have h2 : (q.den : ℚ) < 2^(Nat.size q.den) := by exact_mod_cast Nat.lt_size_self _
      have h3 := four_pow_ge (Nat.size q.den + 1)
      have h4 : (2:ℚ)^(Nat.size q.den) ≤ 2^(Nat.size q.den + 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have hd : (0:ℚ) < q.den := by exact_mod_cast q.den_pos
      have h5 : (4:ℚ)^(Nat.size q.den + 1) * (1 / q.den) ≤ (4:ℚ)^(Nat.size q.den + 1) * q :=
        mul_le_mul_of_nonneg_left hq' (by positivity)
      have h6 : (1:ℚ) ≤ (4:ℚ)^(Nat.size q.den + 1) * (1 / q.den) := by
        rw [mul_one_div, le_div_iff₀ hd, one_mul]
        linarith
      linarith
    have hc := count_downclosed (fun j => (4:ℚ)^j * q < 1) hdown _ hM
    set c := kDown q with hcdef
    have hc' : ∀ j, (4:ℚ)^j * q < 1 ↔ j < c := hc
    have hcpos : 0 < c := (hc' 0).mp (by simpa using h1)
    rw [zpow_natCast]
    constructor
    · have := (hc' c).not.mpr (lt_irrefl c)
      push Not at this
      exact this
    · have := (hc' (c-1)).mpr (by omega)
      calc (4:ℚ)^c * q = 4 * ((4:ℚ)^(c-1) * q) := by
            rw [← mul_assoc, ← pow_succ']; congr 2; omega
        _ < 4 * 1 := by linarith
        _ = 4 := by ring
def minFold (x : ℚ) (l : List ℚ) : ℚ := l.foldl min x
theorem minFold_spec (x : ℚ) (l : List ℚ) :
    minFold x l ≤ x ∧ (∀ y ∈ l, minFold x l ≤ y) ∧ (minFold x l = x ∨ minFold x l ∈ l) := by
  induction l generalizing x with
  | nil => simp [minFold]
  | cons a l ih =>
    have h := ih (min x a)
    simp only [minFold, List.foldl_cons] at h ⊢
    refine ⟨h.1.trans (min_le_left _ _), ?_, ?_⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact h.1.trans (min_le_right _ _)
      · exact h.2.1 y hy
    · rcases h.2.2 with h' | h'
      · rcases min_choice x a with hm | hm
        · left; rw [h', hm]
        · right; rw [h', hm]; exact List.mem_cons_self
      · right; exact List.mem_cons_of_mem _ h'
def tau2 {n : ℕ} (N : Fin n → ℚ) : ℚ :=
  minFold (if h : 0 < n then N ⟨0, h⟩ else 1) ((List.finRange n).map N)
theorem tau2_spec {n : ℕ} (hn : 0 < n) (N : Fin n → ℚ) :
    (∀ k, tau2 N ≤ N k) ∧ ∃ k, tau2 N = N k := by
  have h := minFold_spec (if h : 0 < n then N ⟨0, h⟩ else 1) ((List.finRange n).map N)
  unfold tau2
  refine ⟨fun k => h.2.1 _ (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩), ?_⟩
  rcases h.2.2 with h' | h'
  · exact ⟨⟨0, hn⟩, by rw [h']; simp [hn]⟩
  · obtain ⟨k, _, hk⟩ := List.mem_map.mp h'
    exact ⟨k, hk.symm⟩
end ChvatalOneHard398.SAT.L25
end
section
namespace ChvatalOneHard398.SAT.L25
open scoped BigOperators
open Finset
def ylist (n : ℕ) (α' : ℕ → ℚ) (μ' : ℕ → ℕ → ℚ) (K : ℚ) : ℕ → List ℤ
  | 0 => []
  | m+1 =>
    clampZ K (rnd (α' (n-(m+1)) - ((List.range m).map (fun i =>
      μ' (n-(m+1)+1+i) (n-(m+1)) * (((ylist n α' μ' K m).getD i 0 : ℤ) : ℚ))).sum)) ::
      ylist n α' μ' K m
def ycoef (n : ℕ) (α' : ℕ → ℚ) (μ' : ℕ → ℕ → ℚ) (K : ℚ) (k : ℕ) : ℤ :=
  (ylist n α' μ' K n).getD k 0
section
variable (n : ℕ) (α' : ℕ → ℚ) (μ' : ℕ → ℕ → ℚ) (K : ℚ)
theorem lsum_eq (f : ℕ → ℚ) (m : ℕ) :
    ((List.range m).map f).sum = ∑ i ∈ Finset.range m, f i := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp
theorem ylist_length (m : ℕ) : (ylist n α' μ' K m).length = m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [ylist, ih]
theorem ylist_drop (m j : ℕ) (hj : j ≤ m) :
    (ylist n α' μ' K m).drop j = ylist n α' μ' K (m - j) := by
  induction j generalizing m with
  | zero => simp
  | succ j ih =>
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [ylist, List.drop_succ_cons, ih m' (by omega), show m' + 1 - (j + 1) = m' - j by omega]
theorem ylist_getD (m i : ℕ) (hm : m ≤ n) :
    (ylist n α' μ' K m).getD i 0 = ycoef n α' μ' K (n - m + i) := by
  have h := ylist_drop n α' μ' K n (n - m) (by omega)
  rw [show n - (n - m) = m by omega] at h
  rw [← h]; unfold ycoef
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]
theorem ycoef_rec (k : ℕ) (hk : k < n) :
    ycoef n α' μ' K k = clampZ K (rnd (α' k - ((List.range (n - k - 1)).map (fun i =>
      μ' (k+1+i) k * ((ycoef n α' μ' K (k+1+i) : ℤ) : ℚ))).sum)) := by
  have h1 : (ylist n α' μ' K n).drop k = ylist n α' μ' K (n - k) :=
    ylist_drop n α' μ' K n k hk.le
  have h2 : ycoef n α' μ' K k = (ylist n α' μ' K (n - k)).getD 0 0 := by
    rw [← h1]; unfold ycoef
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]
    simp
  rw [h2, show n - k = (n - k - 1) + 1 by omega, ylist]
  simp only [List.getD_cons_zero]
  have hk' : n - (n - k - 1 + 1) = k := by omega
  rw [hk', show n - k - 1 + 1 - 1 = n - k - 1 by omega]
  have hs : (List.map (fun i => μ' (k + 1 + i) k * (((ylist n α' μ' K (n - k - 1)).getD i 0 : ℤ) : ℚ))
      (List.range (n - k - 1))) = (List.map (fun i => μ' (k + 1 + i) k *
        ((ycoef n α' μ' K (k + 1 + i) : ℤ) : ℚ)) (List.range (n - k - 1))) := by
    apply List.map_congr_left
    intro i hi
    rw [ylist_getD n α' μ' K _ _ (by omega), show n - (n - k - 1) + i = k + 1 + i by omega]
  rw [hs]
theorem ycoef_noclamp (hμ : ∀ k l, k < l → l < n → |μ' l k| ≤ 1/2)
    (A : ℚ) (hA : ∀ k, k < n → |α' k| + 1/2 ≤ A) (hK : 2 * A * (3/2 : ℚ)^n ≤ K) :
    ∀ k, k < n → ycoef n α' μ' K k = rnd (α' k - ((List.range (n - k - 1)).map (fun i =>
      μ' (k+1+i) k * ((ycoef n α' μ' K (k+1+i) : ℤ) : ℚ))).sum) := by
  have hA0 : ∀ k, k < n → 0 ≤ A := fun k hk => le_trans (by positivity) (hA k hk)
  have inv : ∀ m, m ≤ n →
      ((List.range m).map (fun i => |(((ylist n α' μ' K m).getD i 0 : ℤ) : ℚ)|)).sum ≤
        2 * A * ((3/2 : ℚ)^m - 1) ∧
      (∀ (hm : 0 < m), (ylist n α' μ' K m).getD 0 0 =
        rnd (α' (n-m) - ((List.range (m-1)).map (fun i =>
          μ' (n-m+1+i) (n-m) * (((ylist n α' μ' K (m-1)).getD i 0 : ℤ) : ℚ))).sum)) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have ⟨ih1, _⟩ := ih (by omega)
      set ys := ylist n α' μ' K m with hys
      set k := n - (m+1) with hk
      set z := α' k - ((List.range m).map (fun i =>
        μ' (k+1+i) k * ((ys.getD i 0 : ℤ) : ℚ))).sum with hz
      have hAk := hA k (by omega)
      have hA0' := hA0 k (by omega)
      have hsum : |((List.range m).map (fun i => μ' (k+1+i) k * ((ys.getD i 0 : ℤ) : ℚ))).sum|
          ≤ 1/2 * ((List.range m).map (fun i => |((ys.getD i 0 : ℤ) : ℚ)|)).sum := by
        rw [lsum_eq, lsum_eq, Finset.mul_sum]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        apply Finset.sum_le_sum
        intro i hi
        rw [abs_mul]
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
        exact hμ k (k+1+i) (by omega) (by have := Finset.mem_range.mp hi; omega)
      have hzb : |z| ≤ A * (3/2 : ℚ)^m - 1/2 := by
        have h1 : |z| ≤ |α' k| + 1/2 * ((List.range m).map (fun i => |((ys.getD i 0 : ℤ) : ℚ)|)).sum := by
          rw [hz]; exact (abs_sub _ _).trans (add_le_add le_rfl hsum)
        have h2 : (3/2 : ℚ)^m ≥ 1 := one_le_pow₀ (by norm_num)
        nlinarith
      have hr := rnd_spec z
      have hrb : |((rnd z : ℤ) : ℚ)| ≤ A * (3/2 : ℚ)^m := by
        have := abs_sub_abs_le_abs_sub ((rnd z : ℤ) : ℚ) z
        linarith
      have hK' : A * (3/2 : ℚ)^m ≤ K := by
        have h3 : (3/2 : ℚ)^m ≤ (3/2)^n := pow_le_pow_right₀ (by norm_num) (by omega)
        have h4 : (0:ℚ) ≤ (3/2)^m := by positivity
        nlinarith
      have hclamp : clampZ K (rnd z) = rnd z := by
        unfold clampZ
        rw [if_pos]
        push_cast
        linarith
      have hhead : ylist n α' μ' K (m+1) = rnd z :: ys := by
        rw [ylist]
        show clampZ K (rnd z) :: ys = rnd z :: ys
        rw [hclamp]
      constructor
      · rw [hhead, lsum_eq, Finset.sum_range_succ']
        simp only [List.getD_cons_zero, List.getD_cons_succ]
        rw [← lsum_eq (fun i => |((ys.getD i 0 : ℤ) : ℚ)|)]
        have : (3/2 : ℚ)^(m+1) = (3/2)^m * (3/2) := pow_succ _ _
        nlinarith
      · intro _
        rw [hhead]
        simp only [List.getD_cons_zero, Nat.add_sub_cancel]
        rfl
  intro k hk
  have h1 : (ylist n α' μ' K n).drop k = ylist n α' μ' K (n - k) :=
    ylist_drop n α' μ' K n k hk.le
  have h2 : ycoef n α' μ' K k = (ylist n α' μ' K (n - k)).getD 0 0 := by
    rw [← h1]; unfold ycoef
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]
    simp
  rw [h2, (inv (n - k) (by omega)).2 (by omega), show n - (n - k) = k by omega]
  have hs : (List.map (fun i => μ' (k + 1 + i) k * (((ylist n α' μ' K (n - k - 1)).getD i 0 : ℤ) : ℚ))
      (List.range (n - k - 1))) = (List.map (fun i => μ' (k + 1 + i) k *
        ((ycoef n α' μ' K (k + 1 + i) : ℤ) : ℚ)) (List.range (n - k - 1))) := by
    apply List.map_congr_left
    intro i hi
    rw [ylist_getD n α' μ' K _ _ (by omega), show n - (n - k - 1) + i = k + 1 + i by omega]
  rw [hs]
end
end ChvatalOneHard398.SAT.L25
end
section
namespace ChvatalOneHard398.SAT.L25
open scoped BigOperators
open Finset
section Scale
variable {n : ℕ}
theorem col_scale (Bm Bm0 : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (hB : ∀ i j, Bm i j = c * Bm0 i j)
    (k : Fin n) : col Bm k = c • col Bm0 k := by
  ext i; simp [col, hB]
theorem lov_chain (hn : 0 < n) (g : Fin n → E n)
    (hadj : ∀ k : Fin n, ∀ h : k.val + 1 < n, ‖g k‖ ^ 2 ≤ 2 * ‖g ⟨k.val + 1, h⟩‖ ^ 2) :
    ∀ k : Fin n, ‖g ⟨0, hn⟩‖^2 ≤ 2^(k : ℕ) * ‖g k‖^2 := by
  have key : ∀ m : ℕ, ∀ h : m < n, ‖g ⟨0, hn⟩‖^2 ≤ 2^m * ‖g ⟨m, h⟩‖^2 := by
    intro m
    induction m with
    | zero => intro h; simp
    | succ m ih =>
      intro h
      have h1 := ih (by omega)
      have h2 := hadj ⟨m, by omega⟩ h
      calc ‖g ⟨0, hn⟩‖^2 ≤ 2^m * ‖g ⟨m, by omega⟩‖^2 := h1
        _ ≤ 2^m * (2 * ‖g ⟨m+1, h⟩‖^2) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = 2^(m+1) * ‖g ⟨m+1, h⟩‖^2 := by ring
  intro k
  exact key k.val k.isLt
theorem scale_props (Bm Bm0 : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (hc : 0 < c)
    (hB : ∀ i j, Bm i j = c * Bm0 i j) (g' : Fin n → E n)
    (horth : ∀ j k, j ≠ k → inner ℝ (g' j) (g' k) = 0)
    (hspan : ∀ k, col Bm0 k - g' k ∈ Submodule.span ℝ (g' '' Set.Iio k))
    (hg0 : ∀ k, g' k ≠ 0)
    (hsize : ∀ j k : Fin n, j < k → |inner ℝ (col Bm0 k) (g' j)| ≤ 1/2 * ‖g' j‖^2)
    (hadj : ∀ k : Fin n, ∀ h : k.val + 1 < n, ‖g' k‖ ^ 2 ≤ 2 * ‖g' ⟨k.val + 1, h⟩‖ ^ 2) :
    (∀ j k, j ≠ k → inner ℝ (c • g' j) (c • g' k) = 0) ∧
    (∀ k, col Bm k - c • g' k ∈ Submodule.span ℝ ((fun k => c • g' k) '' Set.Iio k)) ∧
    (∀ k, c • g' k ≠ 0) ∧
    (∀ j k : Fin n, j < k → |inner ℝ (col Bm k) (c • g' j)| ≤ 1/2 * ‖c • g' j‖^2) ∧
    (∀ k : Fin n, ∀ h : k.val + 1 < n,
      ‖c • g' k‖ ^ 2 ≤ 2 * ‖c • g' ⟨k.val + 1, h⟩‖ ^ 2) := by
  have hc0 : c ≠ 0 := hc.ne'
  have hn : ∀ v : E n, ‖c • v‖^2 = c^2 * ‖v‖^2 := by
    intro v; rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro j k hjk
    rw [inner_smul_left, inner_smul_right, horth j k hjk]; simp
  · intro k
    rw [col_scale Bm Bm0 c hB k, ← smul_sub]
    have himg : (fun k => c • g' k) '' Set.Iio k = (fun v => c • v) '' (g' '' Set.Iio k) := by
      rw [Set.image_image]
    rw [himg]
    have := Submodule.smul_mem (Submodule.span ℝ (g' '' Set.Iio k)) c (hspan k)
    have hsp : Submodule.span ℝ ((fun v => c • v) '' (g' '' Set.Iio k)) =
        Submodule.span ℝ (g' '' Set.Iio k) := by
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨v, hv, rfl⟩
        exact Submodule.smul_mem _ c (Submodule.subset_span hv)
      · rw [Submodule.span_le]
        intro v hv
        have : v = c⁻¹ • (c • v) := by rw [smul_smul, inv_mul_cancel₀ hc0, one_smul]
        rw [this]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨v, hv, rfl⟩)
    rw [hsp]; exact this
  · intro k; exact smul_ne_zero hc0 (hg0 k)
  · intro j k hjk
    rw [col_scale Bm Bm0 c hB k, inner_smul_left, inner_smul_right, hn]
    simp only [conj_trivial]
    rw [← mul_assoc, abs_mul, abs_of_pos (by positivity : 0 < c * c)]
    have := hsize j k hjk
    have hcc : c * c = c^2 := by ring
    rw [hcc]
    calc c^2 * |inner ℝ (col Bm0 k) (g' j)| ≤ c^2 * (1/2 * ‖g' j‖^2) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = 1/2 * (c^2 * ‖g' j‖^2) := by ring
  · intro k h
    rw [hn, hn]
    have := hadj k h
    calc c^2 * ‖g' k‖^2 ≤ c^2 * (2 * ‖g' ⟨k.val + 1, h⟩‖ ^ 2) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = 2 * (c^2 * ‖g' ⟨k.val + 1, h⟩‖ ^ 2) := by ring
theorem mem_lattice_scaled (Bm : Matrix (Fin n) (Fin n) ℝ) (M : Matrix (Fin n) (Fin n) ℤ) (c : ℝ)
    (hB : ∀ i j, Bm i j = c * (M i j : ℝ)) (v : E n) :
    v ∈ lattice Bm ↔ ∃ z : Fin n → ℤ, c • InfoLossLAR.WorstCase.latVec M z = v := by
  rw [mem_lattice_iff]
  have e : ∀ z : Fin n → ℤ, ∑ j, ((z j : ℝ)) • col Bm j = c • InfoLossLAR.WorstCase.latVec M z := by
    intro z
    ext i
    rw [comb_apply]
    simp only [InfoLossLAR.WorstCase.latVec, WithLp.ofLp_smul, WithLp.ofLp_toLp, Pi.smul_apply,
      smul_eq_mul, Matrix.mulVec, dotProduct, hB]
    push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _; ring
  simp only [e]
theorem lattice_scaled_eq (Bm Bm' : Matrix (Fin n) (Fin n) ℝ) (M M' : Matrix (Fin n) (Fin n) ℤ)
    (c : ℝ) (hB : ∀ i j, Bm i j = c * (M i j : ℝ)) (hB' : ∀ i j, Bm' i j = c * (M' i j : ℝ))
    (hL : InfoLossLAR.WorstCase.lattice M = InfoLossLAR.WorstCase.lattice M') :
    lattice Bm = lattice Bm' := by
  ext v
  rw [mem_lattice_scaled Bm M c hB, mem_lattice_scaled Bm' M' c hB']
  constructor
  · rintro ⟨z, rfl⟩
    have : InfoLossLAR.WorstCase.latVec M z ∈ InfoLossLAR.WorstCase.lattice M' := by
      rw [← hL]; exact ⟨z, rfl⟩
    obtain ⟨z', hz'⟩ := this
    exact ⟨z', by rw [hz']⟩
  · rintro ⟨z, rfl⟩
    have : InfoLossLAR.WorstCase.latVec M' z ∈ InfoLossLAR.WorstCase.lattice M := by
      rw [hL]; exact ⟨z, rfl⟩
    obtain ⟨z', hz'⟩ := this
    exact ⟨z', by rw [hz']⟩
end Scale
def dd {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) : ℕ := ∏ i, ∏ j, (B i j).den
def Bz {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => (B i j * (dd B : ℚ)).num
theorem dd_pos {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) : 0 < dd B := by
  unfold dd
  apply Finset.prod_pos; intro i _
  apply Finset.prod_pos; intro j _
  exact (B i j).den_pos
theorem den_dvd_dd {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) (i j : Fin n) : (B i j).den ∣ dd B := by
  unfold dd
  exact dvd_trans (Finset.dvd_prod_of_mem (fun j => (B i j).den) (Finset.mem_univ j))
    (Finset.dvd_prod_of_mem (fun i => ∏ j, (B i j).den) (Finset.mem_univ i))
theorem num_of_den_dvd (q : ℚ) (d : ℕ) (h : q.den ∣ d) : (((q * d).num : ℤ) : ℚ) = q * d := by
  obtain ⟨m, rfl⟩ := h
  have : q * ((q.den * m : ℕ) : ℚ) = ((q.num * m : ℤ) : ℚ) := by
    push_cast
    rw [← mul_assoc, Rat.mul_den_eq_num]
  rw [this, Rat.num_intCast]
theorem Bz_eq {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) (i j : Fin n) :
    ((Bz B i j : ℤ) : ℚ) = B i j * dd B :=
  num_of_den_dvd _ _ (den_dvd_dd B i j)
theorem Bz_det {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) (h : B.det ≠ 0) : (Bz B).det ≠ 0 := by
  intro h0
  have hmap : ((Bz B).map (Int.castRingHom ℚ)) = (dd B : ℚ) • B := by
    ext i j
    simp [Bz_eq, mul_comm]
  have := (Int.castRingHom ℚ).map_det (Bz B)
  rw [RingHom.mapMatrix_apply, hmap, h0, Matrix.det_smul] at this
  simp only [map_zero] at this
  have hd : (dd B : ℚ) ≠ 0 := by exact_mod_cast (dd_pos B).ne'
  exact h (by
    rcases mul_eq_zero.mp this.symm with h1 | h1
    · exact absurd h1 (pow_ne_zero _ hd)
    · exact h1)
end ChvatalOneHard398.SAT.L25
end
section
namespace ChvatalOneHard398.SAT.L25
open scoped BigOperators
open Finset
section AlgDefs
variable {n : ℕ}
def NN (C : Matrix (Fin n) (Fin n) ℤ) (k : Fin n) : ℚ := ∑ i, gsv C k i * gsv C k i
def alph (C : Matrix (Fin n) (Fin n) ℤ) (tC : Fin n → ℚ) (k : ℕ) : ℚ :=
  if h : k < n then (∑ i, tC i * gsv C ⟨k, h⟩ i) / NN C ⟨k, h⟩ else 0
def mu (C : Matrix (Fin n) (Fin n) ℤ) (l k : ℕ) : ℚ :=
  if h : l < n ∧ k < n then (∑ i, (C i ⟨l, h.1⟩ : ℚ) * gsv C ⟨k, h.2⟩ i) / NN C ⟨k, h.2⟩ else 0
def Abd (n : ℕ) (α : ℕ → ℚ) : ℚ := ((List.range n).map (fun k => |α k|)).sum + 1
def Kbd (n : ℕ) (α : ℕ → ℚ) : ℚ := 2 * Abd n α * (3/2 : ℚ)^n
def yv (C : Matrix (Fin n) (Fin n) ℤ) (tC : Fin n → ℚ) (k : Fin n) : ℤ :=
  ycoef n (alph C tC) (mu C) (Kbd n (alph C tC)) k
def scl (C : Matrix (Fin n) (Fin n) ℤ) (d : ℚ) : ℚ := (2:ℚ) ^ kk (tau2 (fun k => NN C k / d^2))
def tCf (t : Fin n → ℚ) (d : ℚ) : Fin n → ℚ := fun i => t i * d
def Bp (C : Matrix (Fin n) (Fin n) ℤ) (d : ℚ) : Matrix (Fin n) (Fin n) ℚ := fun i j => (C i j : ℚ) / d
def v0f (C : Matrix (Fin n) (Fin n) ℤ) (t : Fin n → ℚ) (d : ℚ) : Fin n → ℚ :=
  fun i => ((∑ k, C i k * yv C (tCf t d) k : ℤ) : ℚ) / d
def Sf (C : Matrix (Fin n) (Fin n) ℤ) (ν d : ℚ) : ℚ := ν * (3/2 : ℚ)^n * scl C d
def M0f (C : Matrix (Fin n) (Fin n) ℤ) (ν d : ℚ) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => rnd (Sf C ν d * Bp C d i j)
def tf (C : Matrix (Fin n) (Fin n) ℤ) (t : Fin n → ℚ) (ν d : ℚ) : Fin n → ℤ :=
  fun i => rnd (Sf C ν d * (t i - v0f C t d i))
end AlgDefs
def algWith (x : RoundInput) (C : Matrix (Fin x.1.n) (Fin x.1.n) ℤ) : RoundData :=
  ⟨x.1.n, Bp C (dd x.1.basis : ℚ), v0f C x.1.target (dd x.1.basis : ℚ),
    Sf C x.2 (dd x.1.basis : ℚ), M0f C x.2 (dd x.1.basis : ℚ), tf C x.1.target x.2 (dd x.1.basis : ℚ)⟩
section NP
variable {n : ℕ} (C : Matrix (Fin n) (Fin n) ℤ)
theorem col_gsv_self (hC : C.det ≠ 0) (k : Fin n) :
    ∑ i, (C i k : ℚ) * gsv C k i = NN C k := by
  have e : NN C k = ∑ i, gsv C k i * (C i k : ℚ) -
      ∑ a : Fin k.val, kap C k a * ∑ i, gsv C k i * (C i (Fin.castLE k.isLt.le a) : ℚ) := by
    unfold NN
    conv_lhs => enter [2, i]; rw [show gsv C k i * gsv C k i = gsv C k i * ((C i k : ℚ) -
      ∑ a : Fin k.val, kap C k a * (C i (Fin.castLE k.isLt.le a) : ℚ)) from rfl]
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro i _
    ring
  have hz : ∑ a : Fin k.val, kap C k a * ∑ i, gsv C k i * (C i (Fin.castLE k.isLt.le a) : ℚ) = 0 :=
    Finset.sum_eq_zero (fun a _ => by rw [gsv_orth_col C hC k a, mul_zero])
  rw [e, hz, sub_zero]
  apply Finset.sum_congr rfl; intro i _; ring
theorem col_gsv_lt (hC : C.det ≠ 0) (k l : Fin n) (hl : l < k) :
    ∑ i, (C i l : ℚ) * gsv C k i = 0 := by
  have := gsv_orth_col C hC k ⟨l.val, hl⟩
  rw [← this]
  apply Finset.sum_congr rfl; intro i _
  rw [mul_comm]; congr 3
theorem NN_nonneg (k : Fin n) : 0 ≤ NN C k :=
  Finset.sum_nonneg (fun i _ => mul_self_nonneg _)
theorem np_bound (hC : C.det ≠ 0) (tC : Fin n → ℚ) (hN : ∀ k, NN C k ≠ 0)
    (hμ : ∀ k l, k < l → l < n → |mu C l k| ≤ 1/2) (k : Fin n) :
    |∑ i, (tC i - ∑ l, (C i l : ℚ) * (yv C tC l : ℚ)) * gsv C k i| ≤ 1/2 * NN C k := by
  set α := alph C tC with hα
  set y : ℕ → ℚ := fun m => ((ycoef n α (mu C) (Kbd n α) m : ℤ) : ℚ) with hy
  have hNk := hN k
  have hNpos : 0 < NN C k := lt_of_le_of_ne (NN_nonneg C k) (Ne.symm hNk)
  have hA : ∀ m, m < n → |α m| + 1/2 ≤ Abd n α := by
    intro m hm
    unfold Abd
    rw [lsum_eq]
    have := Finset.single_le_sum (f := fun k => |α k|) (fun i _ => abs_nonneg _)
      (Finset.mem_range.mpr hm)
    linarith
  have hrec := ycoef_noclamp n α (mu C) (Kbd n α) hμ (Abd n α) hA le_rfl k.val k.isLt
  set P : ℕ → ℚ := fun m => if h : m < n then (∑ i, (C i ⟨m, h⟩ : ℚ) * gsv C k i) else 0 with hP
  have e1 : ∑ i, (tC i - ∑ l, (C i l : ℚ) * (yv C tC l : ℚ)) * gsv C k i =
      α k * NN C k - ∑ m ∈ Finset.range n, y m * P m := by
    have ha : ∑ i, tC i * gsv C k i = α k * NN C k := by
      rw [hα]; unfold alph; rw [dif_pos k.isLt]; field_simp
    have hb : ∑ i, (∑ l, (C i l : ℚ) * (yv C tC l : ℚ)) * gsv C k i =
        ∑ m ∈ Finset.range n, y m * P m := by
      rw [← Fin.sum_univ_eq_sum_range (fun m => y m * P m) n]
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro l _
      rw [hP]; simp only [Fin.is_lt, dif_pos, Fin.eta]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      simp only [hy, yv, hα]; ring
    simp only [sub_mul, Finset.sum_sub_distrib]
    rw [ha, hb]
  have e2 : ∑ m ∈ Finset.range n, y m * P m = NN C k * (y k + ∑ i ∈ Finset.range (n - k - 1),
      mu C (k+1+i) k * y (k+1+i)) := by
    have hsplit : n = k.val + ((n - k.val - 1) + 1) := by have := k.isLt; omega
    rw [show Finset.range n = Finset.range (k.val + ((n - k.val - 1) + 1)) by rw [← hsplit],
      Finset.sum_range_add, Finset.sum_range_succ']
    have hz : ∑ m ∈ Finset.range k.val, y m * P m = 0 := by
      apply Finset.sum_eq_zero; intro m hm
      have hm' := Finset.mem_range.mp hm
      have hmn : m < n := by have := k.isLt; omega
      rw [hP]; simp only [dif_pos hmn]
      rw [col_gsv_lt C hC k ⟨m, hmn⟩ (by rw [Fin.lt_def]; exact hm'), mul_zero]
    have hk0 : y (k.val + 0) * P (k.val + 0) = y k * NN C k := by
      rw [hP]; simp only [Nat.add_zero, dif_pos k.isLt, Fin.eta]
      rw [col_gsv_self C hC k]
    rw [hz, hk0]
    have hrest : ∀ i ∈ Finset.range (n - k.val - 1), y (k.val + (i + 1)) * P (k.val + (i + 1)) =
        NN C k * (mu C (k.val+1+i) k * y (k.val+1+i)) := by
      intro i hi
      have hi' := Finset.mem_range.mp hi
      have hl : k.val + 1 + i < n := by omega
      rw [show k.val + (i + 1) = k.val + 1 + i by omega]
      rw [hP]; simp only [dif_pos hl]
      unfold mu
      rw [dif_pos ⟨hl, k.isLt⟩]
      simp only [Fin.eta]
      field_simp
    rw [Finset.sum_congr rfl hrest, ← Finset.mul_sum]
    ring
  rw [e1, e2]
  have hyk : y k = ((rnd (α k - ((List.range (n - k - 1)).map (fun i =>
      mu C (k+1+i) k * ((ycoef n α (mu C) (Kbd n α) (k+1+i) : ℤ) : ℚ))).sum) : ℤ) : ℚ) := by
    rw [hy]; simp only; rw [hrec]
  rw [lsum_eq] at hyk
  set z := α k - ∑ i ∈ Finset.range (n - k - 1), mu C (k+1+i) k * y (k+1+i) with hz
  have hr := rnd_spec z
  rw [← hyk] at hr
  have : α k * NN C k - NN C k * (y k + ∑ i ∈ Finset.range (n - k - 1),
      mu C (k+1+i) k * y (k+1+i)) = NN C k * (z - y k) := by rw [hz]; ring
  rw [this, abs_mul, abs_of_pos hNpos, abs_sub_comm]
  nlinarith
end NP
end ChvatalOneHard398.SAT.L25
end
section
namespace ChvatalOneHard398.SAT.L25
open scoped BigOperators
open Finset RegevLWE.SmoothingLB
theorem rnd_spec_real (q : ℚ) : |((rnd q : ℤ) : ℝ) - (q : ℝ)| ≤ 1/2 := by
  have h := rnd_spec q
  have : ((|((rnd q : ℤ) : ℚ) - q| : ℚ) : ℝ) ≤ ((1/2 : ℚ) : ℝ) := by exact_mod_cast h
  push_cast at this
  exact this
theorem qv_normsq {n : ℕ} (v : Fin n → ℚ) : ‖qv v‖^2 = ((∑ i, v i * v i : ℚ) : ℝ) := by
  rw [← real_inner_self_eq_norm_sq, qv_inner]
theorem two_zpow_sq (z : ℤ) : ((2:ℚ)^z)^2 = (4:ℚ)^z := by
  rw [sq, ← mul_zpow]; norm_num
theorem round_correct (x : RoundInput) (hn : 0 < x.1.n) (hdet : x.1.basis.det ≠ 0)
    (hν : Real.sqrt x.1.n < (x.2 : ℝ))
    (C : Matrix (Fin x.1.n) (Fin x.1.n) ℤ)
    (hCdef : C = InfoLossLAR.WorstCase.NativeLLL.basis (Bz x.1.basis)) :
    RoundCorrect x (algWith x C) := by
  obtain ⟨⟨n, B, t⟩, ν⟩ := x
  simp only at hn hdet hν C hCdef ⊢
  set d : ℚ := (dd B : ℚ) with hd
  have hdpos : (0:ℚ) < d := by rw [hd]; exact_mod_cast dd_pos B
  have hdR : (0:ℝ) < (d : ℝ) := by exact_mod_cast hdpos
  obtain ⟨hCdet0, hL⟩ := ChvatalOneHard398.SAT.lll_reduced_columns hn (Bz B) (Bz_det B hdet)
  rw [← hCdef] at hCdet0 hL
  have hCdet : C.det ≠ 0 := hCdet0
  set g' : Fin n → E n := fun k => qv (gsv C k) with hg'
  have hcolq : ∀ k, (WithLp.toLp 2 (fun i => (C i k : ℝ)) : E n) = qv (cq C k) := by
    intro k; ext i; simp [qv, cq]
  have horth' : ∀ j k, j ≠ k → inner ℝ (g' j) (g' k) = 0 := fun j k h => gsv_orth C hCdet j k h
  have hspan' : ∀ k, (WithLp.toLp 2 (fun i => (C i k : ℝ)) : E n) - g' k ∈
      Submodule.span ℝ (g' '' Set.Iio k) := by
    intro k; rw [hcolq]; exact gsv_span C hCdet k
  obtain ⟨hg0', hsize', hadj'⟩ := hL g' horth' hspan'
  set Bm0 : Matrix (Fin n) (Fin n) ℝ := fun i j => (C i j : ℝ) with hBm0
  set Bm : Matrix (Fin n) (Fin n) ℝ := fun i j => ((Bp C d i j : ℚ) : ℝ) with hBm
  set c : ℝ := 1 / (d : ℝ) with hc
  have hcpos : 0 < c := by rw [hc]; positivity
  have hB : ∀ i j, Bm i j = c * Bm0 i j := by
    intro i j; simp only [hBm, hBm0, hc, Bp]; push_cast; ring
  obtain ⟨horth, hspan, hg0, hsize, hadj⟩ :=
    scale_props Bm Bm0 c hcpos hB g' horth' hspan' hg0' hsize' hadj'
  set g : Fin n → E n := fun k => c • g' k with hg
  have hNN : ∀ k, NN C k ≠ 0 := by
    intro k h0
    apply hg0' k
    have : ‖g' k‖^2 = 0 := by rw [hg', qv_normsq]; simp only [NN] at h0; rw [h0]; simp
    simpa using this
  have hNpos : ∀ k, 0 < NN C k := fun k => lt_of_le_of_ne (NN_nonneg C k) (Ne.symm (hNN k))
  have hgnorm : ∀ k, ‖g k‖^2 = ((NN C k / d^2 : ℚ) : ℝ) := by
    intro k
    simp only [hg, hg']
    rw [norm_smul, mul_pow, qv_normsq, Real.norm_eq_abs, sq_abs, hc]
    simp only [NN]; push_cast; ring
  have hμ : ∀ k l, k < l → l < n → |mu C l k| ≤ 1/2 := by
    intro k l hkl hl
    have hk : k < n := by omega
    have h := hsize' ⟨k, hk⟩ ⟨l, hl⟩ (by rw [Fin.lt_def]; exact hkl)
    rw [hcolq, hg', qv_inner, qv_normsq] at h
    unfold mu; rw [dif_pos ⟨hl, hk⟩]
    have hN := hNpos ⟨k, hk⟩
    have h' : |∑ i, cq C ⟨l, hl⟩ i * gsv C ⟨k, hk⟩ i| ≤ 1/2 * NN C ⟨k, hk⟩ := by
      have : ((|∑ i, cq C ⟨l, hl⟩ i * gsv C ⟨k, hk⟩ i| : ℚ) : ℝ) ≤
          ((1/2 * NN C ⟨k, hk⟩ : ℚ) : ℝ) := by
        push_cast; simp only [NN] at *; push_cast at h ⊢; exact h
      exact_mod_cast this
    rw [abs_div, abs_of_pos hN, div_le_iff₀ hN]
    simpa [cq] using h'
  set τ2 : ℚ := tau2 (fun k => NN C k / d^2) with hτ2
  obtain ⟨hτ2le, ⟨k0, hk0⟩⟩ := tau2_spec hn (fun k => NN C k / d^2)
  have hτ2pos : 0 < τ2 := by rw [hτ2, hk0]; exact div_pos (hNpos k0) (by positivity)
  set τ : ℝ := Real.sqrt (τ2 : ℝ) with hτ
  have hτpos : 0 < τ := Real.sqrt_pos.mpr (by exact_mod_cast hτ2pos)
  have hgk : ∀ k, ‖g k‖ = Real.sqrt (((NN C k / d^2 : ℚ) : ℝ)) := by
    intro k; rw [← hgnorm k, Real.sqrt_sq (norm_nonneg _)]
  have hτle : ∀ k, τ ≤ ‖g k‖ := by
    intro k; rw [hgk, hτ]; apply Real.sqrt_le_sqrt; exact_mod_cast hτ2le k
  have hτeq : ∃ k, ‖g k‖ = τ := ⟨k0, by rw [hgk, hτ, hτ2, hk0]⟩
  set sq : ℚ := scl C d with hsq
  have hsq_eq : sq = (2:ℚ) ^ kk τ2 := rfl
  have hsqpos : 0 < sq := by rw [hsq_eq]; positivity
  obtain ⟨hk1, hk2⟩ := kk_spec τ2 hτ2pos
  set sR : ℝ := (sq : ℝ) with hsR
  have hsRpos : 0 < sR := by rw [hsR]; exact_mod_cast hsqpos
  have hsτsq : (sR * τ)^2 = (((4:ℚ) ^ kk τ2 * τ2 : ℚ) : ℝ) := by
    rw [mul_pow, hτ, Real.sq_sqrt (by exact_mod_cast hτ2pos.le), hsR, ← two_zpow_sq, ← hsq_eq]
    push_cast; ring
  have hs1 : 1 ≤ sR * τ := by
    have h1 : (1:ℝ) ≤ (sR * τ)^2 := by rw [hsτsq]; exact_mod_cast hk1
    have h0 : 0 ≤ sR * τ := by positivity
    nlinarith
  have hs2 : sR * τ ≤ 2 := by
    have h1 : (sR * τ)^2 ≤ 4 := by rw [hsτsq]; exact_mod_cast hk2.le
    have h0 : 0 ≤ sR * τ := by positivity
    nlinarith
  set y : Fin n → ℤ := yv C (tCf t d) with hy
  set v0q : Fin n → ℚ := v0f C t d with hv0q
  have hβ : ∀ k, |inner ℝ (qVec t - qVec v0q) (g k)| ≤ 1/2 * ‖g k‖^2 := by
    intro k
    have hnp := np_bound C hCdet (tCf t d) hNN hμ k
    have he : qVec t - qVec v0q = qv (fun i => (tCf t d i - ∑ l, (C i l : ℚ) * (y l : ℚ)) / d) := by
      ext i
      simp only [qVec, qv, WithLp.ofLp_sub, WithLp.ofLp_toLp, Pi.sub_apply, hv0q, v0f, tCf, hy]
      push_cast
      field_simp
    rw [he, hg, inner_smul_right, qv_inner, hgnorm k]
    have : ((∑ i, (tCf t d i - ∑ l, (C i l : ℚ) * (y l : ℚ)) / d * gsv C k i : ℚ) : ℝ) =
        (1/(d:ℝ)) * ((∑ i, (tCf t d i - ∑ l, (C i l : ℚ) * (y l : ℚ)) * gsv C k i : ℚ) : ℝ) := by
      push_cast
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; field_simp
    rw [this, hc, ← mul_assoc, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 1/(d:ℝ) * (1/(d:ℝ)))]
    have hnpR : |((∑ i, (tCf t d i - ∑ l, (C i l : ℚ) * (y l : ℚ)) * gsv C k i : ℚ) : ℝ)| ≤
        ((1/2 * NN C k : ℚ) : ℝ) := by
      have := hnp
      rw [← hy] at this
      exact_mod_cast this
    have hfinal : ((NN C k / d^2 : ℚ) : ℝ) = 1/(d:ℝ) * (1/(d:ℝ)) * ((NN C k : ℚ) : ℝ) := by
      push_cast; field_simp
    rw [hfinal]
    have hdd : (0:ℝ) < 1/(d:ℝ) * (1/(d:ℝ)) := by positivity
    calc 1/(d:ℝ) * (1/(d:ℝ)) * |((∑ i, (tCf t d i - ∑ l, (C i l : ℚ) * (y l : ℚ)) * gsv C k i : ℚ) : ℝ)|
        ≤ 1/(d:ℝ) * (1/(d:ℝ)) * ((1/2 * NN C k : ℚ) : ℝ) := mul_le_mul_of_nonneg_left hnpR hdd.le
      _ = 1/2 * (1/(d:ℝ) * (1/(d:ℝ)) * ((NN C k : ℚ) : ℝ)) := by push_cast; ring
  have hSR : ((Sf C ν d : ℚ) : ℝ) = (ν : ℝ) * (3/2 : ℝ)^n * sR := by
    simp only [Sf, hsR, hsq]; push_cast; ring
  have hM : ∀ i j, |((M0f C ν d i j : ℤ) : ℝ) - (ν : ℝ) * (3/2)^n * sR * Bm i j| ≤ 1/2 := by
    intro i j
    have := rnd_spec_real (Sf C ν d * Bp C d i j)
    rw [Rat.cast_mul, hSR] at this
    exact this
  have ht : ∀ i, |((tf C t ν d i : ℤ) : ℝ) - (ν : ℝ) * (3/2)^n * sR * (qVec t - qVec v0q).ofLp i|
      ≤ 1/2 := by
    intro i
    have := rnd_spec_real (Sf C ν d * (t i - v0f C t d i))
    rw [Rat.cast_mul, hSR] at this
    simpa [qVec, hv0q, tf] using this
  obtain ⟨r1, r2, r3, r4, r5⟩ := round_core hn Bm g horth hspan hg0 hsize
    (lov_chain hn g hadj) τ sR (ν : ℝ) hτpos hτle hτeq hs1 hs2 hν (qVec t) (qVec v0q) hβ
    (M0f C ν d) hM (tf C t ν d) ht
  have hBz : ∀ i j, ((B i j : ℚ) : ℝ) = c * ((Bz B i j : ℤ) : ℝ) := by
    intro i j
    have h := Bz_eq B i j
    have h' : ((Bz B i j : ℤ) : ℝ) = ((B i j : ℚ) : ℝ) * (d : ℝ) := by
      rw [hd]; exact_mod_cast h
    rw [h', hc]; field_simp
  have hBmC : ∀ i j, Bm i j = c * ((C i j : ℤ) : ℝ) := hB
  have hLat : lattice Bm = qLattice B := by
    show lattice Bm = lattice (fun i j => ((B i j : ℚ) : ℝ))
    apply lattice_scaled_eq Bm _ C (Bz B) c hBmC hBz
    rw [hCdef]; exact InfoLossLAR.WorstCase.NativeLLL.basis_lattice_eq (Bz B)
  rw [hLat] at r1 r2 r4
  unfold RoundCorrect algWith
  refine ⟨Bp C d, v0q, Sf C ν d, M0f C ν d, tf C t ν d, rfl, ?_, ?_, ?_, ?_, r3, ?_, ?_, ?_, ?_⟩
  · 
    have hmap : (Bp C d) = (1/d) • C.map (Int.castRingHom ℚ) := by
      ext i j; simp [Bp]; ring
    rw [hmap, Matrix.det_smul]
    have := (Int.castRingHom ℚ).map_det C
    rw [RingHom.mapMatrix_apply] at this
    rw [← this]
    apply mul_ne_zero (pow_ne_zero _ (by positivity))
    simpa using hCdet
  · exact hLat
  · rw [← hLat, mem_lattice_scaled Bm C c hBmC]
    refine ⟨y, ?_⟩
    ext i
    simp only [InfoLossLAR.WorstCase.latVec, WithLp.ofLp_smul, WithLp.ofLp_toLp, Pi.smul_apply,
      smul_eq_mul, qVec, hv0q, v0f, hc, hy, Matrix.mulVec, dotProduct]
    push_cast
    field_simp
  · rw [show Sf C ν d = ν * (3/2 : ℚ)^n * sq from rfl]
    have hν0 : (0:ℝ) < (ν : ℝ) := lt_of_le_of_lt (Real.sqrt_nonneg _) hν
    have : (0:ℚ) < ν := by exact_mod_cast hν0
    positivity
  · rw [hSR]; exact r1
  · rw [hSR]; exact r2
  · rw [hSR]; exact r4
  · intro vstar ystar _ hdist heq i
    have := r5 ystar vstar heq i
    rw [hSR, ← hdist]
    exact this
end ChvatalOneHard398.SAT.L25
end
section
namespace ChvatalOneHard398.SAT.L25
open scoped BigOperators
open Finset
theorem lsumG {M : Type*} [AddCommMonoid M] (f : ℕ → M) (m : ℕ) :
    ((List.range m).map f).sum = ∑ i ∈ Finset.range m, f i := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp
theorem lprodG {M : Type*} [CommMonoid M] (f : ℕ → M) (m : ℕ) :
    ((List.range m).map f).prod = ∏ i ∈ Finset.range m, f i := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.range_succ, List.map_append, List.prod_append, ih, Finset.prod_range_succ]; simp
theorem fsum_eq {M : Type*} [AddCommMonoid M] {n : ℕ} (f : ℕ → M) :
    ∑ i : Fin n, f i.val = ((List.range n).map f).sum := by
  rw [lsumG, Fin.sum_univ_eq_sum_range]
theorem fprod_eq {M : Type*} [CommMonoid M] {n : ℕ} (f : ℕ → M) :
    ∏ i : Fin n, f i.val = ((List.range n).map f).prod := by
  rw [lprodG, Fin.prod_univ_eq_prod_range]
theorem ofFn_val {β : Type*} {n : ℕ} (F : ℕ → β) :
    List.ofFn (fun i : Fin n => F i.val) = (List.range n).map F := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2; simp
theorem finRange_map_val {β : Type*} {n : ℕ} (F : ℕ → β) :
    (List.finRange n).map (fun i => F i.val) = (List.range n).map F := by
  rw [← List.ofFn_eq_map, ofFn_val]
def rng (m k : ℕ) : List ℕ := (List.range m).filter (fun a => decide (a < k))
theorem rng_eq (m k : ℕ) (h : k ≤ m) : rng m k = List.range k := by
  induction m with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; rfl
  | succ m ih =>
    unfold rng at *
    rw [List.range_succ, List.filter_append]
    by_cases hk : k ≤ m
    · rw [ih hk]
      have hmk : ¬ m < k := by omega
      simp [hmk]
    · have hk' : k = m + 1 := by omega
      subst hk'
      rw [List.filter_eq_self.mpr (fun a ha => by simp; have := List.mem_range.mp ha; omega)]
      simp [List.range_succ]
section NDefs
variable (det : List (List ℤ) → ℤ) (m : ℕ) (c : ℕ → ℕ → ℤ)
def gramN (a b : ℕ) : ℤ := ((List.range m).map (fun i => c i a * c i b)).sum
def rvecN (k a : ℕ) : ℤ := ((List.range m).map (fun i => c i a * c i k)).sum
def gramRows (k : ℕ) : List (List ℤ) :=
  (rng m k).map (fun a => (rng m k).map (fun b => gramN m c a b))
def cramRows (k a : ℕ) : List (List ℤ) :=
  (rng m k).map (fun a' => (rng m k).map (fun b =>
    if b = a then rvecN m c k a' else gramN m c a' b))
def kapN (k a : ℕ) : ℚ := (det (cramRows m c k a) : ℚ) / (det (gramRows m c k) : ℚ)
def gsvN (k i : ℕ) : ℚ :=
  (c i k : ℚ) - ((rng m k).map (fun a => kapN det m c k a * (c i a : ℚ))).sum
def NNN (k : ℕ) : ℚ := ((List.range m).map (fun i => gsvN det m c k i * gsvN det m c k i)).sum
def alphN (tC : ℕ → ℚ) (k : ℕ) : ℚ :=
  if k < m then ((List.range m).map (fun i => tC i * gsvN det m c k i)).sum / NNN det m c k else 0
def muN (l k : ℕ) : ℚ :=
  if l < m ∧ k < m then
    ((List.range m).map (fun i => (c i l : ℚ) * gsvN det m c k i)).sum / NNN det m c k else 0
def opY (α' : ℕ → ℚ) (μ' : ℕ → ℕ → ℚ) (K : ℚ) (ys : List ℤ) (j : ℕ) : List ℤ :=
  clampZ K (rnd (α' (m-(j+1)) - ((rng m j).map (fun i =>
      μ' (m-(j+1)+1+i) (m-(j+1)) * ((ys.getD i 0 : ℤ) : ℚ))).sum)) :: ys
end NDefs
theorem ylist_fold (n : ℕ) (α' : ℕ → ℚ) (μ' : ℕ → ℕ → ℚ) (K : ℚ) (j : ℕ) (hj : j ≤ n) :
    (List.range j).foldl (opY n α' μ' K) [] = ylist n α' μ' K j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [List.range_succ, List.foldl_append, ih (by omega)]
    simp only [List.foldl_cons, List.foldl_nil]
    unfold opY
    rw [rng_eq n j (by omega)]
    rfl
section Agree
variable (det : List (List ℤ) → ℤ)
  (hdet : ∀ k (H : Matrix (Fin k) (Fin k) ℤ), det (List.ofFn fun a => List.ofFn (H a)) = H.det)
variable {n : ℕ} (C : Matrix (Fin n) (Fin n) ℤ) (c : ℕ → ℕ → ℤ) (hC : ∀ i j : Fin n, C i j = c i j)
include hC
theorem gram_eq (k : ℕ) (hk : k ≤ n) (a b : Fin k) : gram C k hk a b = gramN n c a b := by
  unfold gram gramN
  rw [← fsum_eq (fun i => c i a * c i b)]
  apply Finset.sum_congr rfl; intro i _
  simp [hC]
theorem rvec_eq (k : Fin n) (a : Fin k.val) : rvec C k a = rvecN n c k a := by
  unfold rvec rvecN
  rw [← fsum_eq (fun i => c i a * c i k)]
  apply Finset.sum_congr rfl; intro i _
  simp [hC]
theorem gramRows_eq (k : ℕ) (hk : k ≤ n) :
    gramRows n c k = List.ofFn (fun a => List.ofFn (gram C k hk a)) := by
  have : (fun a : Fin k => List.ofFn (gram C k hk a)) =
      fun a : Fin k => List.ofFn (fun b : Fin k => gramN n c a.val b.val) := by
    funext a; congr 1; funext b; exact gram_eq C c hC k hk a b
  rw [this]
  unfold gramRows
  rw [rng_eq n k hk, ← ofFn_val]
  congr 1; funext a; rw [ofFn_val]
include hdet in
theorem kap_eq (k : Fin n) (a : Fin k.val) : kap C k a = kapN det n c k a := by
  unfold kap kapN
  rw [Matrix.cramer_apply, ← hdet, ← hdet, ← gramRows_eq C c hC k.val k.isLt.le]
  congr 3
  unfold cramRows
  rw [rng_eq n k.val k.isLt.le, ← ofFn_val]
  congr 1; funext a'
  rw [← ofFn_val]
  congr 1; funext b
  rw [Matrix.updateCol_apply]
  by_cases hb : b = a
  · subst hb; simp [rvec_eq C c hC]
  · have : b.val ≠ a.val := fun h => hb (Fin.ext h)
    simp [hb, this, gram_eq C c hC]
include hdet in
theorem gsv_eq (k i : Fin n) : gsv C k i = gsvN det n c k i := by
  unfold gsv gsvN
  rw [rng_eq n k.val k.isLt.le, hC, ← fsum_eq (fun a => kapN det n c k a * (c i a : ℚ))]
  congr 1
  apply Finset.sum_congr rfl; intro a _
  rw [kap_eq det hdet C c hC, hC]; simp
include hdet in
theorem NN_eq (k : Fin n) : NN C k = NNN det n c k := by
  unfold NN NNN
  rw [← fsum_eq (fun i => gsvN det n c k i * gsvN det n c k i)]
  apply Finset.sum_congr rfl; intro i _
  rw [gsv_eq det hdet C c hC]
include hdet in
theorem alph_eq (tC : Fin n → ℚ) (tC' : ℕ → ℚ) (ht : ∀ i : Fin n, tC i = tC' i) :
    alph C tC = alphN det n c tC' := by
  funext k
  unfold alph alphN
  by_cases hk : k < n
  · rw [dif_pos hk, if_pos hk, NN_eq det hdet C c hC, ← fsum_eq (fun i => tC' i * gsvN det n c k i)]
    congr 1
    apply Finset.sum_congr rfl; intro i _
    rw [ht, gsv_eq det hdet C c hC]
  · rw [dif_neg hk, if_neg hk]
include hdet in
theorem mu_eq : mu C = muN det n c := by
  funext l k
  unfold mu muN
  by_cases h : l < n ∧ k < n
  · rw [dif_pos h, if_pos h, NN_eq det hdet C c hC,
      ← fsum_eq (fun i => (c i l : ℚ) * gsvN det n c k i)]
    congr 1
    apply Finset.sum_congr rfl; intro i _
    rw [gsv_eq det hdet C c hC, hC]
  · rw [dif_neg h, if_neg h]
include hdet in
theorem yv_eq (tC : Fin n → ℚ) (tC' : ℕ → ℚ) (ht : ∀ i : Fin n, tC i = tC' i) (k : Fin n) :
    yv C tC k = ((List.range n).foldl (opY n (alphN det n c tC') (muN det n c)
      (Kbd n (alphN det n c tC'))) []).getD k 0 := by
  unfold yv
  rw [alph_eq det hdet C c hC tC tC' ht, mu_eq det hdet C c hC, ylist_fold _ _ _ _ _ le_rfl]
  rfl
end Agree
theorem prod_flatMap' {β M : Type*} [Monoid M] (l : List β) (f : β → List M) :
    (l.flatMap f).prod = (l.map (fun a => (f a).prod)).prod := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.prod_append, ih]
def dN (m : ℕ) (Bl : ℕ → ℕ → ℚ) : ℚ :=
  ((List.range m).flatMap (fun i => (List.range m).map (fun j => ((Bl i j).den : ℚ)))).prod
theorem dd_eq {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) (Bl : ℕ → ℕ → ℚ)
    (h : ∀ i j : Fin n, B i j = Bl i j) : ((dd B : ℕ) : ℚ) = dN n Bl := by
  unfold dd dN
  rw [prod_flatMap']
  push_cast
  rw [← fprod_eq (fun i => ((List.range n).map (fun j => ((Bl i j).den : ℚ))).prod)]
  apply Finset.prod_congr rfl; intro i _
  rw [← fprod_eq (fun j => ((Bl i j).den : ℚ))]
  apply Finset.prod_congr rfl; intro j _
  rw [h]
end ChvatalOneHard398.SAT.L25
end
section
namespace ChvatalOneHard398.SAT.L25
open scoped BigOperators
open Finset OnlineCRS.Combine
abbrev Inp := (ℕ × (List (List ℚ) × List ℚ)) × ℚ
def entQ (L : List (List ℚ)) (i j : ℕ) : ℚ := (L.getD i []).getD j 0
def entZ (L : List (List ℤ)) (i j : ℕ) : ℤ := (L.getD i []).getD j 0
def mat2 {β : Type} (m : ℕ) (F : ℕ → ℕ → β) : List (List β) :=
  (List.range m).map (fun i => (List.range m).map (F i))
section XDefs
variable (red : List (List ℤ) → List (List ℤ)) (det : List (List ℤ) → ℤ) (X : Inp)
def mX : ℕ := X.1.2.1.length
def dX : ℚ := dN (mX X) (entQ X.1.2.1)
def BzX : List (List ℤ) := mat2 (mX X) (fun i j => (entQ X.1.2.1 i j * dX X).num)
def cX : ℕ → ℕ → ℤ := entZ (red (BzX X))
def tCX : ℕ → ℚ := fun i => X.1.2.2.getD i 0 * dX X
def alX : ℕ → ℚ := alphN det (mX X) (cX red X) (tCX X)
def muX : ℕ → ℕ → ℚ := muN det (mX X) (cX red X)
def KX : ℚ := Kbd (mX X) (alX red det X)
def ylX : List ℤ :=
  (List.range (mX X)).foldl (opY (mX X) (alX red det X) (muX red det X) (KX red det X)) []
def yX (k : ℕ) : ℤ := (ylX red det X).getD k 0
def v0X (i : ℕ) : ℚ :=
  ((((List.range (mX X)).map (fun k => cX red X i k * yX red det X k)).sum : ℤ) : ℚ) / dX X
def tau2X : ℚ :=
  minFold (if 0 < mX X then NNN det (mX X) (cX red X) 0 / dX X ^ 2 else 1)
    ((List.range (mX X)).map (fun k => NNN det (mX X) (cX red X) k / dX X ^ 2))
def SX : ℚ := X.2 * (3/2 : ℚ)^(mX X) * (2:ℚ)^(kk (tau2X red det X))
def M0X (i j : ℕ) : ℤ := rnd (SX red det X * ((cX red X i j : ℚ) / dX X))
def tX (i : ℕ) : ℤ := rnd (SX red det X * (X.1.2.2.getD i 0 - v0X red det X i))
def GX : List Sym :=
  frame (encNat X.1.1) ++
  frame (Codec.matL (mat2 (mX X) (fun i j => (cX red X i j : ℚ) / dX X))) ++
  frame (Codec.vecL ((List.range (mX X)).map (v0X red det X))) ++
  frame (encRat (SX red det X)) ++
  frame (Codec.matL (mat2 (mX X) (fun i j => ((M0X red det X i j : ℤ) : ℚ)))) ++
  Codec.vecL ((List.range (mX X)).map (fun i => ((tX red det X i : ℤ) : ℚ)))
end XDefs
def fAlg (red : List (List ℤ) → List (List ℤ)) (x : RoundInput) : RoundData :=
  algWith x (fun i j => cX red (Codec.roundInData x) i j)
theorem rowsL_mat2 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (F : ℕ → ℕ → ℚ)
    (h : ∀ i j : Fin n, A i j = F i j) : Codec.rowsL A = mat2 n F := by
  unfold Codec.rowsL mat2
  have : (fun i : Fin n => List.ofFn (A i)) = fun i : Fin n => (List.range n).map (F i.val) := by
    funext i; rw [← ofFn_val]; congr 1; funext j; exact h i j
  rw [this, ofFn_val (fun i => (List.range n).map (F i))]
theorem enc_eq (red : List (List ℤ) → List (List ℤ)) (det : List (List ℤ) → ℤ)
    (hdet : ∀ k (H : Matrix (Fin k) (Fin k) ℤ), det (List.ofFn fun a => List.ofFn (H a)) = H.det)
    (x : RoundInput) : encRoundData (fAlg red x) = GX red det (Codec.roundInData x) := by
  obtain ⟨⟨n, B, t⟩, ν⟩ := x
  set X : Inp := Codec.roundInData (⟨n, B, t⟩, ν) with hX
  have hm : mX X = n := by simp [mX, hX, Codec.roundInData, Codec.bddData, Codec.rowsL]
  have hent : ∀ i j : Fin n, B i j = entQ X.1.2.1 i j := by
    intro i j; simp [entQ, hX, Codec.roundInData, Codec.bddData, Codec.rowsL]
  have htl : ∀ i : Fin n, t i = X.1.2.2.getD i 0 := by
    intro i; simp [hX, Codec.roundInData, Codec.bddData]
  have hd : ((dd B : ℕ) : ℚ) = dX X := by
    rw [dd_eq B (entQ X.1.2.1) hent]; unfold dX; rw [hm]
  set c := cX red X with hc
  set C : Matrix (Fin n) (Fin n) ℤ := fun i j => c i j with hCdef
  have hC : ∀ i j : Fin n, C i j = c i j := fun _ _ => rfl
  have htC : ∀ i : Fin n, tCf t (dd B : ℚ) i = tCX X i := by
    intro i; simp only [tCf, tCX]; rw [htl, hd]
  have hy : ∀ k : Fin n, yv C (tCf t (dd B : ℚ)) k = yX red det X k := by
    intro k
    rw [yv_eq det hdet C c hC _ (tCX X) htC]
    unfold yX ylX KX alX muX
    rw [hm]
  have hv0 : ∀ i : Fin n, v0f C t (dd B : ℚ) i = v0X red det X i := by
    intro i
    unfold v0f v0X
    have hs : (∑ k, C i k * yv C (tCf t (dd B : ℚ)) k) = ∑ k : Fin n, c i k * yX red det X k :=
      Finset.sum_congr rfl (fun k _ => by rw [hy])
    rw [hs, hm, hd, ← fsum_eq (fun k => c i k * yX red det X k)]
  have htau : tau2 (fun k => NN C k / ((dd B : ℕ) : ℚ)^2) = tau2X red det X := by
    unfold tau2 tau2X
    rw [hm, hd]
    have e1 : (fun k : Fin n => NN C k / dX X ^ 2) =
        fun k : Fin n => NNN det n c k.val / dX X ^ 2 := by
      funext k; rw [NN_eq det hdet C c hC]
    rw [e1, finRange_map_val (fun k => NNN det n c k / dX X ^ 2)]
    by_cases h0 : 0 < n
    · simp only [dif_pos h0, if_pos h0]; rfl
    · simp only [dif_neg h0, if_neg h0]; rfl
  have hS : Sf C ν (dd B : ℚ) = SX red det X := by
    unfold Sf scl SX
    rw [htau, hm]; rfl
  unfold encRoundData fAlg algWith GX
  simp only
  rw [show (fun i j : Fin n => cX red (Codec.roundInData (⟨n, B, t⟩, ν)) i j) = C from rfl]
  simp only [Codec.encMat_eq, Codec.encVec_eq]
  erw [Codec.encMat_eq]
  rw [hm]
  rw [rowsL_mat2 (Bp C (dd B : ℚ)) (fun i j => (c i j : ℚ) / dX X) (by
    intro i j; simp only [Bp]; rw [hd])]
  rw [rowsL_mat2 (fun i j => ((M0f C ν (dd B : ℚ) i j : ℤ) : ℚ))
    (fun i j => ((M0X red det X i j : ℤ) : ℚ)) (by
    intro i j; simp only [M0f, M0X, Bp]; rw [hS, hd])]
  have hv' : List.ofFn (v0f C t (dd B : ℚ)) = (List.range n).map (v0X red det X) := by
    rw [← ofFn_val]; congr 1; funext i; exact hv0 i
  rw [hv']
  have ht' : List.ofFn (fun i => ((tf C t ν (dd B : ℚ) i : ℤ) : ℚ)) =
      (List.range n).map (fun i => ((tX red det X i : ℤ) : ℚ)) := by
    rw [← ofFn_val]; congr 1; funext i
    simp only [tf, tX]; rw [hS, hv0, htl]
  rw [ht', hS]
  rfl
end ChvatalOneHard398.SAT.L25
end
section
namespace ChvatalOneHard398.SAT.L25P
open OnlineCRS.Combine OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
theorem poly_of_enc {α β : Type} [Coding α] [Coding β] (f : α → β)
    (h : ∀ a, enc (f a) = enc a) : Poly f :=
  ⟨(PolyProgram.identity enc).recode id (fun _ => rfl) (fun a => (h a).symm)⟩
theorem foldl_inv {α β γ : Type} [Coding α] [Coding β] [Coding γ]
    {op : α → γ → β → γ} {xs : α → List β} {g0 : α → γ}
    (hop : Poly (fun p : α × (γ × β) => op p.1 p.2.1 p.2.2))
    (hxs : Poly xs) (hg : Poly g0)
    (I : α → ℕ → γ → Prop) (h0 : ∀ a, I a 0 (g0 a))
    (hstep : ∀ a k g b, I a k g → b ∈ xs a → I a (k + 1) (op a g b))
    (B : Polynomial ℕ)
    (hB : ∀ a k g, I a k g → k ≤ (xs a).length → (enc g).length ≤ B.eval (enc a).length) :
    Poly (fun a => (xs a).foldl (op a) (g0 a)) := by
  apply FptBridge.poly_foldl hop hxs hg B
  intro a pre suf hps
  have key : ∀ (l : List β) (g : γ) (k : ℕ), (∀ b ∈ l, b ∈ xs a) → I a k g →
      I a (k + l.length) (l.foldl (op a) g) := by
    intro l
    induction l with
    | nil => intro g k _ h; simpa using h
    | cons b l ih =>
      intro g k hl h
      simp only [List.foldl_cons, List.length_cons]
      have := ih (op a g b) (k + 1) (fun b' hb' => hl b' (by simp [hb']))
        (hstep a k g b h (hl b (by simp)))
      rwa [show k + 1 + l.length = k + (l.length + 1) by omega] at this
  apply hB a pre.length
  · simpa using key pre (g0 a) 0 (fun b hb => by rw [hps]; exact List.mem_append_left _ hb) (h0 a)
  · rw [hps]; simp
theorem enc_nat (x : ℕ) : (enc x).length = x.size := Nat.size_eq_bits_len x
theorem enc_pair {β γ : Type} [Coding β] [Coding γ] (x : β × γ) :
    (enc x).length = 2 * (enc x.1).length + 1 + (enc x.2).length :=
  encodePair_length _ _ x
theorem enc_list_le {β : Type} [Coding β] (l : List β) (S : ℕ)
    (h : ∀ v ∈ l, (enc v).length ≤ S) : (enc l).length ≤ l.length * (2 * S + 1) :=
  EncodedList.length_bound enc l S h
theorem enc_list_length {β : Type} [Coding β] (l : List β) : l.length ≤ (enc l).length :=
  EncodedList.length_le enc l
theorem enc_list_mem {β : Type} [Coding β] (l : List β) (v : β) (h : v ∈ l) :
    (enc v).length ≤ (enc l).length :=
  EncodedList.member_length enc l v h
theorem size_add (a b : ℕ) : (a + b).size ≤ a.size + b.size + 1 := by
  rw [Nat.size_le]
  have ha := Nat.lt_size_self a
  have hb := Nat.lt_size_self b
  rw [pow_succ, pow_add]
  have h1 : 1 ≤ 2 ^ a.size := Nat.one_le_two_pow
  have h2 : 1 ≤ 2 ^ b.size := Nat.one_le_two_pow
  nlinarith
theorem div_base : Poly (fun x : ℕ × ℕ => x.1 / x.2) := Poly.of_program PolyProgram.natDiv
theorem mod_base : Poly (fun x : ℕ × ℕ => x.1 % x.2) := Poly.of_program PolyProgram.natMod
variable {α : Type} [Coding α]
@[fun_prop] theorem poly_nat_div {a b : α → ℕ} (ha : Poly a) (hb : Poly b) :
    Poly (fun x => a x / b x) := Poly.comp div_base (Poly.pair ha hb)
@[fun_prop] theorem poly_nat_mod {a b : α → ℕ} (ha : Poly a) (hb : Poly b) :
    Poly (fun x => a x % b x) := Poly.comp mod_base (Poly.pair ha hb)
theorem sum_base : Poly (fun l : List ℕ => l.sum) := by
  have := FptBridge.poly_foldl_grow (α := List ℕ) (β := ℕ) (γ := ℕ) (op := fun _ g b => g + b)
    (xs := fun l => l) (g0 := fun _ => 0) (by fun_prop) (by fun_prop) (by fun_prop) 1 0
    (by intro a g b; simp only [enc_nat, Polynomial.eval_zero]; have := size_add g b; omega)
  simpa [List.sum_eq_foldl_nat] using this
@[fun_prop] theorem poly_list_sum {l : α → List ℕ} (h : Poly l) : Poly (fun x => (l x).sum) :=
  Poly.comp sum_base h
theorem bits_base : Poly (Nat.bits : ℕ → List Bool) := Poly.of_program PolyProgram.natAsList
theorem size_base : Poly Nat.size := Poly.of_program PolyProgram.natSize
@[fun_prop] theorem poly_bits {n : α → ℕ} (h : Poly n) : Poly (fun x => (n x).bits) :=
  Poly.comp bits_base h
@[fun_prop] theorem poly_size {n : α → ℕ} (h : Poly n) : Poly (fun x => (n x).size) :=
  Poly.comp size_base h
theorem testBit_eq_bits_getD (n i : ℕ) : n.testBit i = n.bits.getD i false := by
  induction n using Nat.binaryRec' generalizing i with
  | zero => simp
  | bit b n h ih =>
    rw [Nat.bits_append_bit _ _ h]
    cases i with
    | zero => simp
    | succ i => simp [Nat.testBit_bit_succ, ih]
@[fun_prop] theorem poly_testBit {n i : α → ℕ} (hn : Poly n) (hi : Poly i) :
    Poly (fun x => (n x).testBit (i x)) := by
  have : (fun x => (n x).testBit (i x)) = fun x => ((n x).bits)[i x]?.getD false := by
    funext x; rw [testBit_eq_bits_getD, List.getD_eq_getElem?_getD]
  rw [this]; fun_prop
theorem bitValue_pow (n : ℕ) : QMCNumericRuntime.bitValue (List.replicate n false ++ [true]) = 2 ^ n := by
  induction n with
  | zero => simp [QMCNumericRuntime.bitValue]
  | succ n ih => simp [List.replicate_succ, QMCNumericRuntime.bitValue, ih, pow_succ]; ring
@[fun_prop] theorem poly_pow_length {β : Type} [Coding β] [Inhabited β] {l : α → List β} (h : Poly l) :
    Poly (fun x => 2 ^ (l x).length) := by
  have : (fun x => 2 ^ (l x).length) =
      fun x => QMCNumericRuntime.bitValue ((l x).map (fun _ => false) ++ [true]) := by
    funext x; rw [← bitValue_pow]; simp
  rw [this]
  have hb := QMCNumericRuntime.bitValue_poly
  fun_prop
theorem int_add_base : Poly (fun x : ℤ × ℤ => x.1 + x.2) := Poly.of_program PolyProgram.intAdd
theorem int_sub_base : Poly (fun x : ℤ × ℤ => x.1 - x.2) := Poly.of_program PolyProgram.intSub
theorem int_mul_base : Poly (fun x : ℤ × ℤ => x.1 * x.2) := Poly.of_program PolyProgram.intMul
theorem int_neg_base : Poly (fun x : ℤ => -x) := Poly.of_program PolyProgram.intNeg
theorem int_ofNat_base : Poly (fun x : ℕ => (x : ℤ)) := Poly.of_program PolyProgram.intOfNat
theorem int_abs_base : Poly (fun x : ℤ => x.natAbs) := Poly.of_program PolyProgram.intAbs
theorem int_lt_base : Poly (fun x : ℤ × ℤ => decide (x.1 < x.2)) := Poly.of_program PolyProgram.intLT
theorem int_eq_base : Poly (fun x : ℤ × ℤ => decide (x.1 = x.2)) := Poly.of_program PolyProgram.intEQ
@[fun_prop] theorem poly_int_add {a b : α → ℤ} (ha : Poly a) (hb : Poly b) :
    Poly (fun x => a x + b x) := Poly.comp int_add_base (Poly.pair ha hb)
@[fun_prop] theorem poly_int_sub {a b : α → ℤ} (ha : Poly a) (hb : Poly b) :
    Poly (fun x => a x - b x) := Poly.comp int_sub_base (Poly.pair ha hb)
@[fun_prop] theorem poly_int_mul {a b : α → ℤ} (ha : Poly a) (hb : Poly b) :
    Poly (fun x => a x * b x) := Poly.comp int_mul_base (Poly.pair ha hb)
@[fun_prop] theorem poly_int_neg {a : α → ℤ} (ha : Poly a) : Poly (fun x => -a x) :=
  Poly.comp int_neg_base ha
@[fun_prop] theorem poly_int_ofNat {a : α → ℕ} (ha : Poly a) : Poly (fun x => (a x : ℤ)) :=
  Poly.comp int_ofNat_base ha
@[fun_prop] theorem poly_int_natAbs {a : α → ℤ} (ha : Poly a) : Poly (fun x => (a x).natAbs) :=
  Poly.comp int_abs_base ha
@[fun_prop] theorem poly_int_lt {a b : α → ℤ} (ha : Poly a) (hb : Poly b) :
    Poly (fun x => decide (a x < b x)) := Poly.comp int_lt_base (Poly.pair ha hb)
@[fun_prop] theorem poly_int_eq {a b : α → ℤ} (ha : Poly a) (hb : Poly b) :
    Poly (fun x => decide (a x = b x)) := Poly.comp int_eq_base (Poly.pair ha hb)
theorem int_emod_nat (z : ℤ) (D : ℕ) (hD : 0 < D) : z % (D:ℤ) = if 0 ≤ z then ((z.natAbs % D : ℕ) : ℤ)
    else (if z.natAbs % D = 0 then 0 else ((D - z.natAbs % D : ℕ) : ℤ)) := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg z
  · simp
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    have hneg : ¬ (0 ≤ -(n:ℤ)) := by omega
    rw [if_neg hneg]
    simp only [Int.natAbs_neg, Int.natAbs_natCast]
    have hn' : (n:ℤ) = D * (n / D : ℕ) + (n % D : ℕ) := by exact_mod_cast (Nat.div_add_mod n D).symm
    have hs : n % D < D := Nat.mod_lt _ hD
    split_ifs with h0
    · rw [h0] at hn'
      have : -(n:ℤ) = D * (-((n / D : ℕ) : ℤ)) := by rw [hn']; ring
      rw [this, Int.mul_emod_right]
    · have : -(n:ℤ) = ((D - n % D : ℕ) : ℤ) + D * (-((n / D : ℕ) : ℤ) - 1) := by
        rw [Nat.cast_sub hs.le]; rw [hn']; ring
      rw [this, Int.add_mul_emod_self_left]
      apply Int.emod_eq_of_lt <;> omega
theorem int_emod_nat' (z : ℤ) (D : ℕ) : z % (D:ℤ) = if D = 0 then z else if 0 ≤ z then ((z.natAbs % D : ℕ) : ℤ)
    else (if z.natAbs % D = 0 then 0 else ((D - z.natAbs % D : ℕ) : ℤ)) := by
  by_cases h : D = 0
  · subst h; simp
  · rw [if_neg h]; exact int_emod_nat z D (Nat.pos_of_ne_zero h)
@[fun_prop] theorem poly_int_emod {z : α → ℤ} {D : α → ℕ} (hz : Poly z) (hD : Poly D) :
    Poly (fun x => z x % (D x : ℤ)) := by
  have : (fun x => z x % (D x : ℤ)) = fun x => if D x = 0 then z x else if 0 ≤ z x then
      (((z x).natAbs % D x : ℕ) : ℤ) else (if (z x).natAbs % D x = 0 then 0 else ((D x - (z x).natAbs % D x : ℕ) : ℤ)) := by
    funext x; exact int_emod_nat' _ _
  rw [this]
  have h0 : Poly (fun x => decide (0 ≤ z x)) := by
    have : (fun x => decide (0 ≤ z x)) = fun x => !decide (z x < 0) := by
      funext x; by_cases hx : z x < 0 <;> simp [hx] <;> omega
    rw [this]; fun_prop
  fun_prop
@[fun_prop] theorem poly_int_toNat {z : α → ℤ} (hz : Poly z) : Poly (fun x => (z x).toNat) := by
  have : (fun x => (z x).toNat) = fun x => if decide (z x < 0) then 0 else (z x).natAbs := by
    funext x; split_ifs with h
    · simp at h; omega
    · simp at h; omega
  rw [this]; fun_prop
@[fun_prop] theorem poly_range_length {β : Type} [Coding β] [Inhabited β] {l : α → List β}
    (h : Poly l) : Poly (fun x => List.range (l x).length) :=
  Poly.comp (f := fun xs : List β => List.range xs.length) (g := l) Poly.list_indices h
@[fun_prop] theorem poly_getD {β : Type} [Coding β] [Inhabited β] {l : α → List β} {i : α → ℕ}
    {d : α → β} (hl : Poly l) (hi : Poly i) (hd : Poly d) : Poly (fun x => (l x).getD (i x) (d x)) := by
  have : (fun x => (l x).getD (i x) (d x)) =
      fun x => if decide (i x < (l x).length) then (l x)[i x]?.getD default else d x := by
    funext x
    by_cases h : i x < (l x).length
    · simp [h, List.getD_eq_getElem?_getD]
    · simp [h, List.getD_eq_getElem?_getD]
  rw [this]; fun_prop
theorem int_sum_base : Poly (fun l : List ℤ => l.sum) := by
  have : (fun l : List ℤ => l.sum) = fun l => ((l.map (fun z : ℤ => (z : ℚ))).sum).num := by
    funext l
    have : ((l.map (fun z : ℤ => (z : ℚ))).sum) = ((l.sum : ℤ) : ℚ) := by push_cast; rfl
    rw [this, Rat.num_intCast]
  rw [this]
  have hn : Poly (fun q : ℚ => q.num) := Poly.of_program PolyProgram.ratNum
  have hs : Poly (fun l : List ℚ => l.sum) := Poly.of_program PolyProgram.ratSum
  fun_prop
@[fun_prop] theorem poly_int_list_sum {l : α → List ℤ} (h : Poly l) : Poly (fun x => (l x).sum) :=
  Poly.comp (f := fun l : List ℤ => l.sum) (g := l) int_sum_base h
@[fun_prop] theorem poly_rat_list_sum {l : α → List ℚ} (h : Poly l) : Poly (fun x => (l x).sum) :=
  Poly.comp (f := fun l : List ℚ => l.sum) (g := l) (Poly.of_program PolyProgram.ratSum) h
@[fun_prop] theorem poly_rat_list_prod {l : α → List ℚ} (h : Poly l) : Poly (fun x => (l x).prod) :=
  Poly.comp (f := fun l : List ℚ => l.prod) (g := l) (Poly.of_program PolyProgram.ratProd) h
@[fun_prop] theorem poly_ratNum {q : α → ℚ} (hq : Poly q) : Poly (fun y => (q y).num) :=
  Poly.comp (f := fun q : ℚ => q.num) (g := q) (Poly.of_program PolyProgram.ratNum) hq
@[fun_prop] theorem poly_ratDen {q : α → ℚ} (hq : Poly q) : Poly (fun y => (q y).den) :=
  Poly.comp (f := fun q : ℚ => q.den) (g := q) (Poly.of_program PolyProgram.ratDen) hq
@[fun_prop] theorem poly_rat_add {f g : α → ℚ} (hf : Poly f) (hg : Poly g) : Poly (fun x => f x + g x) :=
  Poly.comp Poly.rat_add (Poly.pair hf hg)
@[fun_prop] theorem poly_rat_sub {f g : α → ℚ} (hf : Poly f) (hg : Poly g) : Poly (fun x => f x - g x) :=
  Poly.comp Poly.rat_sub (Poly.pair hf hg)
@[fun_prop] theorem poly_rat_mul {f g : α → ℚ} (hf : Poly f) (hg : Poly g) : Poly (fun x => f x * g x) :=
  Poly.comp Poly.rat_mul (Poly.pair hf hg)
@[fun_prop] theorem poly_rat_div {f g : α → ℚ} (hf : Poly f) (hg : Poly g) : Poly (fun x => f x / g x) :=
  Poly.comp Poly.rat_div (Poly.pair hf hg)
@[fun_prop] theorem poly_rat_neg {f : α → ℚ} (hf : Poly f) : Poly (fun x => - f x) :=
  Poly.comp Poly.rat_neg hf
@[fun_prop] theorem poly_rat_ofInt {f : α → ℤ} (hf : Poly f) : Poly (fun x => ((f x : ℤ) : ℚ)) :=
  Poly.comp Poly.rat_ofInt hf
@[fun_prop] theorem poly_rat_ofNat {f : α → ℕ} (hf : Poly f) : Poly (fun x => ((f x : ℕ) : ℚ)) :=
  Poly.comp Poly.rat_ofNat hf
@[fun_prop] theorem poly_nat_add {f g : α → ℕ} (hf : Poly f) (hg : Poly g) : Poly (fun x => f x + g x) :=
  Poly.comp Poly.nat_add (Poly.pair hf hg)
@[fun_prop] theorem poly_nat_sub {f g : α → ℕ} (hf : Poly f) (hg : Poly g) : Poly (fun x => f x - g x) :=
  Poly.comp Poly.nat_sub (Poly.pair hf hg)
@[fun_prop] theorem poly_nat_mul {f g : α → ℕ} (hf : Poly f) (hg : Poly g) : Poly (fun x => f x * g x) :=
  Poly.comp Poly.nat_mul (Poly.pair hf hg)
@[fun_prop] theorem poly_bool_and {f g : α → Bool} (hf : Poly f) (hg : Poly g) : Poly (fun x => f x && g x) :=
  Poly.comp Poly.bool_and (Poly.pair hf hg)
end ChvatalOneHard398.SAT.L25P
end
section
set_option linter.unusedSectionVars false
namespace ChvatalOneHard398.SAT.L25
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic ChvatalOneHard398.SAT.L25P
section P
variable {α : Type} [Coding α] [Inhabited α]
@[fun_prop] theorem poly_rng {β : Type} [Coding β] [Inhabited β] {L : α → List β} {k : α → ℕ}
    (hL : Poly L) (hk : Poly k) : Poly (fun x => rng (L x).length (k x)) := by
  unfold rng; fun_prop
@[fun_prop] theorem poly_entQ {L : α → List (List ℚ)} {i j : α → ℕ}
    (hL : Poly L) (hi : Poly i) (hj : Poly j) : Poly (fun x => entQ (L x) (i x) (j x)) := by
  unfold entQ; fun_prop
@[fun_prop] theorem poly_entZ {L : α → List (List ℤ)} {i j : α → ℕ}
    (hL : Poly L) (hi : Poly i) (hj : Poly j) : Poly (fun x => entZ (L x) (i x) (j x)) := by
  unfold entZ; fun_prop
@[fun_prop] theorem poly_mat2 {β : Type} [Coding β] [Inhabited β] {L : α → List (List ℚ)}
    {F : α → ℕ → ℕ → β} (hL : Poly L) (hF : Poly (fun p : α × ℕ × ℕ => F p.1 p.2.1 p.2.2)) :
    Poly (fun x => mat2 (L x).length (F x)) := by
  unfold mat2
  have h1 : Poly (fun p : α × ℕ => (List.range (L p.1).length).map (F p.1 p.2)) := by
    have : Poly (fun q : (α × ℕ) × ℕ => F q.1.1 q.1.2 q.2) :=
      Poly.comp (f := fun p : α × ℕ × ℕ => F p.1 p.2.1 p.2.2) (g := fun q : (α × ℕ) × ℕ =>
        (q.1.1, q.1.2, q.2)) hF (by fun_prop)
    fun_prop
  fun_prop
variable (red : List (List ℤ) → List (List ℤ)) (det : List (List ℤ) → ℤ)
  (hred : Poly red) (hdet : Poly det)
@[fun_prop] theorem poly_dX {X : α → Inp} (hX : Poly X) : Poly (fun x => dX (X x)) := by
  unfold dX dN mX; fun_prop
include hred in
@[fun_prop] theorem poly_cX {X : α → Inp} {i j : α → ℕ} (hX : Poly X) (hi : Poly i) (hj : Poly j) :
    Poly (fun x => cX red (X x) (i x) (j x)) := by
  unfold cX BzX mX
  have hB : Poly (fun x => mat2 (X x).1.2.1.length
      (fun i j => (entQ (X x).1.2.1 i j * dX (X x)).num)) := by
    apply poly_mat2 (by fun_prop)
    fun_prop
  have hR : Poly (fun x => red (mat2 (X x).1.2.1.length
      (fun i j => (entQ (X x).1.2.1 i j * dX (X x)).num))) := Poly.comp hred hB
  fun_prop
@[fun_prop] theorem poly_decide_and {p q : α → Prop} [DecidablePred p] [DecidablePred q]
    (hp : Poly (fun x => decide (p x))) (hq : Poly (fun x => decide (q x))) :
    Poly (fun x => decide (p x ∧ q x)) := by
  have : (fun x => decide (p x ∧ q x)) = fun x => decide (p x) && decide (q x) := by
    funext x; simp
  rw [this]; fun_prop
@[fun_prop] theorem poly_rat_abs {q : α → ℚ} (hq : Poly q) : Poly (fun x => |q x|) := by
  have : (fun x => |q x|) = fun x => if q x < 0 then - q x else q x := by
    funext x; split_ifs with h
    · exact abs_of_neg h
    · exact abs_of_nonneg (not_lt.mp h)
  rw [this]; fun_prop
include hred in
@[fun_prop] theorem poly_gramN {X : α → Inp} {a b : α → ℕ} (hX : Poly X) (ha : Poly a) (hb : Poly b) :
    Poly (fun x => gramN (mX (X x)) (cX red (X x)) (a x) (b x)) := by
  unfold gramN mX; fun_prop
include hred in
@[fun_prop] theorem poly_rvecN {X : α → Inp} {k a : α → ℕ} (hX : Poly X) (hk : Poly k) (ha : Poly a) :
    Poly (fun x => rvecN (mX (X x)) (cX red (X x)) (k x) (a x)) := by
  unfold rvecN mX; fun_prop
include hred in
@[fun_prop] theorem poly_gramRows {X : α → Inp} {k : α → ℕ} (hX : Poly X) (hk : Poly k) :
    Poly (fun x => gramRows (mX (X x)) (cX red (X x)) (k x)) := by
  unfold gramRows
  have e : ∀ x, mX (X x) = (X x).1.2.1.length := fun x => rfl
  simp only [e]
  fun_prop
include hred in
@[fun_prop] theorem poly_cramRows {X : α → Inp} {k a : α → ℕ} (hX : Poly X) (hk : Poly k) (ha : Poly a) :
    Poly (fun x => cramRows (mX (X x)) (cX red (X x)) (k x) (a x)) := by
  unfold cramRows
  have e : ∀ x, mX (X x) = (X x).1.2.1.length := fun x => rfl
  simp only [e]
  fun_prop
include hred hdet in
@[fun_prop] theorem poly_kapN {X : α → Inp} {k a : α → ℕ} (hX : Poly X) (hk : Poly k) (ha : Poly a) :
    Poly (fun x => kapN det (mX (X x)) (cX red (X x)) (k x) (a x)) := by
  unfold kapN; fun_prop
include hred hdet in
@[fun_prop] theorem poly_gsvN {X : α → Inp} {k i : α → ℕ} (hX : Poly X) (hk : Poly k) (hi : Poly i) :
    Poly (fun x => gsvN det (mX (X x)) (cX red (X x)) (k x) (i x)) := by
  unfold gsvN
  have e : ∀ x, mX (X x) = (X x).1.2.1.length := fun x => rfl
  simp only [e]
  fun_prop
include hred hdet in
@[fun_prop] theorem poly_NNN {X : α → Inp} {k : α → ℕ} (hX : Poly X) (hk : Poly k) :
    Poly (fun x => NNN det (mX (X x)) (cX red (X x)) (k x)) := by
  unfold NNN
  have e : ∀ x, mX (X x) = (X x).1.2.1.length := fun x => rfl
  simp only [e]
  fun_prop
@[fun_prop] theorem poly_tCX {X : α → Inp} {i : α → ℕ} (hX : Poly X) (hi : Poly i) :
    Poly (fun x => tCX (X x) (i x)) := by
  unfold tCX; fun_prop
include hred hdet in
@[fun_prop] theorem poly_alX {X : α → Inp} {k : α → ℕ} (hX : Poly X) (hk : Poly k) :
    Poly (fun x => alX red det (X x) (k x)) := by
  unfold alX alphN
  have e : ∀ x, mX (X x) = (X x).1.2.1.length := fun x => rfl
  simp only [e]
  fun_prop
include hred hdet in
@[fun_prop] theorem poly_muX {X : α → Inp} {l k : α → ℕ} (hX : Poly X) (hl : Poly l) (hk : Poly k) :
    Poly (fun x => muX red det (X x) (l x) (k x)) := by
  unfold muX muN
  have e : ∀ x, mX (X x) = (X x).1.2.1.length := fun x => rfl
  simp only [e]
  fun_prop
include hred hdet in
@[fun_prop] theorem poly_KX {X : α → Inp} (hX : Poly X) : Poly (fun x => KX red det (X x)) := by
  unfold KX Kbd Abd
  have e : ∀ x, mX (X x) = (X x).1.2.1.length := fun x => rfl
  have e2 : ∀ x, (3/2 : ℚ)^((X x).1.2.1.length) =
      ((List.range (X x).1.2.1.length).map (fun _ => (3/2 : ℚ))).prod := by
    intro x; simp
  simp only [e, e2]
  fun_prop
end P
end ChvatalOneHard398.SAT.L25
end
section
set_option linter.unusedSectionVars false
namespace ChvatalOneHard398.SAT.L25
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic ChvatalOneHard398.SAT.L25P
theorem int_div_nat (z : ℤ) (d : ℕ) (hd : 0 < d) : z / (d : ℤ) =
    if 0 ≤ z then ((z.natAbs / d : ℕ) : ℤ) else -(((z.natAbs + d - 1) / d : ℕ) : ℤ) := by
  split_ifs with h
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
    simp
  · have hz : z = -(z.natAbs : ℤ) := by omega
    set n := z.natAbs with hn
    set q := (n + d - 1) / d with hq
    rw [← Rat.floor_intCast_div_natCast, Int.floor_eq_iff]
    have h1 : q * d ≤ n + d - 1 := Nat.div_mul_le_self _ _
    have h2 : n + d - 1 < d * ((n + d - 1) / d + 1) := Nat.lt_mul_div_succ _ hd
    have hn0 : 0 < n := by omega
    have h3 : n ≤ q * d := by
      have : n + d - 1 < d * (q + 1) := h2
      rw [mul_add, mul_one, mul_comm] at this
      omega
    have h4 : q * d < n + d := by omega
    have hdq : (0:ℚ) < d := by exact_mod_cast hd
    have h3' : (n : ℚ) ≤ (q : ℚ) * d := by exact_mod_cast h3
    have h4' : (q : ℚ) * d < n + d := by exact_mod_cast h4
    rw [hz]
    push_cast
    constructor
    · rw [le_div_iff₀ hdq]; linarith
    · rw [div_lt_iff₀ hdq]; linarith
theorem rnd_eq (q : ℚ) : rnd q = if 0 ≤ (q + 1/2).num then (((q + 1/2).num.natAbs / (q + 1/2).den : ℕ) : ℤ)
    else -((((q + 1/2).num.natAbs + (q + 1/2).den - 1) / (q + 1/2).den : ℕ) : ℤ) := by
  unfold rnd
  rw [Rat.floor_def', int_div_nat _ _ (q + 1/2).den_pos]
theorem clampZ_eq (K : ℚ) (z : ℤ) : clampZ K z = if ((z.natAbs : ℕ) : ℚ) ≤ K then z else 0 := by
  unfold clampZ
  have : (((|z| : ℤ)) : ℚ) = ((z.natAbs : ℕ) : ℚ) := by
    simp [Nat.cast_natAbs, Int.cast_abs]
  rw [this]
section P
variable {α : Type} [Coding α] [Inhabited α]
@[fun_prop] theorem poly_int_nonneg {z : α → ℤ} (hz : Poly z) : Poly (fun x => decide (0 ≤ z x)) := by
  have : (fun x => decide (0 ≤ z x)) = fun x => !decide (z x < 0) := by
    funext x; by_cases hx : z x < 0 <;> simp [hx] <;> omega
  rw [this]; fun_prop
@[fun_prop] theorem poly_rnd {q : α → ℚ} (hq : Poly q) : Poly (fun x => rnd (q x)) := by
  simp only [rnd_eq]; fun_prop
@[fun_prop] theorem poly_clampZ {K : α → ℚ} {z : α → ℤ} (hK : Poly K) (hz : Poly z) :
    Poly (fun x => clampZ (K x) (z x)) := by
  simp only [clampZ_eq]; fun_prop
@[fun_prop] theorem poly_rat_min {a b : α → ℚ} (ha : Poly a) (hb : Poly b) :
    Poly (fun x => min (a x) (b x)) := by
  have : (fun x => min (a x) (b x)) = fun x => if a x ≤ b x then a x else b x := by
    funext x; split_ifs with h
    · exact min_eq_left h
    · exact min_eq_right (le_of_lt (not_le.mp h))
  rw [this]; fun_prop
end P
theorem enc_int_len (z : ℤ) : (enc z).length = 3 + z.natAbs.size := by
  show (Signed.encode z).length = _
  simp [Signed.encode, Signed.parts, encodeBool, Nat.size_eq_bits_len]
  try omega
theorem enc_rat_len (q : ℚ) : (enc q).length = 2 * (3 + q.num.natAbs.size) + 1 + q.den.size := by
  show (Ratio.encode q).length = _
  simp [Ratio.encode, Ratio.parts, Signed.encode, Signed.parts, encodeBool, Nat.size_eq_bits_len]
theorem enc_clampZ (K : ℚ) (z : ℤ) : (enc (clampZ K z)).length ≤ (enc K).length + 3 := by
  rw [enc_int_len, enc_rat_len]
  unfold clampZ
  split_ifs with h
  · have hK0 : 0 ≤ K := le_trans (by positivity) h
    have hnum : 0 ≤ K.num := Rat.num_nonneg.mpr hK0
    have hle : z.natAbs ≤ K.num.natAbs := by
      have hKn : K ≤ (K.num : ℚ) := by
        have h := Rat.num_div_den K
        have hd : (1:ℚ) ≤ K.den := by exact_mod_cast K.den_pos
        have hn : (0:ℚ) ≤ K.num := by exact_mod_cast hnum
        nth_rewrite 1 [← h]
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      have : ((z.natAbs : ℕ) : ℚ) ≤ ((K.num.natAbs : ℕ) : ℚ) := by
        have e1 : ((z.natAbs : ℕ) : ℚ) = (((|z| : ℤ)) : ℚ) := by
          simp [Nat.cast_natAbs, Int.cast_abs]
        have e2 : ((K.num.natAbs : ℕ) : ℚ) = (K.num : ℚ) := by
          rw [Nat.cast_natAbs, Int.cast_abs, abs_of_nonneg (by exact_mod_cast hnum)]
        rw [e1, e2]; linarith
      exact_mod_cast this
    have := Nat.size_le_size hle
    omega
  · simp
theorem enc_min_le (a b : ℚ) : (enc (min a b)).length ≤ (enc a).length + 1 * (2 * (enc b).length + 1) := by
  rcases min_choice a b with h | h <;> rw [h] <;> omega
theorem enc_cons_len {β : Type} [Coding β] (h : β) (t : List β) :
    (enc (h :: t)).length = 2 * (enc h).length + 1 + (enc t).length :=
  EncodedList.cons_length enc h t
end ChvatalOneHard398.SAT.L25
end
section
set_option linter.unusedSectionVars false
namespace ChvatalOneHard398.SAT.L25
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic ChvatalOneHard398.SAT.L25P
open OnlineCRS.Combine
section P
variable (red : List (List ℤ) → List (List ℤ)) (det : List (List ℤ) → ℤ)
  (hred : Poly red) (hdet : Poly det)
include hred hdet in
theorem poly_opY : Poly (fun p : Inp × (List ℤ × ℕ) =>
    opY (mX p.1) (alX red det p.1) (muX red det p.1) (KX red det p.1) p.2.1 p.2.2) := by
  unfold opY
  have e : ∀ X : Inp, mX X = X.1.2.1.length := fun X => rfl
  simp only [e]
  fun_prop
include hred hdet in
theorem poly_ylX0 : Poly (fun X : Inp => ylX red det X) := by
  unfold ylX
  have hK := (poly_KX red det hred hdet (X := fun X : Inp => X) Poly.identity)
  refine FptBridge.poly_foldl_grow (op := fun a g b => opY (mX a) (alX red det a) (muX red det a)
    (KX red det a) g b) (poly_opY red det hred hdet) ?_ (Automatic.Poly.const _) 0
    (Polynomial.C 2 * hK.program.sizeBound + Polynomial.C 7) ?_
  · unfold mX; fun_prop
  · intro a g b
    unfold opY
    rw [enc_cons_len]
    have h1 := enc_clampZ (KX red det a) (rnd (alX red det a (mX a - (b + 1)) -
      ((rng (mX a) b).map (fun i => muX red det a (mX a - (b+1) + 1 + i) (mX a - (b+1)) *
        ((g.getD i 0 : ℤ) : ℚ))).sum))
    have h2 := hK.program.length_bound a
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
    omega
include hred hdet in
@[fun_prop] theorem poly_yX {α : Type} [Coding α] [Inhabited α] {X : α → Inp} {k : α → ℕ}
    (hX : Poly X) (hk : Poly k) : Poly (fun x => yX red det (X x) (k x)) := by
  unfold yX
  have := Poly.comp (poly_ylX0 red det hred hdet) hX
  fun_prop
include hred hdet in
theorem poly_tau2X0 : Poly (fun X : Inp => tau2X red det X) := by
  unfold tau2X minFold
  refine FptBridge.poly_foldl_grow (op := fun _ g b => min g b) ?_ ?_ ?_ 1 0 ?_
  · fun_prop
  · have e : ∀ X : Inp, mX X = X.1.2.1.length := fun X => rfl
    simp only [e, sq]; fun_prop
  · have e : ∀ X : Inp, mX X = X.1.2.1.length := fun X => rfl
    simp only [e, sq]; fun_prop
  · intro a g b
    have := enc_min_le g b
    simp only [Polynomial.eval_zero]
    omega
end P
def LupP (q : ℚ) : List ℕ :=
  (List.range (Nat.bits q.num.natAbs).length).filter
    (fun j => decide (2 * (j + 1) < Nat.size (q.num.toNat / q.den)))
def LdownP (q : ℚ) : List ℕ :=
  (List.range (true :: Nat.bits q.den).length).filter
    (fun j => decide (q ≤ 0) || decide (2 * j < Nat.size ((q.den - 1) / q.num.toNat)))
theorem up_iff (q : ℚ) (hq : 0 < q) (j : ℕ) :
    (4:ℚ)^(j+1) ≤ q ↔ 2 * (j + 1) < Nat.size (q.num.toNat / q.den) := by
  have hnum : 0 < q.num := Rat.num_pos.mpr hq
  set a := q.num.toNat with ha
  set b := q.den with hb
  have hb0 : 0 < b := q.den_pos
  have haq : (a : ℚ) = (q.num : ℚ) := by rw [ha]; exact_mod_cast Int.toNat_of_nonneg hnum.le
  have hqe : q = (a : ℚ) / b := by rw [haq, hb]; exact (Rat.num_div_den q).symm
  rw [Nat.lt_size, pow_mul, show (2:ℕ)^2 = 4 by norm_num, Nat.le_div_iff_mul_le hb0, hqe,
    le_div_iff₀ (by exact_mod_cast hb0)]
  norm_cast
theorem down_iff (q : ℚ) (j : ℕ) :
    (4:ℚ)^j * q < 1 ↔ (q ≤ 0 ∨ 2 * j < Nat.size ((q.den - 1) / q.num.toNat)) := by
  by_cases hq : q ≤ 0
  · simp only [hq, true_or, iff_true]
    have : (4:ℚ)^j * q ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hq
    linarith
  · push Not at hq
    simp only [not_le.mpr hq, false_or]
    have hnum : 0 < q.num := Rat.num_pos.mpr hq
    set a := q.num.toNat with ha
    set b := q.den with hb
    have hb0 : 0 < b := q.den_pos
    have ha0 : 0 < a := by omega
    have haq : (a : ℚ) = (q.num : ℚ) := by rw [ha]; exact_mod_cast Int.toNat_of_nonneg hnum.le
    have hqe : q = (a : ℚ) / b := by rw [haq, hb]; exact (Rat.num_div_den q).symm
    rw [Nat.lt_size, pow_mul, show (2:ℕ)^2 = 4 by norm_num, Nat.le_div_iff_mul_le ha0, hqe,
      mul_div_assoc', div_lt_iff₀ (by exact_mod_cast hb0), one_mul]
    constructor
    · intro h; have : 4^j * a < b := by exact_mod_cast h
      omega
    · intro h; have : 4^j * a < b := by omega
      exact_mod_cast this
theorem kUp_eq (q : ℚ) (hq : 0 < q) : kUp q = (LupP q).length := by
  unfold kUp LupP
  rw [Nat.size_eq_bits_len]
  congr 1
  apply List.filter_congr
  intro j _
  rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq]
  exact up_iff q hq j
theorem kDown_eq (q : ℚ) : kDown q = (LdownP q).length := by
  unfold kDown LdownP
  rw [List.length_cons, Nat.size_eq_bits_len]
  congr 1
  apply List.filter_congr
  intro j _
  rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq, Bool.or_eq_true]
  exact down_iff q j
theorem two_zpow_kk (q : ℚ) : (2:ℚ)^(kk q) =
    if 1 ≤ q then 1 / (((2 ^ (LupP q).length : ℕ)) : ℚ) else (((2 ^ (LdownP q).length : ℕ)) : ℚ) := by
  unfold kk
  split_ifs with h
  · rw [kUp_eq q (by linarith), zpow_neg, zpow_natCast]; push_cast; ring
  · rw [kDown_eq q, zpow_natCast]; push_cast; ring
section P2
variable {α : Type} [Coding α] [Inhabited α]
@[fun_prop] theorem poly_bool_or {f g : α → Bool} (hf : Poly f) (hg : Poly g) : Poly (fun x => f x || g x) :=
  Poly.comp Poly.bool_or (Poly.pair hf hg)
@[fun_prop] theorem poly_two_zpow_kk {q : α → ℚ} (hq : Poly q) : Poly (fun x => (2:ℚ)^(kk (q x))) := by
  simp only [two_zpow_kk]
  unfold LupP LdownP
  fun_prop
variable (red : List (List ℤ) → List (List ℤ)) (det : List (List ℤ) → ℤ)
  (hred : Poly red) (hdet : Poly det)
include hred hdet in
@[fun_prop] theorem poly_SX {X : α → Inp} (hX : Poly X) : Poly (fun x => SX red det (X x)) := by
  unfold SX
  have ht := Poly.comp (poly_tau2X0 red det hred hdet) hX
  have e2 : ∀ x, (3/2 : ℚ)^(mX (X x)) =
      ((List.range (X x).1.2.1.length).map (fun _ => (3/2 : ℚ))).prod := by
    intro x; simp [mX]
  simp only [e2]
  fun_prop
include hred hdet in
@[fun_prop] theorem poly_v0X {X : α → Inp} {i : α → ℕ} (hX : Poly X) (hi : Poly i) :
    Poly (fun x => v0X red det (X x) (i x)) := by
  unfold v0X
  have e : ∀ x, mX (X x) = (X x).1.2.1.length := fun x => rfl
  simp only [e]
  fun_prop
include hred hdet in
@[fun_prop] theorem poly_M0X {X : α → Inp} {i j : α → ℕ} (hX : Poly X) (hi : Poly i) (hj : Poly j) :
    Poly (fun x => M0X red det (X x) (i x) (j x)) := by
  unfold M0X; fun_prop
include hred hdet in
@[fun_prop] theorem poly_tX {X : α → Inp} {i : α → ℕ} (hX : Poly X) (hi : Poly i) :
    Poly (fun x => tX red det (X x) (i x)) := by
  unfold tX; fun_prop
end P2
section P3
variable {α : Type} [Coding α] [Inhabited α]
@[fun_prop] theorem poly_frameC {f : α → List Sym} (hf : Poly f) : Poly (fun x => frame (f x)) :=
  Codec.frame_poly_comp hf
@[fun_prop] theorem poly_encNatC {f : α → ℕ} (hf : Poly f) : Poly (fun x => encNat (f x)) :=
  Poly.comp Codec.encNat_poly hf
@[fun_prop] theorem poly_encRatC {f : α → ℚ} (hf : Poly f) : Poly (fun x => encRat (f x)) :=
  Poly.comp Codec.encRat_poly hf
@[fun_prop] theorem poly_matLC {f : α → List (List ℚ)} (hf : Poly f) : Poly (fun x => Codec.matL (f x)) :=
  Poly.comp Codec.matL_poly hf
@[fun_prop] theorem poly_vecLC {f : α → List ℚ} (hf : Poly f) : Poly (fun x => Codec.vecL (f x)) :=
  Poly.comp Codec.vecL_poly hf
@[fun_prop] theorem poly_appendC {f g : α → List Sym} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x ++ g x) := Codec.append_poly hf hg
variable (red : List (List ℤ) → List (List ℤ)) (det : List (List ℤ) → ℤ)
  (hred : Poly red) (hdet : Poly det)
include hred hdet in
theorem poly_GX : Poly (fun X : Inp => GX red det X) := by
  unfold GX
  have e : ∀ X : Inp, mX X = X.1.2.1.length := fun X => rfl
  simp only [e]
  have h1 : Poly (fun X : Inp => mat2 X.1.2.1.length (fun i j => (cX red X i j : ℚ) / dX X)) := by
    apply poly_mat2 (by fun_prop); fun_prop
  have h2 : Poly (fun X : Inp => mat2 X.1.2.1.length (fun i j => ((M0X red det X i j : ℤ) : ℚ))) := by
    apply poly_mat2 (by fun_prop); fun_prop
  fun_prop
end P3
end ChvatalOneHard398.SAT.L25
end
section
namespace ChvatalOneHard398.SAT.L25
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
theorem cX_eq (red : List (List ℤ) → List (List ℤ))
    (hred : ∀ {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ), B.det ≠ 0 →
      red (InfoLossLAR.WorstCase.RationalInverse.Native.inputRows B) =
      InfoLossLAR.WorstCase.RationalInverse.Native.inputRows (InfoLossLAR.WorstCase.NativeLLL.basis B))
    (x : RoundInput) (hdet : x.1.basis.det ≠ 0) :
    (fun i j : Fin x.1.n => cX red (Codec.roundInData x) i j) =
      InfoLossLAR.WorstCase.NativeLLL.basis (Bz x.1.basis) := by
  obtain ⟨⟨n, B, t⟩, ν⟩ := x
  simp only at hdet ⊢
  set X : Inp := Codec.roundInData (⟨n, B, t⟩, ν) with hX
  have hm : mX X = n := by simp [mX, hX, Codec.roundInData, Codec.bddData, Codec.rowsL]
  have hent : ∀ i j : Fin n, B i j = entQ X.1.2.1 i j := by
    intro i j; simp [entQ, hX, Codec.roundInData, Codec.bddData, Codec.rowsL]
  have hd : ((dd B : ℕ) : ℚ) = dX X := by
    rw [dd_eq B (entQ X.1.2.1) hent]; unfold dX; rw [hm]
  have hBz : BzX X = InfoLossLAR.WorstCase.RationalInverse.Native.inputRows (Bz B) := by
    unfold BzX InfoLossLAR.WorstCase.RationalInverse.Native.inputRows mat2
    rw [hm, ← ofFn_val]
    congr 1; funext i
    rw [← ofFn_val]
    congr 1; funext j
    simp only [Bz]; rw [hent, hd]
  funext i j
  unfold cX
  rw [hBz, hred (Bz B) (Bz_det B hdet)]
  simp [entZ, InfoLossLAR.WorstCase.RationalInverse.Native.inputRows]
theorem lemma_25_main : ∃ f : RoundInput → RoundData, PolyTime encRoundInput encRoundData f ∧
    ∀ x, 0 < x.1.n → x.1.basis.det ≠ 0 → Real.sqrt x.1.n < (x.2 : ℝ) →
      RoundCorrect x (f x) := by
  obtain ⟨red, hred, hredeq⟩ := InfoLossLAR.WorstCase.NativeLLL.Uniform.exists_reduce
  obtain ⟨det, hdet, hdeteq⟩ := InfoLossLAR.WorstCase.RegevSketch.native_integer_determinant
  refine ⟨fAlg red, ?_, ?_⟩
  · apply Bridge.polyTime_of_poly
    apply Bridge.coded_mk_poly
    have e : (fun c : Bridge.Coded encRoundInput => encRoundData (fAlg red c.val)) =
        fun c => GX red det (Codec.roundInData c.val) := by
      funext c; exact enc_eq red det (fun k H => hdeteq k H) c.val
    rw [e]
    exact Poly.comp (poly_GX red det hred hdet) Codec.roundIn_poly
  · intro x hn hdet0 hν
    exact round_correct x hn hdet0 hν _ (cX_eq red hredeq x hdet0)
end ChvatalOneHard398.SAT.L25
end
theorem solution :
    ∃ f : ChvatalOneHard398.SAT.RoundInput → ChvatalOneHard398.SAT.RoundData,
      ChvatalOneHard398.SAT.PolyTime ChvatalOneHard398.SAT.encRoundInput ChvatalOneHard398.SAT.encRoundData f ∧
      ∀ x, 0 < x.1.n → x.1.basis.det ≠ 0 → Real.sqrt x.1.n < (x.2 : ℝ) →
        ChvatalOneHard398.SAT.RoundCorrect x (f x) :=
  ChvatalOneHard398.SAT.L25.lemma_25_main
