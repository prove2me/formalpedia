-- Prove2me | solution 1 for ProperEqExtensive.L56.effective_circuit
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T07:22:08.326991+00:00
-- url     : https://prove2.me/submissions/998b4c87-9c18-42fa-94f6-135c3cf154ed

import Mathlib
import Definitions.hex_4f.hex_8a.Def_ProperEqExtensive_Circuit
import Theorems.hex_f5.hex_d0.Thm_ProperEqExtensive_L56_min_coord_bound
import Theorems.hex_a8.hex_aa.Thm_ProperEqExtensive_L56_box_system

namespace ProperEqExtensive.EFC

open ProperEqExtensive Filter Topology

/-- A real point read as an input assignment of the circuit. -/
noncomputable def xv {k : ℕ} (x : Fin (k + 1) → ℝ) : ℕ → ℝ :=
  fun t => if h : t < k + 1 then x ⟨t, h⟩ else 0

lemma xv_zero {k : ℕ} (x : Fin (k + 1) → ℝ) : xv x 0 = x 0 := by simp [xv]

lemma update_xv {k : ℕ} (x : Fin (k + 1) → ℝ) : Function.update (xv x) 0 (x 0) = xv x := by
  rw [← xv_zero x]; exact Function.update_eq_self _ _

/-- The dichotomy in one grid cell: either the minimal `ε` of the cell is at least `1/B`, or the
cell contains a limit point of fixed points with `ε → 0`. -/
theorem cell_dichotomy (F : Circuit) (n M : ℕ) (j : ℕ → ℕ) (k : ℕ)
    (Q : MvPolynomial (Fin (k + 1)) ℤ) (B : ℝ) (it : Fin (k + 1)) (R : ℝ)
    (hsound : ∀ x : Fin (k + 1) → ℝ, MvPolynomial.aeval x Q = 0 →
        (0 < x 0 ∧ x 0 ≤ 1 ∧
          (∀ i, i < n → xv x (1 + i) ∈ Set.Icc (0 : ℝ) 1 ∧
            |xv x (1 + i) - (j i : ℝ) / M| ≤ 1 / M) ∧
          ∀ o, o < n → F.outVal (xv x) o = xv x (1 + o)) ∧
        x it * x 0 = 1 ∧ ∀ i, i ≠ it → |x i| ≤ R)
    (hmin : (∃ x : Fin (k + 1) → ℝ, MvPolynomial.aeval x Q = 0) →
      (∃ R : ℝ, ∀ x : Fin (k + 1) → ℝ, MvPolynomial.aeval x Q = 0 → ∀ i, |x i| ≤ R) →
      ∃ x : Fin (k + 1) → ℝ, MvPolynomial.aeval x Q = 0 ∧
        (∀ y : Fin (k + 1) → ℝ, MvPolynomial.aeval y Q = 0 → x 0 ≤ y 0) ∧ ∀ i, |x i| ≤ B)
    (x₀ : Fin (k + 1) → ℝ) (hx₀ : MvPolynomial.aeval x₀ Q = 0) :
    1 / B ≤ x₀ 0 ∨ ∃ w : Fin n → ℝ, (∀ i : Fin n, |w i - (j i : ℝ) / M| ≤ 1 / M) ∧
      ∀ η : ℝ, 0 < η → ∃ x : Fin (k + 1) → ℝ, MvPolynomial.aeval x Q = 0 ∧ x 0 < η ∧
        ∀ i : Fin n, |w i - xv x (1 + i)| < η := by
  by_cases hb : ∃ e0 : ℝ, 0 < e0 ∧ ∀ x : Fin (k + 1) → ℝ, MvPolynomial.aeval x Q = 0 → e0 ≤ x 0
  · left
    obtain ⟨e0, he0, hle⟩ := hb
    have hbd : ∃ R : ℝ, ∀ x : Fin (k + 1) → ℝ, MvPolynomial.aeval x Q = 0 → ∀ i, |x i| ≤ R := by
      refine ⟨max R (1 / e0), fun x hx i => ?_⟩
      obtain ⟨⟨hpos, -⟩, hit, hR⟩ := hsound x hx
      by_cases hi : i = it
      · subst hi
        have h1 : x i = 1 / x 0 := by field_simp; linarith [hit]
        rw [h1, abs_of_pos (by positivity)]
        exact le_max_of_le_right (one_div_le_one_div_of_le he0 (hle x hx))
      · exact le_max_of_le_left (hR i hi)
    obtain ⟨xm, hxm, hxmin, hxB⟩ := hmin ⟨x₀, hx₀⟩ hbd
    obtain ⟨⟨hpos, -⟩, hit, -⟩ := hsound xm hxm
    have h1 : xm it = 1 / xm 0 := by field_simp; linarith
    have hB := hxB it
    rw [h1, abs_of_pos (by positivity)] at hB
    have hBpos : 0 < B := lt_of_lt_of_le (by positivity) hB
    have h2 : 1 / B ≤ xm 0 := by
      rw [div_le_iff₀ hBpos]
      rw [div_le_iff₀ hpos] at hB
      linarith
    exact h2.trans (hxmin x₀ hx₀)
  · right
    push Not at hb
    have hseq : ∀ m : ℕ, ∃ x : Fin (k + 1) → ℝ, MvPolynomial.aeval x Q = 0 ∧
        x 0 < 1 / ((m : ℝ) + 1) := fun m => hb _ (by positivity)
    choose xs hxs hxs0 using hseq
    let u : ℕ → Fin n → ℝ := fun m i => xv (xs m) (1 + i)
    have huK : ∀ m, u m ∈ Set.univ.pi (fun _ : Fin n => Set.Icc (0 : ℝ) 1) := fun m i _ =>
      ((hsound _ (hxs m)).1.2.2.1 i i.isLt).1
    obtain ⟨w, -, φ, hφ, hconv⟩ :=
      (isCompact_univ_pi (fun _ => isCompact_Icc)).tendsto_subseq huK
    refine ⟨w, fun i => ?_, fun η hη => ?_⟩
    · have ht : Tendsto (fun m => u (φ m) i) atTop (𝓝 (w i)) :=
        ((continuous_apply i).tendsto w).comp hconv
      have h3 : Tendsto (fun m => |u (φ m) i - (j i : ℝ) / M|) atTop
          (𝓝 (|w i - (j i : ℝ) / M|)) := (ht.sub_const _).abs
      exact le_of_tendsto' h3 (fun m => ((hsound _ (hxs (φ m))).1.2.2.1 i i.isLt).2)
    · have hz : Tendsto (fun m => (1 : ℝ) / ((φ m : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
      obtain ⟨N1, hN1⟩ := (hz.eventually (gt_mem_nhds hη)).exists_forall_of_atTop
      obtain ⟨N2, hN2⟩ := (Metric.tendsto_atTop.1 hconv) η hη
      refine ⟨xs (φ (max N1 N2)), hxs _, (hxs0 _).trans (hN1 _ (le_max_left _ _)), fun i => ?_⟩
      have h4 := (dist_le_pi_dist (u (φ (max N1 N2))) w i).trans_lt (hN2 _ (le_max_right _ _))
      rw [Real.dist_eq, abs_sub_comm] at h4
      exact h4

/-- The exponent arithmetic. -/
theorem arith (cA cB L k τ : ℕ) (hL : 1 ≤ L) (hkτ : k + τ ≤ cB * (4 * (L + 1)) ^ cB) :
    τ * 2 ^ (cA * (k + 1)) <
      2 ^ (L ^ (cB + (cA + 1) * (cB * 8 ^ cB + 1)) + (cB + (cA + 1) * (cB * 8 ^ cB + 1))) := by
  set X := (cA + 1) * (cB * 8 ^ cB + 1) with hX
  have h1 : τ * 2 ^ (cA * (k + 1)) < 2 ^ (τ + cA * (k + 1)) := by
    rw [pow_add]
    exact Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (by positivity)
  have h2 : τ + cA * (k + 1) ≤ (cA + 1) * (k + τ + 1) := by nlinarith
  have h4 : (4 * (L + 1)) ^ cB ≤ 8 ^ cB * L ^ cB := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left (by omega) _
  have hLp : 1 ≤ L ^ cB := Nat.one_le_pow _ _ hL
  have h5 : (cA + 1) * (k + τ + 1) ≤ X * L ^ cB := by
    calc (cA + 1) * (k + τ + 1) ≤ (cA + 1) * (cB * (8 ^ cB * L ^ cB) + 1 * L ^ cB) := by
          apply Nat.mul_le_mul_left
          have := Nat.mul_le_mul_left cB h4
          nlinarith
      _ = X * L ^ cB := by rw [hX]; ring
  have h6 : X * L ^ cB ≤ L ^ (cB + X) + (cB + X) := by
    rcases Nat.eq_or_lt_of_le hL with h | h
    · subst h; simp; omega
    · rw [pow_add]
      have : X ≤ L ^ X := (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left h _)
      calc X * L ^ cB ≤ L ^ X * L ^ cB := Nat.mul_le_mul_right _ this
        _ = L ^ cB * L ^ X := by ring
        _ ≤ _ := Nat.le_add_right _ _
  calc τ * 2 ^ (cA * (k + 1)) < 2 ^ (τ + cA * (k + 1)) := h1
    _ ≤ 2 ^ (L ^ (cB + X) + (cB + X)) := Nat.pow_le_pow_right (by norm_num) (by omega)

lemma length_encList_ge {α : Type} (e : α → List Bool) (l : List α) :
    l.length ≤ (encList e l).length := by
  induction l with
  | nil => simp [encList]
  | cons a l ih => simp [encList] at ih ⊢; omega

lemma size_le_encNat (m : ℕ) : Nat.size m ≤ (encNat m).length := by
  simp [encNat, ← Nat.size_eq_bits_len]
  omega

lemma size_bound (n q L : ℕ) (hn : n ≤ L) (hq : Nat.size q ≤ L) :
    Nat.size (4 * n * q + 1) ≤ 2 * L + 3 := by
  rw [Nat.size_le]
  have hn2 : n < 2 ^ L := lt_of_le_of_lt hn Nat.lt_two_pow_self
  have hq2 : q < 2 ^ L :=
    lt_of_lt_of_le (Nat.lt_size_self q) (Nat.pow_le_pow_right (by norm_num) hq)
  have e : 2 ^ (2 * L + 3) = 8 * (2 ^ L * 2 ^ L) := by rw [← pow_add]; ring
  rw [e]
  have := Nat.mul_le_mul hn2.le hq2.le
  nlinarith

lemma floor_cell (M : ℕ) (hM : (0 : ℝ) < M) (v : ℝ) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    ⌊(M : ℝ) * v⌋₊ ≤ M ∧ |v - (⌊(M : ℝ) * v⌋₊ : ℝ) / M| ≤ 1 / M := by
  have h0 : 0 ≤ (M : ℝ) * v := mul_nonneg hM.le hv.1
  have hf1 := Nat.floor_le h0
  have hf2 := Nat.lt_floor_add_one ((M : ℝ) * v)
  constructor
  · have h1 : (M : ℝ) * v ≤ M := by nlinarith [hv.2]
    exact (Nat.floor_le_floor h1).trans (by simp)
  · have e : v - (⌊(M : ℝ) * v⌋₊ : ℝ) / M = ((M : ℝ) * v - ⌊(M : ℝ) * v⌋₊) / M := by
      field_simp
    rw [e, abs_div, abs_of_pos hM, div_le_div_iff_of_pos_right hM, abs_le]
    constructor <;> linarith

lemma sum_cell (n : ℕ) (Mr δ : ℝ) (hM : 0 < Mr) (hδ : 0 < δ) (hδM : 4 * (n : ℝ) ≤ δ * Mr)
    (a b : ℕ → ℝ) (h : ∀ t, t < n → |a t - b t| ≤ 2 / Mr) :
    ∑ t ∈ Finset.range n, (a t - b t) ^ 2 ≤ (δ / 2) ^ 2 := by
  have hterm : ∀ t ∈ Finset.range n, (a t - b t) ^ 2 ≤ (2 / Mr) ^ 2 := by
    intro t ht
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h t (Finset.mem_range.1 ht)) 2
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [div_pow, div_pow, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0; simp; positivity
  · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast h0
    have h2 : 16 * (n : ℝ) ^ 2 ≤ (δ * Mr) ^ 2 := by nlinarith
    nlinarith

lemma sum_eta (n : ℕ) (η : ℝ) (hη : 0 < η) (a b : ℕ → ℝ)
    (h : ∀ t, t < n → |a t - b t| ≤ η / ((n : ℝ) + 1)) :
    ∑ t ∈ Finset.range n, (a t - b t) ^ 2 < η ^ 2 := by
  have hterm : ∀ t ∈ Finset.range n, (a t - b t) ^ 2 ≤ (η / ((n : ℝ) + 1)) ^ 2 := by
    intro t ht
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h t (Finset.mem_range.1 ht)) 2
  refine lt_of_le_of_lt (Finset.sum_le_sum hterm) ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, div_pow]
  have h1 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
  nlinarith [sq_pos_of_pos hη, mul_nonneg h1 (sq_nonneg η)]

lemma delta_M (δ : ℚ) (hδ : 0 < δ) (n : ℕ) :
    4 * (n : ℝ) ≤ (δ : ℝ) * ((4 * n * δ.den + 1 : ℕ) : ℝ) := by
  have hδq : 1 ≤ (δ : ℝ) * δ.den := by
    have h1 : (δ : ℝ) * δ.den = δ.num := by exact_mod_cast Rat.mul_den_eq_num δ
    rw [h1]; exact_mod_cast Rat.num_pos.2 hδ
  have hδ0 : (0 : ℝ) < δ := by exact_mod_cast hδ
  push_cast
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

theorem main : ∃ c : ℕ, ∀ (F : Circuit) (n : ℕ) (δ : ℚ), F.HasShape (1 + n) n → 0 < δ →
    ∀ ε : ℝ, 0 < ε → ε ≤ (1 / 2 : ℝ) ^ (2 ^ ((encCircuit F ++ encRat δ).length ^ c + c)) →
    ∀ v : ℕ → ℝ, (∀ k, 1 ≤ k → k < 1 + n → v k ∈ Set.Icc (0 : ℝ) 1) →
      (∀ o, o < n → F.outVal (Function.update v 0 ε) o = v (1 + o)) →
      ∃ w : ℕ → ℝ, ∑ k ∈ Finset.range n, (v (1 + k) - w (1 + k)) ^ 2 ≤ ((δ : ℝ) / 2) ^ 2 ∧
        ∀ η : ℝ, 0 < η → ∃ ε' : ℝ, 0 < ε' ∧ ε' < η ∧ ∃ v' : ℕ → ℝ,
          (∀ k, 1 ≤ k → k < 1 + n → v' k ∈ Set.Icc (0 : ℝ) 1) ∧
          (∀ o, o < n → F.outVal (Function.update v' 0 ε') o = v' (1 + o)) ∧
          ∑ k ∈ Finset.range n, (w (1 + k) - v' (1 + k)) ^ 2 < η ^ 2 := by
  obtain ⟨cA, hA⟩ := L56.min_coord_bound
  obtain ⟨cB, hB⟩ := L56.box_system
  refine ⟨cB + (cA + 1) * (cB * 8 ^ cB + 1), fun F n δ hF hδ ε hε hεθ v hv hfix => ?_⟩
  obtain ⟨L, hLdef⟩ : ∃ L, L = (encCircuit F ++ encRat δ).length := ⟨_, rfl⟩
  rw [← hLdef] at hεθ
  obtain ⟨q, hq⟩ : ∃ q, q = δ.den := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = 4 * n * q + 1 := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := by omega
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM1
  -- grid indices
  let j : ℕ → ℕ := fun i => ⌊(M : ℝ) * v (1 + i)⌋₊
  have hvi : ∀ i, i < n → v (1 + i) ∈ Set.Icc (0 : ℝ) 1 := fun i hi => hv _ (by omega) (by omega)
  have hj : ∀ i, i < n → j i ≤ M := fun i hi => (floor_cell M hMpos _ (hvi i hi)).1
  have hjv : ∀ i, i < n → |v (1 + i) - (j i : ℝ) / M| ≤ 1 / M := fun i hi =>
    (floor_cell M hMpos _ (hvi i hi)).2
  obtain ⟨k, τ, Q, hnk, hτ, hsize, hdeg, hcoef, ⟨it, R, hsound⟩, hcomp⟩ :=
    hB F n M j hF hM1 hj
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = (2 : ℝ) ^ (τ * 2 ^ (cA * (k + 1))) := ⟨_, rfl⟩
  -- size bookkeeping
  have hLF : (encCircuit F).length ≤ L := by rw [hLdef, List.length_append]; omega
  have hLq : Nat.size q ≤ L := by
    have h1 : (encRat δ).length ≤ L := by rw [hLdef, List.length_append]; omega
    have h2 : (encNat q).length ≤ (encRat δ).length := by simp [encRat, hq]
    exact (size_le_encNat q).trans (h2.trans h1)
  have hnL : n ≤ L := by
    have h1 : F.outs.length = n := hF.2.2
    have h2 : F.outs.length ≤ (encCircuit F).length := by
      have := length_encList_ge encNat F.outs
      simp only [encCircuit, List.length_append]; omega
    omega
  have hL1 : 1 ≤ L := by
    have : 1 ≤ (encRat δ).length := by simp [encRat, encInt]
    rw [hLdef, List.length_append]; omega
  have hsM : Nat.size M ≤ 2 * L + 3 := by rw [hM]; exact size_bound n q L hnL hLq
  have hS : (encCircuit F).length + Nat.size M + 1 ≤ 4 * (L + 1) := by omega
  have hkτ : k + τ ≤ cB * (4 * (L + 1)) ^ cB :=
    hsize.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hS _))
  have harith := arith cA cB L k τ hL1 hkτ
  have hθB : (1 / 2 : ℝ) ^ (2 ^ (L ^ (cB + (cA + 1) * (cB * 8 ^ cB + 1)) +
      (cB + (cA + 1) * (cB * 8 ^ cB + 1)))) < 1 / B := by
    rw [hBdef, ← one_div_pow]
    apply pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num)
    exact harith
  have hε1 : ε ≤ 1 := hεθ.trans (pow_le_one₀ (by norm_num) (by norm_num))
  obtain ⟨x₀, hx₀, hx₀0, -⟩ :=
    hcomp ε v hε hε1 (fun i hi => ⟨hvi i hi, hjv i hi⟩) hfix
  rcases cell_dichotomy F n M j k Q B it R (fun x hx => hsound x hx)
      (fun hne hR => hBdef ▸ hA k τ Q hτ hdeg hcoef hne hR) x₀ hx₀ with h | ⟨w, hwcell, hwlim⟩
  · exfalso; rw [hx₀0] at h; linarith
  · let W : ℕ → ℝ := fun t => if h : t - 1 < n then w ⟨t - 1, h⟩ else 0
    have hW : ∀ t (ht : t < n), W (1 + t) = w ⟨t, ht⟩ := by
      intro t ht; simp only [W]; rw [dif_pos (by omega)]; congr 1; ext; simp
    refine ⟨W, ?_, fun η hη => ?_⟩
    · have hMpos' : (0 : ℝ) < M := hMpos
      have hδM : 4 * (n : ℝ) ≤ (δ : ℝ) * M := by rw [hM, hq]; exact delta_M δ hδ n
      refine sum_cell n M δ hMpos' (by exact_mod_cast hδ) hδM _ _ (fun t ht => ?_)
      rw [hW t ht]
      have h1 := hjv t ht
      have h2 := hwcell ⟨t, ht⟩
      calc |v (1 + t) - w ⟨t, ht⟩|
          = |(v (1 + t) - (j t : ℝ) / M) - (w ⟨t, ht⟩ - (j t : ℝ) / M)| := by ring_nf
        _ ≤ |v (1 + t) - (j t : ℝ) / M| + |w ⟨t, ht⟩ - (j t : ℝ) / M| := abs_sub _ _
        _ ≤ 1 / M + 1 / M := add_le_add h1 h2
        _ = 2 / M := by ring
    · set η' : ℝ := η / ((n : ℝ) + 1) with hη'
      have hη'0 : 0 < η' := by positivity
      have hη'le : η' ≤ η := by
        rw [hη']; exact div_le_self hη.le (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
      obtain ⟨x, hx, hx0, hxw⟩ := hwlim η' hη'0
      obtain ⟨⟨hpos, -, hcell, hfx⟩, -, -⟩ := hsound x hx
      refine ⟨x 0, hpos, lt_of_lt_of_le hx0 hη'le, xv x, fun t ht1 ht2 => ?_, fun o ho => ?_, ?_⟩
      · obtain ⟨i, rfl⟩ : ∃ i, t = 1 + i := ⟨t - 1, by omega⟩
        exact (hcell i (by omega)).1
      · rw [update_xv]; exact hfx o ho
      · refine sum_eta n η hη _ _ (fun t ht => ?_)
        rw [hW t ht]
        exact (hxw ⟨t, ht⟩).le

end ProperEqExtensive.EFC

open ProperEqExtensive in
theorem solution : ∃ c : ℕ, ∀ (F : Circuit) (n : ℕ) (δ : ℚ), F.HasShape (1 + n) n → 0 < δ →
    ∀ ε : ℝ, 0 < ε → ε ≤ (1 / 2 : ℝ) ^ (2 ^ ((encCircuit F ++ encRat δ).length ^ c + c)) →
    ∀ v : ℕ → ℝ, (∀ k, 1 ≤ k → k < 1 + n → v k ∈ Set.Icc (0 : ℝ) 1) →
      (∀ o, o < n → F.outVal (Function.update v 0 ε) o = v (1 + o)) →
      ∃ w : ℕ → ℝ, ∑ k ∈ Finset.range n, (v (1 + k) - w (1 + k)) ^ 2 ≤ ((δ : ℝ) / 2) ^ 2 ∧
        ∀ η : ℝ, 0 < η → ∃ ε' : ℝ, 0 < ε' ∧ ε' < η ∧ ∃ v' : ℕ → ℝ,
          (∀ k, 1 ≤ k → k < 1 + n → v' k ∈ Set.Icc (0 : ℝ) 1) ∧
          (∀ o, o < n → F.outVal (Function.update v' 0 ε') o = v' (1 + o)) ∧
          ∑ k ∈ Finset.range n, (w (1 + k) - v' (1 + k)) ^ 2 < η ^ 2 :=
  ProperEqExtensive.EFC.main
