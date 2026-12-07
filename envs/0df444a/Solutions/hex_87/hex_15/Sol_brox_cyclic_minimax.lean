-- Prove2me | solution 1 for brox_cyclic_minimax
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T18:56:59.469009+00:00
-- url     : https://prove2.me/submissions/159e1a1a-8d10-4659-bf1e-be58106aff2f

import Mathlib

set_option autoImplicit false

open scoped BigOperators

noncomputable section

namespace Brox

/-- The value of a finite cyclic sequence at the natural index `j`. -/
def cyclicAt {r : ℕ} (hr : 0 < r) (f : Fin r → ℝ)
    (j : ℕ) : ℝ :=
  f ⟨j % r, Nat.mod_lt _ hr⟩

/-- The sum of `m` consecutive entries, beginning at `j`. -/
def cyclicSum {r : ℕ} (hr : 0 < r) (f : Fin r → ℝ)
    (j m : ℕ) : ℝ :=
  ∑ i ∈ Finset.range m, cyclicAt hr f (j + i)

/-- The sum around one complete period. -/
def cycleTotal {r : ℕ} (hr : 0 < r)
    (f : Fin r → ℝ) : ℝ :=
  cyclicSum hr f 0 r

lemma cyclicAt_mod {r : ℕ} (hr : 0 < r)
    (f : Fin r → ℝ) (j : ℕ) :
    cyclicAt hr f (j % r) = cyclicAt hr f j := by
  unfold cyclicAt
  apply congrArg f
  apply Fin.ext
  simp

lemma cyclicSum_start_mod {r : ℕ} (hr : 0 < r)
    (f : Fin r → ℝ) (j m : ℕ) :
    cyclicSum hr f (j % r) m = cyclicSum hr f j m := by
  simp only [cyclicSum]
  apply Finset.sum_congr rfl
  intro i hi
  unfold cyclicAt
  apply congrArg f
  apply Fin.ext
  simp [Nat.add_mod]

lemma cyclicSum_add {r : ℕ} (hr : 0 < r)
    (f : Fin r → ℝ) (j m n : ℕ) :
    cyclicSum hr f j (m + n) =
      cyclicSum hr f j m + cyclicSum hr f (j + m) n := by
  simpa [cyclicSum, Nat.add_assoc] using
    (Finset.sum_range_add
      (fun i => cyclicAt hr f (j + i)) m n)

lemma cyclicSum_succ {r : ℕ} (hr : 0 < r)
    (f : Fin r → ℝ) (j m : ℕ) :
    cyclicSum hr f j (m + 1) =
      cyclicSum hr f j m + cyclicAt hr f (j + m) := by
  simpa [cyclicSum] using cyclicSum_add hr f j m 1

lemma cyclicSum_period {r : ℕ} (hr : 0 < r)
    (f : Fin r → ℝ) (j m : ℕ) :
    cyclicSum hr f (r + j) m = cyclicSum hr f j m := by
  simp only [cyclicSum]
  apply Finset.sum_congr rfl
  intro i hi
  unfold cyclicAt
  apply congrArg f
  apply Fin.ext
  simp [Nat.add_mod, Nat.add_assoc]

lemma cyclicSum_full {r : ℕ} (hr : 0 < r)
    (f : Fin r → ℝ) (j : ℕ) :
    cyclicSum hr f j r = cycleTotal hr f := by
  have h₁ := cyclicSum_add hr f 0 j r
  have h₂ := cyclicSum_add hr f 0 r j
  have hp :
      cyclicSum hr f r j = cyclicSum hr f 0 j := by
    simpa using cyclicSum_period hr f 0 j
  rw [Nat.add_comm j r] at h₁
  simp only [zero_add] at h₁ h₂
  rw [hp] at h₂
  unfold cycleTotal
  linarith

lemma cyclicSum_nonneg {r : ℕ} (hr : 0 < r)
    (f : Fin r → ℝ) (j m : ℕ)
    (hf : ∀ i, 0 ≤ f i) :
    0 ≤ cyclicSum hr f j m := by
  unfold cyclicSum
  apply Finset.sum_nonneg
  intro i hi
  exact hf _

lemma cyclicSum_le_total {r : ℕ} (hr : 0 < r)
    (f : Fin r → ℝ) (j m : ℕ) (hm : m ≤ r)
    (hf : ∀ i, 0 ≤ f i) :
    cyclicSum hr f j m ≤ cycleTotal hr f := by
  have hs := cyclicSum_add hr f j m (r - m)
  have hlen : m + (r - m) = r := Nat.add_sub_of_le hm
  rw [hlen, cyclicSum_full hr f j] at hs
  have ht :=
    cyclicSum_nonneg hr f (j + m) (r - m) hf
  linarith

lemma cyclicSum_sub {r : ℕ} (hr : 0 < r)
    (f g : Fin r → ℝ) (j m : ℕ) :
    cyclicSum hr (fun i => f i - g i) j m =
      cyclicSum hr f j m - cyclicSum hr g j m := by
  unfold cyclicSum cyclicAt
  rw [Finset.sum_sub_distrib]

lemma cyclicSum_const_mul {r : ℕ} (hr : 0 < r)
    (f : Fin r → ℝ) (c : ℝ) (j m : ℕ) :
    cyclicSum hr (fun i => c * f i) j m =
      c * cyclicSum hr f j m := by
  unfold cyclicSum cyclicAt
  rw [Finset.mul_sum]

lemma cycleTotal_sub {r : ℕ} (hr : 0 < r)
    (f g : Fin r → ℝ) :
    cycleTotal hr (fun i => f i - g i) =
      cycleTotal hr f - cycleTotal hr g := by
  unfold cycleTotal
  exact cyclicSum_sub hr f g 0 r

lemma cycleTotal_const_mul {r : ℕ} (hr : 0 < r)
    (f : Fin r → ℝ) (c : ℝ) :
    cycleTotal hr (fun i => c * f i) =
      c * cycleTotal hr f := by
  unfold cycleTotal
  exact cyclicSum_const_mul hr f c 0 r

lemma cycleTotal_pos_of_pos {r : ℕ} (hr : 0 < r)
    (f : Fin r → ℝ) (hf : ∀ i, 0 < f i) :
    0 < cycleTotal hr f := by
  have hfirst : 0 < cyclicSum hr f 0 1 := by
    simpa [cyclicSum, cyclicAt] using hf ⟨0, hr⟩
  have htail :
      0 ≤ cyclicSum hr f 1 (r - 1) :=
    cyclicSum_nonneg hr f 1 (r - 1)
      (fun i => (hf i).le)
  have hs := cyclicSum_add hr f 0 1 (r - 1)
  have hlen : 1 + (r - 1) = r := by omega
  rw [hlen] at hs
  change 0 < cyclicSum hr f 0 r
  linarith

/-- A zero-total cyclic sequence has a rotation with nonpositive prefixes. -/
lemma exists_balanced_rotation {r : ℕ} (hr : 0 < r)
    (f : Fin r → ℝ) (htotal : cycleTotal hr f = 0) :
    ∃ q : ℕ, q < r ∧
      ∀ m : ℕ, m ≤ r → cyclicSum hr f q m ≤ 0 := by
  let P : ℕ → ℝ := fun m => cyclicSum hr f 0 m
  have hne : (Finset.range r).Nonempty :=
    ⟨0, Finset.mem_range.mpr hr⟩
  obtain ⟨q, hqmem, hqmax⟩ :=
    Finset.exists_max_image (Finset.range r) P hne
  have hq : q < r := Finset.mem_range.mp hqmem
  refine ⟨q, hq, ?_⟩
  intro m hm
  have hend : P (q + m) ≤ P q := by
    by_cases hlt : q + m < r
    · exact hqmax _ (Finset.mem_range.mpr hlt)
    · have hle : r ≤ q + m := Nat.le_of_not_gt hlt
      by_cases heq : q + m = r
      · have hzero :=
          hqmax 0 (Finset.mem_range.mpr hr)
        have hpr : P r = 0 := by
          simpa [P, cycleTotal] using htotal
        calc
          P (q + m) = P r := by rw [heq]
          _ = 0 := hpr
          _ = P 0 := by simp [P, cyclicSum]
          _ ≤ P q := hzero
      · have hgt : r < q + m :=
          lt_of_le_of_ne hle (Ne.symm heq)
        let u : ℕ := q + m - r
        have hu : u < r := by
          dsimp [u]
          omega
        have hdecomp : q + m = r + u := by
          dsimp [u]
          omega
        have humax :=
          hqmax u (Finset.mem_range.mpr hu)
        have hper :
            cyclicSum hr f r u = cyclicSum hr f 0 u := by
          simpa using cyclicSum_period hr f 0 u
        have hsum : P (r + u) = P r + P u := by
          calc
            P (r + u) =
                cyclicSum hr f 0 r +
                  cyclicSum hr f r u := by
              simpa [P] using cyclicSum_add hr f 0 r u
            _ = P r + P u := by
              rw [hper]
        calc
          P (q + m) = P (r + u) := by rw [hdecomp]
          _ = P r + P u := hsum
          _ = P u := by
            have hpr : P r = 0 := by
              simpa [P, cycleTotal] using htotal
            rw [hpr, zero_add]
          _ ≤ P q := humax
  have hadd :
      P (q + m) = P q + cyclicSum hr f q m := by
    simpa [P] using cyclicSum_add hr f 0 q m
  linarith

/-- Brox's geometric linear optimization for a fixed cyclic order. -/
lemma exists_linear_prefix {r : ℕ} (hr : 0 < r)
    (x : Fin r → ℝ) (q : ℕ) (α : ℝ)
    (hα : 0 < α) (hX : 0 < cycleTotal hr x) :
    ∃ j : ℕ, j < r ∧
      -α * cyclicAt hr x (q + j) +
          cyclicSum hr x q j ≤
        -cycleTotal hr x /
          ((1 + 1 / α) ^ r - 1) := by
  let γ : ℝ := 1 / α
  let β : ℝ := 1 + γ
  let X : ℝ := cycleTotal hr x
  let Q : ℝ := X / (β ^ r - 1)
  have hγ : 0 < γ := by
    dsimp [γ]
    positivity
  have hβ : 1 < β := by
    dsimp [β]
    linarith
  have hβ0 : 0 ≤ β := le_of_lt (lt_trans zero_lt_one hβ)
  have hpow : 1 < β ^ r :=
    one_lt_pow₀ hβ (Nat.ne_of_gt hr)
  have hden : 0 < β ^ r - 1 := sub_pos.mpr hpow
  have hX' : 0 < X := by simpa [X] using hX
  have hQ : 0 < Q := by
    dsimp [Q]
    exact div_pos hX' hden
  by_contra hno
  have hfail :
      ∀ j : ℕ, j < r →
        -Q <
          -α * cyclicAt hr x (q + j) +
            cyclicSum hr x q j := by
    intro j hj
    have hnle :
        ¬(-α * cyclicAt hr x (q + j) +
              cyclicSum hr x q j ≤ -Q) := by
      intro hle
      apply hno
      refine ⟨j, hj, ?_⟩
      have hQe : -Q = -cycleTotal hr x / ((1 + 1 / α) ^ r - 1) := by
        simp only [Q, X, β, γ]; ring
      linarith
    exact lt_of_not_ge hnle
  have hstep :
      ∀ j : ℕ, j < r →
        cyclicAt hr x (q + j) <
          γ * (cyclicSum hr x q j + Q) := by
    intro j hj
    have hh := hfail j hj
    have hmul :
        α * cyclicAt hr x (q + j) <
          cyclicSum hr x q j + Q := by
      linarith
    have hdiv :
        cyclicAt hr x (q + j) <
          (cyclicSum hr x q j + Q) / α :=
      (lt_div_iff₀ hα).2 (by
        simpa [mul_comm] using hmul)
    simpa [γ, div_eq_mul_inv, mul_comm] using hdiv
  have hbound :
      ∀ m : ℕ, m ≤ r →
        cyclicSum hr x q m ≤ Q * (β ^ m - 1) := by
    intro m
    induction m with
    | zero =>
        intro hm
        simp [cyclicSum]
    | succ m ih =>
        intro hm
        have hm_lt : m < r := by omega
        have ih' := ih (by omega)
        have hz := hstep m hm_lt
        have hmul :=
          mul_le_mul_of_nonneg_left ih' hβ0
        rw [cyclicSum_succ hr x q m]
        calc
          cyclicSum hr x q m + cyclicAt hr x (q + m) ≤
              cyclicSum hr x q m +
                γ * (cyclicSum hr x q m + Q) :=
            add_le_add le_rfl hz.le
          _ = β * cyclicSum hr x q m + γ * Q := by
            dsimp [β]
            ring
          _ ≤ β * (Q * (β ^ m - 1)) + γ * Q :=
            add_le_add hmul le_rfl
          _ = Q * (β ^ (m + 1) - 1) := by
            rw [pow_succ]
            dsimp [β]
            ring
  let n : ℕ := r - 1
  have hnlt : n < r := by
    dsimp [n]
    omega
  have hn1 : n + 1 = r := by
    dsimp [n]
    omega
  have hb := hbound n (by omega)
  have hz := hstep n hnlt
  have hmul := mul_le_mul_of_nonneg_left hb hβ0
  have hsumr := cyclicSum_succ hr x q n
  rw [hn1] at hsumr
  have hstrict :
      cyclicSum hr x q r < Q * (β ^ r - 1) := by
    rw [hsumr]
    calc
      cyclicSum hr x q n + cyclicAt hr x (q + n) <
          cyclicSum hr x q n +
            γ * (cyclicSum hr x q n + Q) :=
        add_lt_add_of_le_of_lt le_rfl hz
      _ = β * cyclicSum hr x q n + γ * Q := by
        dsimp [β]
        ring
      _ ≤ β * (Q * (β ^ n - 1)) + γ * Q :=
        add_le_add hmul le_rfl
      _ = Q * (β ^ (n + 1) - 1) := by
        rw [pow_succ]
        dsimp [β]
        ring
      _ = Q * (β ^ r - 1) := by rw [hn1]
  have hQmul : Q * (β ^ r - 1) = X := by
    dsimp [Q]
    field_simp [ne_of_gt hden]
  rw [cyclicSum_full hr x q, hQmul] at hstrict
  exact lt_irrefl _ hstrict

/-- The equal-total core of Brox's lemma. -/
lemma brox_equal_total {r : ℕ} (hr : 0 < r)
    (x y : Fin r → ℝ) (α X : ℝ)
    (hα : 0 < α)
    (hy : ∀ i, 0 ≤ y i)
    (hxsum : cycleTotal hr x = X)
    (hysum : cycleTotal hr y = X) (hX : 0 < X) :
    ∃ j : ℕ, j < r ∧
      ∀ m : ℕ, 1 ≤ m → m ≤ r →
        -α * cyclicAt hr x j +
            cyclicSum hr (fun i => y i - x i) j m ≤
          -X / ((1 + 1 / α) ^ r - 1) := by
  let d : Fin r → ℝ := fun i => y i - x i
  have hdtotal : cycleTotal hr d = 0 := by
    calc
      cycleTotal hr d =
          cycleTotal hr y - cycleTotal hr x := by
        exact cycleTotal_sub hr y x
      _ = 0 := by rw [hysum, hxsum]; ring
  obtain ⟨q, hq, hbalanced⟩ :=
    exists_balanced_rotation hr d hdtotal
  have hxpos : 0 < cycleTotal hr x := by
    rw [hxsum]
    exact hX
  obtain ⟨j, hj, hlinear⟩ :=
    exists_linear_prefix hr x q α hα hxpos
  refine ⟨(q + j) % r, Nat.mod_lt _ hr, ?_⟩
  intro m hm1 hm
  have hprefix : cyclicSum hr d q (j + m) ≤ 0 := by
    by_cases hle : j + m ≤ r
    · exact hbalanced (j + m) hle
    · have hgt : r < j + m := Nat.lt_of_not_ge hle
      let u : ℕ := j + m - r
      have hu : u ≤ r := by
        dsimp [u]
        omega
      have hdecomp : j + m = r + u := by
        dsimp [u]
        omega
      have hfull : cyclicSum hr d q r = 0 := by
        rw [cyclicSum_full hr d q, hdtotal]
      have hperiod :
          cyclicSum hr d (q + r) u =
            cyclicSum hr d q u := by
        simpa [Nat.add_comm] using cyclicSum_period hr d q u
      rw [hdecomp]
      calc
        cyclicSum hr d q (r + u) =
            cyclicSum hr d q r +
              cyclicSum hr d (q + r) u :=
          cyclicSum_add hr d q r u
        _ = cyclicSum hr d q u := by
          rw [hfull, hperiod, zero_add]
        _ ≤ 0 := hbalanced u hu
  have hjoin := cyclicSum_add hr d q j m
  have hdj := cyclicSum_sub hr y x q j
  have hyj := cyclicSum_nonneg hr y q j hy
  have hsegment :
      cyclicSum hr d (q + j) m ≤ cyclicSum hr x q j := by
    linarith
  have hlin := hlinear
  rw [hxsum] at hlin
  rw [cyclicAt_mod hr x (q + j)]
  rw [cyclicSum_start_mod hr d (q + j) m]
  linarith

/--
Brox Lemma 5.1 in pointwise form. The selected `j` works for every
partial length `m`, hence also for the finite maximum over `1 ≤ m ≤ r`.
-/
theorem broxCyclicMinimax {r : ℕ} (hr : 0 < r)
    (x y : Fin r → ℝ) (α X Y : ℝ)
    (hα : 0 < α)
    (hy : ∀ i, 0 ≤ y i)
    (hxsum : cycleTotal hr x = X)
    (hysum : cycleTotal hr y = Y)
    (hX : 0 < X) (hY : 0 < Y) :
    ∃ j : ℕ, j < r ∧
      ∀ m : ℕ, 1 ≤ m → m ≤ r →
        -α * cyclicAt hr x j +
            cyclicSum hr (fun i => y i - x i) j m ≤
          max 0 (Y - X) -
            X / ((1 + 1 / α) ^ r - 1) := by
  let yt : Fin r → ℝ := fun i => (X / Y) * y i
  have hratio : 0 ≤ X / Y := (div_pos hX hY).le
  have hyt : ∀ i, 0 ≤ yt i := by
    intro i
    exact mul_nonneg hratio (hy i)
  have hytsum : cycleTotal hr yt = X := by
    calc
      cycleTotal hr yt = (X / Y) * cycleTotal hr y := by
        exact cycleTotal_const_mul hr y (X / Y)
      _ = (X / Y) * Y := by rw [hysum]
      _ = X := by field_simp [ne_of_gt hY]
  obtain ⟨j, hj, hequal⟩ :=
    brox_equal_total hr x yt α X hα hyt
      hxsum hytsum hX
  refine ⟨j, hj, ?_⟩
  intro m hm1 hm
  let T : ℝ := cyclicSum hr y j m
  have hT0 : 0 ≤ T := by
    dsimp [T]
    exact cyclicSum_nonneg hr y j m hy
  have hTle : T ≤ Y := by
    have hle := cyclicSum_le_total hr y j m hm hy
    rw [hysum] at hle
    simpa [T] using hle
  have hytm :
      cyclicSum hr yt j m = (X / Y) * T := by
    simpa [yt, T] using
      cyclicSum_const_mul hr y (X / Y) j m
  have hextraEq :
      cyclicSum hr (fun i => y i - yt i) j m =
        ((Y - X) / Y) * T := by
    rw [cyclicSum_sub hr y yt j m, hytm]
    field_simp [ne_of_gt hY]
    ring
  have hextra :
      cyclicSum hr (fun i => y i - yt i) j m ≤
        max 0 (Y - X) := by
    rw [hextraEq]
    by_cases hXY : X ≤ Y
    · have hc : 0 ≤ (Y - X) / Y :=
        div_nonneg (sub_nonneg.mpr hXY) hY.le
      have hmul := mul_le_mul_of_nonneg_left hTle hc
      calc
        ((Y - X) / Y) * T ≤ ((Y - X) / Y) * Y := hmul
        _ = Y - X := by field_simp [ne_of_gt hY]
        _ = max 0 (Y - X) := by
          symm
          exact max_eq_right (sub_nonneg.mpr hXY)
    · have hYX : Y - X ≤ 0 := by linarith
      have hc : (Y - X) / Y ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hYX hY.le
      have hmul : ((Y - X) / Y) * T ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hc hT0
      rw [max_eq_left hYX]
      exact hmul
  have hdecomp :
      cyclicSum hr (fun i => y i - x i) j m =
        cyclicSum hr (fun i => yt i - x i) j m +
          cyclicSum hr (fun i => y i - yt i) j m := by
    have h₁ := cyclicSum_sub hr y x j m
    have h₂ := cyclicSum_sub hr yt x j m
    have h₃ := cyclicSum_sub hr y yt j m
    linarith
  have hmain := hequal m hm1 hm
  rw [neg_div] at hmain
  rw [hdecomp]
  linarith

/-- Brox's minimax lemma specialized to runs: positive row counts `a i`, positive drifts `b i`,
`c > 0`, `δ = 1 + c`. -/
theorem broxRunSpecializationAux {r : ℕ} (hr : 0 < r)
    (a b : Fin r → ℝ) (c δ : ℝ)
    (hc : 0 < c) (hδ : δ = 1 + c)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    ∃ j : ℕ, j < r ∧
      ∀ m : ℕ, 1 ≤ m → m ≤ r →
        -cyclicAt hr a j +
            cyclicSum hr (fun i => b i - c * a i) j m ≤
          max 0
              (cycleTotal hr (fun i => b i - c * a i)) -
            (c / (δ ^ r - 1)) * cycleTotal hr a := by
  let x : Fin r → ℝ := fun i => c * a i
  let X : ℝ := c * cycleTotal hr a
  let Y : ℝ := cycleTotal hr b
  have hy : ∀ i, 0 ≤ b i := fun i => (hb i).le
  have hxsum : cycleTotal hr x = X := by
    dsimp [x, X]
    exact cycleTotal_const_mul hr a c
  have hysum : cycleTotal hr b = Y := rfl
  have hN : 0 < cycleTotal hr a :=
    cycleTotal_pos_of_pos hr a ha
  have hX : 0 < X := by
    dsimp [X]
    positivity
  have hY : 0 < Y := by
    dsimp [Y]
    exact cycleTotal_pos_of_pos hr b hb
  obtain ⟨j, hj, hall⟩ :=
    broxCyclicMinimax hr x b (1 / c) X Y
      (one_div_pos.mpr hc) hy hxsum hysum hX hY
  refine ⟨j, hj, ?_⟩
  intro m hm1 hm
  have hs := hall m hm1 hm
  have hs' :
      -(1 / c) * (c * cyclicAt hr a j) +
          cyclicSum hr (fun i => b i - c * a i) j m ≤
        max 0 (Y - X) -
          X / ((1 + 1 / (1 / c)) ^ r - 1) := by
    simpa [x, cyclicAt, cyclicSum] using hs
  have hbeta : 1 + 1 / (1 / c) = δ := by
    rw [hδ]
    field_simp [hc.ne']
  have hDelta :
      Y - X =
        cycleTotal hr (fun i => b i - c * a i) := by
    dsimp [X, Y]
    calc
      cycleTotal hr b - c * cycleTotal hr a =
          cycleTotal hr b -
            cycleTotal hr (fun i => c * a i) := by
        rw [cycleTotal_const_mul]
      _ = cycleTotal hr (fun i => b i - c * a i) := by
        symm
        exact cycleTotal_sub hr b (fun i => c * a i)
  have hfirst :
      -(1 / c) * (c * cyclicAt hr a j) =
        -cyclicAt hr a j := by
    field_simp [hc.ne']
  have hquot :
      X / (δ ^ r - 1) =
        (c / (δ ^ r - 1)) * cycleTotal hr a := by
    dsimp [X]
    ring
  rw [hbeta, hDelta, hfirst, hquot] at hs'
  exact hs'

/-- The case `δ = log₂ 3`, `c = δ - 1`: a run index `j` such that every cyclic partial sum starting
at `j` satisfies `-a j + S ≤ max 0 Δ - (δ - 1)/(δ ^ r - 1) * N`. -/
theorem broxRunSpecialization {r : ℕ} (hr : 0 < r)
    (a b : Fin r → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    ∃ j : ℕ, j < r ∧
      ∀ m : ℕ, 1 ≤ m → m ≤ r →
        -cyclicAt hr a j +
            cyclicSum hr
              (fun i =>
                b i - (Real.logb 2 3 - 1) * a i) j m ≤
          max 0
              (cycleTotal hr
                (fun i =>
                  b i - (Real.logb 2 3 - 1) * a i)) -
            ((Real.logb 2 3 - 1) /
              ((Real.logb 2 3) ^ r - 1)) *
                cycleTotal hr a := by
  have hlog2 : 0 < Real.log (2 : ℝ) :=
    Real.log_pos (by norm_num)
  have hlog23 :
      Real.log (2 : ℝ) < Real.log (3 : ℝ) := by
    exact Real.strictMonoOn_log
      (show (2 : ℝ) ∈ Set.Ioi 0 by norm_num)
      (show (3 : ℝ) ∈ Set.Ioi 0 by norm_num)
      (by norm_num)
  have hdelta : 1 < Real.logb 2 3 := by
    rw [← Real.log_div_log]
    exact (lt_div_iff₀ hlog2).2 (by simpa using hlog23)
  have hc : 0 < Real.logb 2 3 - 1 := sub_pos.mpr hdelta
  simpa using
    broxRunSpecializationAux hr a b
      (Real.logb 2 3 - 1) (Real.logb 2 3) hc
      (by ring) ha hb

end Brox

open Brox in
/-- Brox's cyclic minimax lemma.  For `y ≥ 0` with positive totals `X = ∑ x`, `Y = ∑ y` and
`α > 0` there is a starting index `j` of the cyclic sequence such that, for every number `m`
of consecutive terms (`1 ≤ m ≤ r`), reading cyclically from `j`,
`-α * x j + ∑_{i<m} (y_{j+i} - x_{j+i}) ≤ max 0 (Y - X) - X / ((1 + 1/α)^r - 1)`. -/
theorem solution {r : ℕ} (hr : 0 < r) (x y : Fin r → ℝ) (α : ℝ)
    (hα : 0 < α) (hy : ∀ i, 0 ≤ y i)
    (hX : 0 < ∑ i, x i) (hY : 0 < ∑ i, y i) :
    ∃ j : Fin r, ∀ m : ℕ, 1 ≤ m → m ≤ r →
      -α * x j +
          ∑ i ∈ Finset.range m,
            (y ⟨((j : ℕ) + i) % r, Nat.mod_lt _ hr⟩ - x ⟨((j : ℕ) + i) % r, Nat.mod_lt _ hr⟩) ≤
        max 0 ((∑ i, y i) - ∑ i, x i) - (∑ i, x i) / ((1 + 1 / α) ^ r - 1) := by
  have htot : ∀ f : Fin r → ℝ, cycleTotal hr f = ∑ i, f i := by
    intro f
    unfold cycleTotal cyclicSum cyclicAt
    rw [Finset.sum_range (fun i => f ⟨(0 + i) % r, Nat.mod_lt _ hr⟩)]
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    apply Fin.ext
    simp [Nat.mod_eq_of_lt i.isLt]
  obtain ⟨j, hj, hall⟩ := broxCyclicMinimax hr x y α (∑ i, x i) (∑ i, y i) hα hy
    (htot x) (htot y) hX hY
  refine ⟨⟨j, hj⟩, ?_⟩
  intro m hm1 hm
  have h := hall m hm1 hm
  have hat : cyclicAt hr x j = x ⟨j, hj⟩ := by
    unfold cyclicAt
    congr 1
    apply Fin.ext
    simp [Nat.mod_eq_of_lt hj]
  rw [hat] at h
  exact h

end
