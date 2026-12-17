-- Prove2me | solution 1 for RandRegSparse.lemma_3_7
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:23:39.424865+00:00
-- url     : https://prove2.me/submissions/e3eb2246-ef4f-44f9-9e55-596d1150ee6e

import Mathlib
import Definitions.hex_23.hex_73.Def_RandRegSparse_ExcessLoss

namespace RandRegSparse.L38

open RandRegSparse

/-- The set of LP values. -/
def vals {n : ℕ} (E : Fin n → Fin n → Prop) (D : Fin n → ℝ) : Set ℝ :=
  {v : ℝ | ∃ x : Fin n → Fin n → ℝ, IsFeasibleFlow E D x ∧ v = ∑ i, ∑ j, x i j}

lemma fulfilled_eq {n : ℕ} (E : Fin n → Fin n → Prop) (D : Fin n → ℝ) :
    fulfilled E D = sSup (vals E D) := rfl

lemma val_le_n {n : ℕ} {E : Fin n → Fin n → Prop} {D : Fin n → ℝ} {x : Fin n → Fin n → ℝ}
    (hx : IsFeasibleFlow E D x) : ∑ i, ∑ j, x i j ≤ n := by
  calc ∑ i, ∑ j, x i j ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum (fun i _ => hx.2.2.1 i)
    _ = n := by simp

lemma val_le_sum {n : ℕ} {E : Fin n → Fin n → Prop} {D : Fin n → ℝ} {x : Fin n → Fin n → ℝ}
    (hx : IsFeasibleFlow E D x) : ∑ i, ∑ j, x i j ≤ ∑ j, D j := by
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum (fun j _ => hx.2.2.2 j)

lemma zero_feasible {n : ℕ} (E : Fin n → Fin n → Prop) {D : Fin n → ℝ} (hD : ∀ j, 0 ≤ D j) :
    IsFeasibleFlow E D (fun _ _ => 0) := by
  refine ⟨fun _ _ => le_refl _, fun _ _ _ => rfl, fun i => by simp, fun j => by simpa using hD j⟩

lemma vals_nonempty {n : ℕ} (E : Fin n → Fin n → Prop) {D : Fin n → ℝ} (hD : ∀ j, 0 ≤ D j) :
    (vals E D).Nonempty := ⟨_, _, zero_feasible E hD, rfl⟩

lemma vals_bdd {n : ℕ} (E : Fin n → Fin n → Prop) (D : Fin n → ℝ) :
    BddAbove (vals E D) := by
  refine ⟨n, ?_⟩
  rintro v ⟨x, hx, rfl⟩
  exact val_le_n hx

lemma le_fulfilled {n : ℕ} {E : Fin n → Fin n → Prop} {D : Fin n → ℝ} {x : Fin n → Fin n → ℝ}
    (hx : IsFeasibleFlow E D x) : ∑ i, ∑ j, x i j ≤ fulfilled E D :=
  le_csSup (vals_bdd E D) ⟨x, hx, rfl⟩

lemma fulfilled_le {n : ℕ} {E : Fin n → Fin n → Prop} {D : Fin n → ℝ} (hD : ∀ j, 0 ≤ D j)
    {b : ℝ} (hb : ∀ x, IsFeasibleFlow E D x → ∑ i, ∑ j, x i j ≤ b) : fulfilled E D ≤ b :=
  csSup_le (vals_nonempty E hD) (by rintro v ⟨x, hx, rfl⟩; exact hb x hx)

lemma fulfilled_nonneg {n : ℕ} (E : Fin n → Fin n → Prop) {D : Fin n → ℝ} (hD : ∀ j, 0 ≤ D j) :
    0 ≤ fulfilled E D := by
  have := le_fulfilled (zero_feasible E hD)
  simpa using this

/-- `z(K_{n,n}, D) = min(n, ∑ D)`. -/
lemma fulfilled_top {n : ℕ} {D : Fin n → ℝ} (hD : ∀ j, 0 ≤ D j) :
    fulfilled (fun _ _ => True) D = min (n : ℝ) (∑ j, D j) := by
  apply le_antisymm
  · exact fulfilled_le hD (fun x hx => le_min (val_le_n hx) (val_le_sum hx))
  · set T := ∑ j, D j with hT
    have hT0 : 0 ≤ T := Finset.sum_nonneg (fun j _ => hD j)
    rcases eq_or_lt_of_le hT0 with h0 | hpos
    · rw [← h0, min_eq_right (Nat.cast_nonneg n)]
      exact fulfilled_nonneg _ hD
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      simp only [Nat.cast_zero]
      exact le_trans (min_le_left _ _) (fulfilled_nonneg _ hD)
    set m := min (n : ℝ) T with hm
    have hnr : (0 : ℝ) < n := by exact_mod_cast hn
    have hm0 : 0 ≤ m := le_min hnr.le hT0
    let x : Fin n → Fin n → ℝ := fun _ j => D j * m / (n * T)
    have hfeas : IsFeasibleFlow (fun _ _ => True) D x := by
      refine ⟨fun i j => ?_, fun i j h => absurd trivial h, fun i => ?_, fun j => ?_⟩
      · exact div_nonneg (mul_nonneg (hD j) hm0) (mul_nonneg hnr.le hT0)
      · have : ∑ j, x i j = m / n := by
          simp only [x, ← Finset.sum_div, ← Finset.sum_mul, ← hT]
          field_simp
        rw [this, div_le_one hnr]; exact min_le_left _ _
      · have : ∑ i, x i j = D j * (m / T) := by
          simp only [x, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp
        rw [this]
        have : m / T ≤ 1 := by rw [div_le_one hpos]; exact min_le_right _ _
        nlinarith [hD j]
    have hval : ∑ i, ∑ j, x i j = m := by
      simp only [x, ← Finset.sum_div, ← Finset.sum_mul, ← hT, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      field_simp
    rw [← hval]; exact le_fulfilled hfeas

/-- Monotonicity of `z(G, ·)`. -/
lemma fulfilled_mono {n : ℕ} (E : Fin n → Fin n → Prop) {D D' : Fin n → ℝ} (hD : ∀ j, 0 ≤ D j)
    (hle : ∀ j, D j ≤ D' j) : fulfilled E D ≤ fulfilled E D' :=
  fulfilled_le hD (fun x hx =>
    le_fulfilled ⟨hx.1, hx.2.1, hx.2.2.1, fun j => (hx.2.2.2 j).trans (hle j)⟩)

/-- (A.16): `z(G, D) − z(G, D') ≤ ∑ (D − D')` for `0 ≤ D' ≤ D`, by column scaling. -/
lemma fulfilled_sub_le {n : ℕ} (E : Fin n → Fin n → Prop) {D D' : Fin n → ℝ}
    (h : ∀ j, 0 ≤ D' j ∧ D' j ≤ D j) :
    fulfilled E D ≤ fulfilled E D' + ∑ j, (D j - D' j) := by
  have hD : ∀ j, 0 ≤ D j := fun j => (h j).1.trans (h j).2
  apply fulfilled_le hD
  intro x hx
  set c : Fin n → ℝ := fun j => ∑ i, x i j with hc
  have hc0 : ∀ j, 0 ≤ c j := fun j => Finset.sum_nonneg (fun i _ => hx.1 i j)
  let s : Fin n → ℝ := fun j => if c j ≤ D' j then 1 else D' j / c j
  have hs0 : ∀ j, 0 ≤ s j := by
    intro j; simp only [s]; split_ifs
    · norm_num
    · exact div_nonneg (h j).1 (hc0 j)
  have hs1 : ∀ j, s j ≤ 1 := by
    intro j; simp only [s]; split_ifs with hj
    · exact le_refl _
    · push_neg at hj
      rw [div_le_one ((h j).1.trans_lt hj)]; exact hj.le
  have hcs : ∀ j, c j * s j = min (c j) (D' j) := by
    intro j; simp only [s]; split_ifs with hj
    · rw [mul_one, min_eq_left hj]
    · push_neg at hj
      have : c j ≠ 0 := ((h j).1.trans_lt hj).ne'
      rw [min_eq_right hj.le]; field_simp
  let x' : Fin n → Fin n → ℝ := fun i j => x i j * s j
  have hfeas : IsFeasibleFlow E D' x' := by
    refine ⟨fun i j => mul_nonneg (hx.1 i j) (hs0 j), fun i j hE => by simp [x', hx.2.1 i j hE],
      fun i => ?_, fun j => ?_⟩
    · calc ∑ j, x' i j ≤ ∑ j, x i j :=
            Finset.sum_le_sum (fun j _ => mul_le_of_le_one_right (hx.1 i j) (hs1 j))
        _ ≤ 1 := hx.2.2.1 i
    · have : ∑ i, x' i j = c j * s j := by simp [x', c, Finset.sum_mul]
      rw [this, hcs]; exact min_le_right _ _
  have h1 := le_fulfilled hfeas
  have hval : ∑ i, ∑ j, x' i j = ∑ j, min (c j) (D' j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [← hcs]; simp [x', c, Finset.sum_mul]
  have hval0 : ∑ i, ∑ j, x i j = ∑ j, c j := by rw [Finset.sum_comm]
  have hmin : ∀ j, c j - (D j - D' j) ≤ min (c j) (D' j) := by
    intro j
    apply le_min
    · linarith [(h j).2]
    · linarith [hx.2.2.2 j]
  have : ∑ j, c j - ∑ j, (D j - D' j) ≤ ∑ j, min (c j) (D' j) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_le_sum (fun j _ => hmin j)
  linarith

end RandRegSparse.L38
namespace RandRegSparse.L37

open RandRegSparse RandRegSparse.L38

/-- Concavity of `z(E, ·)` on the nonnegative orthant: mixing two feasible flows. -/
lemma fulfilled_concave {n : ℕ} (E : Fin n → Fin n → Prop) {D₁ D₂ : Fin n → ℝ}
    (h₁ : ∀ j, 0 ≤ D₁ j) (h₂ : ∀ j, 0 ≤ D₂ j) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) :
    a * fulfilled E D₁ + b * fulfilled E D₂ ≤ fulfilled E (a • D₁ + b • D₂) := by
  have key : ∀ x₁ x₂, IsFeasibleFlow E D₁ x₁ → IsFeasibleFlow E D₂ x₂ →
      a * (∑ i, ∑ j, x₁ i j) + b * (∑ i, ∑ j, x₂ i j) ≤ fulfilled E (a • D₁ + b • D₂) := by
    intro x₁ x₂ hx₁ hx₂
    have hf : IsFeasibleFlow E (a • D₁ + b • D₂) (fun i j => a * x₁ i j + b * x₂ i j) := by
      refine ⟨fun i j => add_nonneg (mul_nonneg ha (hx₁.1 i j)) (mul_nonneg hb (hx₂.1 i j)),
        fun i j hE => by simp [hx₁.2.1 i j hE, hx₂.2.1 i j hE], fun i => ?_, fun j => ?_⟩
      · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        nlinarith [mul_le_mul_of_nonneg_left (hx₁.2.2.1 i) ha, mul_le_mul_of_nonneg_left (hx₂.2.2.1 i) hb]
      · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        nlinarith [hx₁.2.2.2 j, hx₂.2.2.2 j]
    have := le_fulfilled hf
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at this
    linarith
  -- take suprema
  have step1 : ∀ x₂, IsFeasibleFlow E D₂ x₂ →
      a * fulfilled E D₁ + b * (∑ i, ∑ j, x₂ i j) ≤ fulfilled E (a • D₁ + b • D₂) := by
    intro x₂ hx₂
    rcases eq_or_lt_of_le ha with h0 | hpos
    · rw [← h0, zero_mul, zero_add]
      have := key _ x₂ (zero_feasible E h₁) hx₂
      simpa [← h0] using this
    · have : fulfilled E D₁ ≤ (fulfilled E (a • D₁ + b • D₂) - b * (∑ i, ∑ j, x₂ i j)) / a := by
        apply fulfilled_le h₁
        intro x₁ hx₁
        rw [le_div_iff₀ hpos]
        have := key x₁ x₂ hx₁ hx₂
        linarith
      rw [le_div_iff₀ hpos] at this
      linarith
  rcases eq_or_lt_of_le hb with h0 | hpos
  · rw [← h0, zero_mul, add_zero]
    have := step1 _ (zero_feasible E h₂)
    simpa [← h0] using this
  · have : fulfilled E D₂ ≤ (fulfilled E (a • D₁ + b • D₂) - a * fulfilled E D₁) / b := by
      apply fulfilled_le h₂
      intro x₂ hx₂
      rw [le_div_iff₀ hpos]
      have := step1 x₂ hx₂
      linarith
    rw [le_div_iff₀ hpos] at this
    linarith

lemma slice_nonneg {n : ℕ} {p t : ℝ} {D : Fin n → ℝ} (hD : D ∈ slice n p t) : ∀ j, 0 ≤ D j :=
  fun j => (hD.1 j).1

lemma convex_slice (n : ℕ) (p t : ℝ) : Convex ℝ (slice n p t) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun j => ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 := hx.1 j; have h2 := hy.1 j
    constructor
    · nlinarith [h1.1, h2.1]
    · have e : a * (1 / p) + b * (1 / p) = 1 / p := by rw [← add_mul, hab, one_mul]
      nlinarith [mul_le_mul_of_nonneg_left h1.2 ha, mul_le_mul_of_nonneg_left h2.2 hb]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hx.2, hy.2]
    rw [← add_mul, hab, one_mul]

/-- On the slice, `L(E, ·)` is convex. -/
lemma flexLoss_convex {n : ℕ} (E : Fin n → Fin n → Prop) (p t : ℝ) :
    ConvexOn ℝ (slice n p t) (flexLoss E) := by
  refine ⟨convex_slice n p t, ?_⟩
  intro x hx y hy a b ha hb hab
  have hmix := (convex_slice n p t) hx hy ha hb hab
  simp only [smul_eq_mul]
  unfold flexLoss
  rw [fulfilled_top (slice_nonneg hx), fulfilled_top (slice_nonneg hy),
    fulfilled_top (slice_nonneg hmix), hx.2, hy.2, hmix.2]
  have := fulfilled_concave E (slice_nonneg hx) (slice_nonneg hy) ha hb hab
  have e : a * min (n : ℝ) t + b * min (n : ℝ) t = min (n : ℝ) t := by rw [← add_mul, hab, one_mul]
  nlinarith

lemma excess_convex (n d : ℕ) (a p t : ℝ) : ConvexOn ℝ (slice n p t) (excessLoss n d a) := by
  refine ⟨convex_slice n p t, ?_⟩
  intro x hx y hy α β hα hβ hαβ
  have hconv : ∀ σ : BiConfig n d, ConvexOn ℝ (slice n p t) (fun D => max (flexLoss σ.Adj D - a) 0) := by
    intro σ
    have h1 : ConvexOn ℝ (slice n p t) (fun D => flexLoss σ.Adj D - a) := by
      refine ⟨convex_slice n p t, fun x hx y hy α β hα hβ hαβ => ?_⟩
      have := (flexLoss_convex σ.Adj p t).2 hx hy hα hβ hαβ
      simp only [smul_eq_mul] at this ⊢
      have e : α * a + β * a = a := by rw [← add_mul, hαβ, one_mul]
      nlinarith
    exact h1.sup (convexOn_const 0 (convex_slice n p t))
  unfold excessLoss bcmE
  simp only [smul_eq_mul]
  have hC : (0 : ℝ) ≤ (Fintype.card (BiConfig n d) : ℝ) := Nat.cast_nonneg _
  rw [mul_div_assoc', mul_div_assoc', ← add_div, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply div_le_div_of_nonneg_right _ hC
  apply Finset.sum_le_sum
  intro σ _
  have := (hconv σ).2 hx hy hα hβ hαβ
  simpa [smul_eq_mul] using this


/-! ### Permutation symmetry -/

lemma fulfilled_perm {n : ℕ} (E : Fin n → Fin n → Prop) {D : Fin n → ℝ} (hD : ∀ j, 0 ≤ D j)
    (π : Equiv.Perm (Fin n)) :
    fulfilled E (D ∘ π) = fulfilled (fun i j => E i (π.symm j)) D := by
  have hDπ : ∀ j, 0 ≤ (D ∘ π) j := fun j => hD _
  apply le_antisymm
  · apply fulfilled_le hDπ
    intro x hx
    have hf : IsFeasibleFlow (fun i j => E i (π.symm j)) D (fun i j => x i (π.symm j)) := by
      refine ⟨fun i j => hx.1 _ _, fun i j hE => hx.2.1 _ _ hE, fun i => ?_, fun j => ?_⟩
      · rw [Equiv.sum_comp π.symm (fun j => x i j)]; exact hx.2.2.1 i
      · have := hx.2.2.2 (π.symm j); simpa using this
    have := le_fulfilled hf
    have e : ∑ i, ∑ j, x i (π.symm j) = ∑ i, ∑ j, x i j :=
      Finset.sum_congr rfl (fun i _ => Equiv.sum_comp π.symm (fun j => x i j))
    linarith
  · apply fulfilled_le hD
    intro y hy
    have hf : IsFeasibleFlow E (D ∘ π) (fun i j => y i (π j)) := by
      refine ⟨fun i j => hy.1 _ _, fun i j hE => hy.2.1 _ _ (by simpa using hE), fun i => ?_,
        fun j => ?_⟩
      · rw [Equiv.sum_comp π (fun j => y i j)]; exact hy.2.2.1 i
      · exact hy.2.2.2 (π j)
    have := le_fulfilled hf
    have e : ∑ i, ∑ j, y i (π j) = ∑ i, ∑ j, y i j :=
      Finset.sum_congr rfl (fun i _ => Equiv.sum_comp π (fun j => y i j))
    linarith

lemma flexLoss_perm {n : ℕ} (E : Fin n → Fin n → Prop) {D : Fin n → ℝ} (hD : ∀ j, 0 ≤ D j)
    (π : Equiv.Perm (Fin n)) :
    flexLoss E (D ∘ π) = flexLoss (fun i j => E i (π.symm j)) D := by
  unfold flexLoss
  rw [fulfilled_perm E hD π, fulfilled_perm _ hD π]

lemma excessLoss_perm (n d : ℕ) (a : ℝ) {D : Fin n → ℝ} (hD : ∀ j, 0 ≤ D j)
    (π : Equiv.Perm (Fin n)) :
    excessLoss n d a (D ∘ π) = excessLoss n d a D := by
  unfold excessLoss bcmE
  congr 1
  let P : BiConfig n d := Equiv.prodCongr π (Equiv.refl (Fin d))
  have hadj : ∀ σ : BiConfig n d, (fun i j => σ.Adj i (π.symm j)) = (P * σ).Adj := by
    intro σ
    funext i j
    apply propext
    simp only [BiConfig.Adj, Equiv.Perm.mul_apply, P, Equiv.prodCongr_apply, Prod.map_fst]
    constructor
    · rintro ⟨a, ha⟩; exact ⟨a, by rw [ha]; simp⟩
    · rintro ⟨a, ha⟩; exact ⟨a, by rw [← ha]; simp⟩
  simp_rw [flexLoss_perm _ hD π, hadj]
  exact Equiv.sum_comp (Equiv.mulLeft P) (fun σ => max (flexLoss σ.Adj D - a) 0)

/-! ### Pairwise smoothing -/

/-- The fractional coordinates of `D`. -/
noncomputable def frac {n : ℕ} (p : ℝ) (D : Fin n → ℝ) : Finset (Fin n) :=
  Finset.univ.filter (fun j => 0 < D j ∧ D j < 1 / p)

lemma smooth_step {n : ℕ} {p t : ℝ} {f : (Fin n → ℝ) → ℝ} (hf : ConvexOn ℝ (slice n p t) f)
    {D : Fin n → ℝ} (hD : D ∈ slice n p t) (h2 : 1 < (frac p D).card) :
    ∃ D' ∈ slice n p t, (frac p D').card < (frac p D).card ∧ f D ≤ f D' := by
  classical
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.1 h2
  simp only [frac, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
  set u := min (1 / p - D i) (D j) with hu
  set w := min (D i) (1 / p - D j) with hw
  have hu0 : 0 < u := lt_min (by linarith [hi.2]) hj.1
  have hw0 : 0 < w := lt_min hi.1 (by linarith [hj.2])
  set Dp : Fin n → ℝ := D + Pi.single i u - Pi.single j u with hDp
  set Dm : Fin n → ℝ := D - Pi.single i w + Pi.single j w with hDm
  have hji : j ≠ i := hij.symm
  have Dp_i : Dp i = D i + u := by simp [hDp, Pi.single_apply, hij]
  have Dp_j : Dp j = D j - u := by simp [hDp, Pi.single_apply, hji]
  have Dp_k : ∀ k, k ≠ i → k ≠ j → Dp k = D k := by
    intro k hki hkj; simp [hDp, Pi.single_apply, hki, hkj]
  have Dm_i : Dm i = D i - w := by simp [hDm, Pi.single_apply, hij]
  have Dm_j : Dm j = D j + w := by simp [hDm, Pi.single_apply, hji]
  have Dm_k : ∀ k, k ≠ i → k ≠ j → Dm k = D k := by
    intro k hki hkj; simp [hDm, Pi.single_apply, hki, hkj]
  have hsumP : ∑ k, Dp k = t := by
    simp only [hDp, Pi.sub_apply, Pi.add_apply, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_pi_single', Finset.mem_univ, if_true, hD.2]; ring
  have hsumM : ∑ k, Dm k = t := by
    simp only [hDm, Pi.sub_apply, Pi.add_apply, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_pi_single', Finset.mem_univ, if_true, hD.2]; ring
  have hu1 : u ≤ 1 / p - D i := min_le_left _ _
  have hu2 : u ≤ D j := min_le_right _ _
  have hw1 : w ≤ D i := min_le_left _ _
  have hw2 : w ≤ 1 / p - D j := min_le_right _ _
  have hPs : Dp ∈ slice n p t := by
    refine ⟨fun k => ?_, hsumP⟩
    by_cases hki : k = i
    · subst hki; rw [Dp_i]; constructor <;> linarith [hi.1]
    by_cases hkj : k = j
    · subst hkj; rw [Dp_j]; constructor <;> linarith [hj.2]
    rw [Dp_k k hki hkj]; exact hD.1 k
  have hMs : Dm ∈ slice n p t := by
    refine ⟨fun k => ?_, hsumM⟩
    by_cases hki : k = i
    · subst hki; rw [Dm_i]; constructor <;> linarith [hi.2]
    by_cases hkj : k = j
    · subst hkj; rw [Dm_j]; constructor <;> linarith [hj.1]
    rw [Dm_k k hki hkj]; exact hD.1 k
  -- frac strictly decreases
  have hsubP : frac p Dp ⊂ frac p D := by
    rw [Finset.ssubset_iff_of_subset]
    · rcases min_choice (1 / p - D i) (D j) with h | h
      · refine ⟨i, ?_, ?_⟩
        · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩
        · simp only [frac, Finset.mem_filter, Finset.mem_univ, true_and, Dp_i, ← hu, h]; intro h'
          linarith [h'.2]
      · refine ⟨j, ?_, ?_⟩
        · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩
        · simp only [frac, Finset.mem_filter, Finset.mem_univ, true_and, Dp_j, ← hu, h]; intro h'
          linarith [h'.1]
    · intro k hk
      simp only [frac, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      by_cases hki : k = i
      · subst hki; exact hi
      by_cases hkj : k = j
      · subst hkj; exact hj
      rwa [Dp_k k hki hkj] at hk
  have hsubM : frac p Dm ⊂ frac p D := by
    rw [Finset.ssubset_iff_of_subset]
    · rcases min_choice (D i) (1 / p - D j) with h | h
      · refine ⟨i, ?_, ?_⟩
        · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩
        · simp only [frac, Finset.mem_filter, Finset.mem_univ, true_and, Dm_i, ← hw, h]; intro h'
          linarith [h'.1]
      · refine ⟨j, ?_, ?_⟩
        · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩
        · simp only [frac, Finset.mem_filter, Finset.mem_univ, true_and, Dm_j, ← hw, h]; intro h'
          linarith [h'.2]
    · intro k hk
      simp only [frac, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      by_cases hki : k = i
      · subst hki; exact hi
      by_cases hkj : k = j
      · subst hkj; exact hj
      rwa [Dm_k k hki hkj] at hk
  -- D is a convex combination of Dp and Dm
  have huw : 0 < u + w := by linarith
  set α := w / (u + w)
  set β := u / (u + w)
  have hα : 0 ≤ α := div_nonneg hw0.le huw.le
  have hβ : 0 ≤ β := div_nonneg hu0.le huw.le
  have hαβ : α + β = 1 := by simp only [α, β]; field_simp; ring
  have hcomb : α • Dp + β • Dm = D := by
    funext k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hki : k = i
    · subst hki; rw [Dp_i, Dm_i]; simp only [α, β]; field_simp; ring
    by_cases hkj : k = j
    · subst hkj; rw [Dp_j, Dm_j]; simp only [α, β]; field_simp; ring
    rw [Dp_k k hki hkj, Dm_k k hki hkj, ← add_mul, hαβ, one_mul]
  have hconv := hf.2 hPs hMs hα hβ hαβ
  rw [hcomb] at hconv
  simp only [smul_eq_mul] at hconv
  rcases le_total (f Dp) (f Dm) with h | h
  · refine ⟨Dm, hMs, Finset.card_lt_card hsubM, ?_⟩
    have := mul_le_mul_of_nonneg_left h hα
    have e : α * f Dm + β * f Dm = f Dm := by rw [← add_mul, hαβ, one_mul]
    linarith
  · refine ⟨Dp, hPs, Finset.card_lt_card hsubP, ?_⟩
    have := mul_le_mul_of_nonneg_left h hβ
    have e : α * f Dp + β * f Dp = f Dp := by rw [← add_mul, hαβ, one_mul]
    linarith


/-! ### Identification of the extreme point -/

lemma antitone_eq_dStar {n : ℕ} {p t : ℝ} (hp : 0 < p) {E' : Fin n → ℝ}
    (hE : E' ∈ slice n p t) (hanti : Antitone E') (hfr : (frac p E').card ≤ 1) :
    E' = dStar n p t := by
  classical
  set A := Finset.univ.filter (fun j => E' j = 1 / p) with hA
  set K := A.card with hK
  have hmax : ∀ j, E' j ≤ 1 / p := fun j => (hE.1 j).2
  have hmin : ∀ j, 0 ≤ E' j := fun j => (hE.1 j).1
  have hKn : K ≤ n := by
    have := Finset.card_le_univ A; simpa using this
  have claimA : ∀ j : Fin n, E' j = 1 / p ↔ j.val < K := by
    intro j
    constructor
    · intro hj
      have hsub : Finset.Iic j ⊆ A := by
        intro i hi
        rw [Finset.mem_Iic] at hi
        simp only [hA, Finset.mem_filter, Finset.mem_univ, true_and]
        exact le_antisymm (hmax i) (hj ▸ hanti hi)
      have := Finset.card_le_card hsub
      rw [Fin.card_Iic] at this
      omega
    · intro hj
      by_contra hne
      have hsub : A ⊆ Finset.Iio j := by
        intro i hi
        simp only [hA, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        rw [Finset.mem_Iio]
        by_contra hji
        push_neg at hji
        exact hne (le_antisymm (hmax j) (hi ▸ hanti hji))
      have := Finset.card_le_card hsub
      rw [Fin.card_Iio] at this
      omega
  have huniq := Finset.card_le_one.1 hfr
  have claimB : ∀ j : Fin n, K < j.val → E' j = 0 := by
    intro j hj
    have hKlt : K < n := lt_trans hj j.isLt
    set k : Fin n := ⟨K, hKlt⟩
    have hk : E' k < 1 / p := lt_of_le_of_ne (hmax k) (fun h => by
      have := (claimA k).1 h; simp [k] at this)
    have hkj : k ≤ j := by rw [Fin.le_def]; simp [k]; omega
    have hle := hanti hkj
    by_contra hne
    have hpos : 0 < E' j := lt_of_le_of_ne (hmin j) (Ne.symm hne)
    have h1 : j ∈ frac p E' := Finset.mem_filter.2 ⟨Finset.mem_univ _, hpos, lt_of_le_of_lt hle hk⟩
    have h2 : k ∈ frac p E' := Finset.mem_filter.2 ⟨Finset.mem_univ _, lt_of_lt_of_le hpos hle, hk⟩
    have := huniq j h1 k h2
    rw [this] at hj; simp [k] at hj
  set r : ℝ := if h : K < n then E' ⟨K, h⟩ else 0 with hr
  have hp1 : 0 < 1 / p := by positivity
  have hr0 : 0 ≤ r := by simp only [hr]; split_ifs <;> simp [hmin]
  have hr1 : r < 1 / p := by
    simp only [hr]; split_ifs with h
    · exact lt_of_le_of_ne (hmax _) (fun h' => by have := (claimA _).1 h'; simp at this)
    · exact hp1
  have hpoint : ∀ j : Fin n,
      E' j = (if j.val < K then 1 / p else 0) + (if j.val = K then r else 0) := by
    intro j
    rcases lt_trichotomy j.val K with h | h | h
    · rw [if_pos h, if_neg (by omega), add_zero]; exact (claimA j).2 h
    · rw [if_neg (by omega), if_pos h, zero_add]
      simp only [hr, dif_pos (show K < n by rw [← h]; exact j.isLt)]
      congr 1; ext; simp [h]
    · rw [if_neg (by omega), if_neg (by omega), add_zero]; exact claimB j h
  have hsum : t = K / p + r := by
    rw [← hE.2]
    rw [Finset.sum_congr rfl (fun j _ => hpoint j)]
    rw [Fin.sum_univ_eq_sum_range (fun m => (if m < K then 1 / p else 0) + (if m = K then r else 0)) n]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' (Finset.range n) K (fun _ => r)]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const]
    have hf : (Finset.range n).filter (· < K) = Finset.range K := by
      ext m; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hf, Finset.card_range, nsmul_eq_mul]
    by_cases hKn' : K < n
    · rw [if_pos (Finset.mem_range.2 hKn')]; ring
    · rw [if_neg (by simpa using hKn')]
      simp only [hr, dif_neg hKn']; ring
  have hfloor : ⌊t * p⌋₊ = K := by
    have htp : t * p = K + r * p := by rw [hsum]; field_simp
    have hrp0 : 0 ≤ r * p := mul_nonneg hr0 hp.le
    have hrp1 : r * p < 1 := by
      have := mul_lt_mul_of_pos_right hr1 hp
      rwa [div_mul_cancel₀ 1 hp.ne'] at this
    have h0 : 0 ≤ t * p := by rw [htp]; exact add_nonneg (Nat.cast_nonneg _) hrp0
    apply (Nat.floor_eq_iff h0).2
    constructor <;> linarith
  funext j
  unfold dStar
  rw [hfloor]
  split_ifs with h1 h2
  · exact (claimA j).2 h1
  · rw [hpoint j, if_neg (by omega), if_pos h2, zero_add, hsum]; ring
  · exact claimB j (by omega)

lemma frac_perm {n : ℕ} (p : ℝ) (D : Fin n → ℝ) (π : Equiv.Perm (Fin n)) :
    (frac p (D ∘ π)).card = (frac p D).card := by
  classical
  have : frac p (D ∘ π) = (frac p D).map π.symm.toEmbedding := by
    ext j
    rw [Finset.mem_map_equiv]
    simp [frac]
  rw [this, Finset.card_map]

theorem excess_le_dStar {n d : ℕ} {p t a : ℝ} (hp : 0 < p) :
    ∀ D ∈ slice n p t, excessLoss n d a D ≤ excessLoss n d a (dStar n p t) := by
  intro D hD
  induction' h : (frac p D).card using Nat.strong_induction_on with k ih generalizing D
  by_cases hk : 1 < k
  · obtain ⟨D', hD', hlt, hle⟩ := smooth_step (excess_convex n d a p t) hD (h ▸ hk)
    exact hle.trans (ih _ (h ▸ hlt) D' hD' rfl)
  · push_neg at hk
    set π := Tuple.sort (fun j => -D j)
    have hmono := Tuple.monotone_sort (fun j => -D j)
    have hanti : Antitone (D ∘ π) := by
      intro x y hxy
      have := hmono hxy
      simp only [Function.comp_apply] at this ⊢
      linarith
    have hslice : D ∘ π ∈ slice n p t := by
      refine ⟨fun j => hD.1 (π j), ?_⟩
      simp only [Function.comp_apply]
      rw [Equiv.sum_comp π D]; exact hD.2
    have hfr : (frac p (D ∘ π)).card ≤ 1 := by rw [frac_perm, h]; exact hk
    have heq := antitone_eq_dStar hp hslice hanti hfr
    rw [← heq, excessLoss_perm n d a (slice_nonneg hD) π]

end RandRegSparse.L37

open RandRegSparse RandRegSparse.L37 in
theorem solution (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (n d : ℕ) (t a : ℝ)
    (ht : t ∈ Set.Icc (0 : ℝ) (n / p)) (ha : 0 < a) :
    ConvexOn ℝ (slice n p t) (excessLoss n d a) ∧
      ∀ D ∈ slice n p t, excessLoss n d a D ≤ excessLoss n d a (dStar n p t) :=
  ⟨excess_convex n d a p t, excess_le_dStar hp0⟩
