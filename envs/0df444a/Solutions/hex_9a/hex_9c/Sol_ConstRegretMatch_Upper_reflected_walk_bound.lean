-- Prove2me | solution 1 for ConstRegretMatch.Upper.reflected_walk_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T20:58:37.428757+00:00
-- url     : https://prove2.me/submissions/2676c358-2bcd-4f1f-9742-59d6db05e8c4

import Mathlib
import Definitions.hex_48.hex_f6.Def_ConstRegretMatch_Upper_Network
import Definitions.hex_3e.hex_72.Def_ConstRegretMatch_Upper_Arrivals

open ConstRegretMatch.Upper

namespace Lundberg

variable {n : ℕ}

lemma expect_mono (lam : Fin n → ℝ) (hlam : IsArrivalRates lam) (t : ℕ)
    (F G : (ℕ → Fin n) → ℝ) (h : ∀ ω, F ω ≤ G ω) : expect lam t F ≤ expect lam t G := by
  unfold expect
  split_ifs with hn
  · apply Finset.sum_le_sum
    intro w _
    apply mul_le_mul_of_nonneg_left (h _)
    exact Finset.prod_nonneg (fun s _ => (hlam.1 _).le)
  · exact le_refl _

lemma expect_sum {ι : Type*} (lam : Fin n → ℝ) (t : ℕ) (S : Finset ι)
    (F : ι → (ℕ → Fin n) → ℝ) :
    expect lam t (fun ω => ∑ a ∈ S, F a ω) = ∑ a ∈ S, expect lam t (F a) := by
  unfold expect
  split_ifs
  · simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  · simp

lemma expect_const_mul (lam : Fin n → ℝ) (t : ℕ) (c : ℝ) (F : (ℕ → Fin n) → ℝ) :
    expect lam t (fun ω => c * F ω) = c * expect lam t F := by
  unfold expect
  split_ifs
  · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro w _; ring
  · simp

lemma pos_of_rates (lam : Fin n → ℝ) (hlam : IsArrivalRates lam) : 0 < n := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; have := hlam.2; simp at this
  · exact h

lemma extendPath_snoc (t : ℕ) (w : Fin t → Fin n) (a : Fin n) (i0 : Fin n) :
    extendPath (Fin.snoc (α := fun _ => Fin n) w a) i0 =
      Function.update (extendPath w i0) t a := by
  funext s
  unfold extendPath
  rcases lt_trichotomy s t with h | h | h
  · have h1 : s < t + 1 := by omega
    rw [dif_pos h1, Function.update_of_ne (by omega), dif_pos h]
    have : (⟨s, h1⟩ : Fin (t + 1)) = Fin.castSucc ⟨s, h⟩ := rfl
    rw [this, Fin.snoc_castSucc]
  · subst h
    rw [dif_pos (by omega), Function.update_self]
    have : (⟨s, by omega⟩ : Fin (s + 1)) = Fin.last s := rfl
    rw [this, Fin.snoc_last]
  · rw [dif_neg (by omega), Function.update_of_ne (by omega), dif_neg (by omega)]

/-- Conditioning on the last arrival. -/
lemma expect_succ_last (lam : Fin n → ℝ) (t : ℕ) (F : (ℕ → Fin n) → ℝ) :
    expect lam (t + 1) F =
      expect lam t (fun ω => ∑ a, lam a * F (Function.update ω t a)) := by
  unfold expect
  split_ifs with hn
  · rw [← (Fin.snocEquiv (fun _ => Fin n)).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro w' _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [Fin.prod_univ_castSucc]
    have he : (Fin.snocEquiv fun _ => Fin n) (a, w') = Fin.snoc (α := fun _ => Fin n) w' a := rfl
    rw [he, extendPath_snoc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    ring
  · rfl

lemma expect_const (lam : Fin n → ℝ) (hlam : IsArrivalRates lam) (t : ℕ) (c : ℝ) :
    expect lam t (fun _ => c) = c := by
  induction t with
  | zero =>
    unfold expect
    rw [dif_pos (pos_of_rates lam hlam)]
    simp
  | succ t ih =>
    rw [expect_succ_last]
    have : (fun ω : ℕ → Fin n => ∑ a, lam a * c) = fun _ => c := by
      funext ω; rw [← Finset.sum_mul, hlam.2, one_mul]
    rw [this, ih]

lemma exp_mgf_le (lam : Fin n → ℝ) (hlam : IsArrivalRates lam) (φ : Fin n → ℝ) (L δ : ℝ)
    (hδ : 0 < δ) (hδL : δ ≤ L) (hφ : ∀ i, |φ i| ≤ L) (hdrift : ∑ i, lam i * φ i ≤ -δ) :
    ∑ i, lam i * Real.exp (δ / L ^ 2 * φ i) ≤ 1 := by
  have hL : 0 < L := lt_of_lt_of_le hδ hδL
  set β := δ / L ^ 2 with hβ
  have hβ0 : 0 < β := by positivity
  have hbound : ∀ i, Real.exp (β * φ i) ≤ 1 + β * φ i + (β * L) ^ 2 := by
    intro i
    have hx : |β * φ i| ≤ 1 := by
      rw [abs_mul, abs_of_pos hβ0]
      calc β * |φ i| ≤ β * L := mul_le_mul_of_nonneg_left (hφ i) hβ0.le
        _ = δ / L := by rw [hβ]; field_simp
        _ ≤ 1 := by rw [div_le_one hL]; exact hδL
    have h1 := Real.abs_exp_sub_one_sub_id_le hx
    have h2 : (β * φ i) ^ 2 ≤ (β * L) ^ 2 := by
      rw [mul_pow, mul_pow]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      exact sq_le_sq' (abs_le.mp (hφ i)).1 (abs_le.mp (hφ i)).2
    have := (abs_le.mp h1).2
    linarith
  calc ∑ i, lam i * Real.exp (β * φ i)
      ≤ ∑ i, lam i * (1 + β * φ i + (β * L) ^ 2) := by
        apply Finset.sum_le_sum; intro i _
        exact mul_le_mul_of_nonneg_left (hbound i) (hlam.1 i).le
    _ = (∑ i, lam i) * (1 + (β * L) ^ 2) + β * ∑ i, lam i * φ i := by
        rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro i _; ring
    _ ≤ 1 * (1 + (β * L) ^ 2) + β * (-δ) := by
        rw [hlam.2]; nlinarith
    _ = 1 := by
        have : (β * L) ^ 2 = β * δ := by rw [hβ]; field_simp
        rw [this]; ring

end Lundberg


open Lundberg

namespace Lundberg2

variable {n : ℕ}

/-- The walk depends only on the first `t` arrivals. -/
lemma walk_congr (φ : Fin n → ℝ) (W : ℕ → (ℕ → Fin n) → ℝ) (hW0 : ∀ ω, W 0 ω = 0)
    (hW : ∀ t ω, W (t + 1) ω = max 0 (W t ω + φ (ω t))) :
    ∀ t ω ω', (∀ s < t, ω s = ω' s) → W t ω = W t ω' := by
  intro t
  induction t with
  | zero => intro ω ω' _; rw [hW0, hW0]
  | succ t ih =>
    intro ω ω' h
    rw [hW, hW, ih ω ω' (fun s hs => h s (by omega)), h t (by omega)]

lemma walk_nonneg (φ : Fin n → ℝ) (W : ℕ → (ℕ → Fin n) → ℝ) (hW0 : ∀ ω, W 0 ω = 0)
    (hW : ∀ t ω, W (t + 1) ω = max 0 (W t ω + φ (ω t))) : ∀ t ω, 0 ≤ W t ω := by
  intro t ω
  cases t with
  | zero => rw [hW0]
  | succ t => rw [hW]; exact le_max_left _ _

lemma walk_le (φ : Fin n → ℝ) (L : ℝ) (hL : 0 ≤ L) (hφ : ∀ i, |φ i| ≤ L)
    (W : ℕ → (ℕ → Fin n) → ℝ) (hW0 : ∀ ω, W 0 ω = 0)
    (hW : ∀ t ω, W (t + 1) ω = max 0 (W t ω + φ (ω t))) : ∀ t ω, W t ω ≤ t * L := by
  intro t
  induction t with
  | zero => intro ω; rw [hW0]; simp
  | succ t ih =>
    intro ω
    rw [hW]
    apply max_le
    · push_cast; positivity
    · have := (abs_le.mp (hφ (ω t))).2
      have := ih ω
      push_cast; linarith

/-- Lundberg-type tail bound, by induction over time. -/
lemma tail_bound (lam : Fin n → ℝ) (hlam : IsArrivalRates lam) (φ : Fin n → ℝ) (β : ℝ)
    (hβ : 0 ≤ β) (hmgf : ∑ i, lam i * Real.exp (β * φ i) ≤ 1)
    (W : ℕ → (ℕ → Fin n) → ℝ) (hW0 : ∀ ω, W 0 ω = 0)
    (hW : ∀ t ω, W (t + 1) ω = max 0 (W t ω + φ (ω t))) :
    ∀ t (x : ℝ), expect lam t (fun ω => if x < W t ω then 1 else 0) ≤ Real.exp (-(β * x)) := by
  have hle1 : ∀ t (x : ℝ), expect lam t (fun ω => if x < W t ω then 1 else 0) ≤ 1 := by
    intro t x
    calc expect lam t (fun ω => if x < W t ω then 1 else 0) ≤ expect lam t (fun _ => 1) := by
          apply expect_mono lam hlam; intro ω; split_ifs <;> norm_num
      _ = 1 := expect_const lam hlam t 1
  have hneg : ∀ t (x : ℝ), x < 0 →
      expect lam t (fun ω => if x < W t ω then 1 else 0) ≤ Real.exp (-(β * x)) := by
    intro t x hx
    refine (hle1 t x).trans ?_
    apply Real.one_le_exp
    nlinarith
  intro t
  induction t with
  | zero =>
    intro x
    by_cases hx : x < 0
    · exact hneg 0 x hx
    · have : (fun ω => if x < W 0 ω then (1 : ℝ) else 0) = fun _ => 0 := by
        funext ω; rw [hW0]; rw [if_neg hx]
      rw [this, expect_const lam hlam]
      exact (Real.exp_pos _).le
  | succ t ih =>
    intro x
    by_cases hx : x < 0
    · exact hneg _ x hx
    push Not at hx
    rw [expect_succ_last]
    have hcongr : ∀ ω (a : Fin n), (if x < W (t + 1) (Function.update ω t a) then (1 : ℝ) else 0) =
        if x - φ a < W t ω then 1 else 0 := by
      intro ω a
      rw [hW, Function.update_self]
      rw [walk_congr φ W hW0 hW t (Function.update ω t a) ω
        (fun s hs => Function.update_of_ne (by omega) _ _)]
      by_cases h : x - φ a < W t ω
      · rw [if_pos h, if_pos]; exact lt_max_of_lt_right (by linarith)
      · rw [if_neg h, if_neg]
        push Not at h ⊢
        exact max_le hx (by linarith)
    simp_rw [hcongr]
    rw [expect_sum]
    simp_rw [expect_const_mul]
    calc ∑ a, lam a * expect lam t (fun ω => if x - φ a < W t ω then 1 else 0)
        ≤ ∑ a, lam a * Real.exp (-(β * (x - φ a))) := by
          apply Finset.sum_le_sum; intro a _
          exact mul_le_mul_of_nonneg_left (ih _) (hlam.1 a).le
      _ = Real.exp (-(β * x)) * ∑ a, lam a * Real.exp (β * φ a) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _
          rw [← mul_assoc, mul_comm (Real.exp _) (lam a), mul_assoc, ← Real.exp_add]
          ring_nf
      _ ≤ Real.exp (-(β * x)) * 1 :=
          mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le
      _ = Real.exp (-(β * x)) := mul_one _

/-- Discrete layer-cake inequality. -/
lemma layer (h w : ℝ) (hh : 0 < h) (hw : 0 ≤ w) :
    ∀ J : ℕ, w ≤ J * h → w ≤ h * ∑ j ∈ Finset.range J, (if (j : ℝ) * h < w then 1 else 0) := by
  intro J
  induction J with
  | zero => intro h0; simp at h0 ⊢; linarith
  | succ J ih =>
    intro hJ
    by_cases hc : w ≤ J * h
    · refine (ih hc).trans ?_
      apply mul_le_mul_of_nonneg_left _ hh.le
      rw [Finset.sum_range_succ]
      have : (0 : ℝ) ≤ if (J : ℝ) * h < w then 1 else 0 := by split_ifs <;> norm_num
      linarith
    · push Not at hc
      have : ∑ j ∈ Finset.range (J + 1), (if (j : ℝ) * h < w then (1 : ℝ) else 0) = J + 1 := by
        rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ))]
        · simp
        · intro j hj
          rw [Finset.mem_range] at hj
          have : (j : ℝ) ≤ J := by exact_mod_cast Nat.lt_succ_iff.mp hj
          rw [if_pos (by nlinarith)]
      rw [this]; push_cast at hJ; linarith

lemma geom_le_two (J : ℕ) : ∑ j ∈ Finset.range J, Real.exp (-(j : ℝ)) ≤ 2 := by
  have hq : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
    have := Real.add_one_le_exp 1; norm_num at this ⊢; linarith
  have h0 : 0 ≤ Real.exp (-1) := (Real.exp_pos _).le
  have : ∀ j : ℕ, Real.exp (-(j : ℝ)) = Real.exp (-1) ^ j := by
    intro j; rw [← Real.exp_nat_mul]; ring_nf
  simp_rw [this]
  have hlt : Real.exp (-1) < 1 := by linarith
  rw [geom_sum_eq hlt.ne]
  have h1 : 0 < 1 - Real.exp (-1) := by linarith
  rw [div_le_iff_of_neg (by linarith)]
  nlinarith [pow_nonneg h0 J]

end Lundberg2

open Lundberg2

theorem solution {n : ℕ} (lam : Fin n → ℝ) (hlam : IsArrivalRates lam)
    (φ : Fin n → ℝ) (L δ : ℝ) (hδ : 0 < δ) (hδL : δ ≤ L) (hφ : ∀ i, |φ i| ≤ L)
    (hdrift : ∑ i, lam i * φ i ≤ -δ)
    (W : ℕ → (ℕ → Fin n) → ℝ) (hW0 : ∀ ω, W 0 ω = 0)
    (hW : ∀ t ω, W (t + 1) ω = max 0 (W t ω + φ (ω t))) :
    ∀ t, expect lam t (W t) ≤ 2 * L ^ 2 / δ := by
  intro t
  have hL : 0 < L := lt_of_lt_of_le hδ hδL
  set β := δ / L ^ 2 with hβ
  have hβ0 : 0 < β := by positivity
  set h := 1 / β with hh
  have hh0 : 0 < h := by positivity
  obtain ⟨J, hJ⟩ := exists_nat_gt (t * L / h)
  have hpt : ∀ ω, W t ω ≤ h * ∑ j ∈ Finset.range J, (if (j : ℝ) * h < W t ω then 1 else 0) := by
    intro ω
    apply layer h _ hh0 (walk_nonneg φ W hW0 hW t ω)
    have := walk_le φ L hL.le hφ W hW0 hW t ω
    have : t * L / h * h = t * L := by field_simp
    nlinarith
  calc expect lam t (W t)
      ≤ expect lam t (fun ω => h * ∑ j ∈ Finset.range J, (if (j : ℝ) * h < W t ω then 1 else 0)) :=
        expect_mono lam hlam t _ _ hpt
    _ = h * ∑ j ∈ Finset.range J, expect lam t (fun ω => if (j : ℝ) * h < W t ω then 1 else 0) := by
        rw [expect_const_mul, expect_sum]
    _ ≤ h * ∑ j ∈ Finset.range J, Real.exp (-(j : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ hh0.le
        apply Finset.sum_le_sum; intro j _
        refine (tail_bound lam hlam φ β hβ0.le
          (exp_mgf_le lam hlam φ L δ hδ hδL hφ hdrift) W hW0 hW t _).trans (le_of_eq ?_)
        congr 1; rw [hh]; field_simp
    _ ≤ h * 2 := mul_le_mul_of_nonneg_left (geom_le_two J) hh0.le
    _ = 2 * L ^ 2 / δ := by rw [hh, hβ]; field_simp
