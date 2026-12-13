-- Prove2me | solution 1 for Zhang2026SptLpt.lemma6_sum
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T17:46:43.965855+00:00
-- url     : https://prove2.me/submissions/4de4e921-f975-4a79-b53f-8c80c7fdf4c1

import Mathlib
import Definitions.hex_1f.hex_8f.Def_Zhang2026SptLpt_Defs
set_option autoImplicit false

open Finset Filter Topology

namespace Zhang2026SptLpt



/-- The two branches compared: `2(v+1)/(v+2) - (v+2)/(v+1) = (v^2 - 2)/((v+1)(v+2))`. -/
theorem branch_diff (v : ℝ) (hv : 0 ≤ v) :
    2 * (v + 1) / (v + 2) - (v + 2) / (v + 1) = (v ^ 2 - 2) / ((v + 1) * (v + 2)) := by
  field_simp
  ring

/-- For `v ≥ 1`, `poaTwo v` is the smaller of the two branches. -/
theorem poaTwo_eq_min (v : ℝ) (hv : 1 ≤ v) :
    poaTwo v = min (2 * (v + 1) / (v + 2)) ((v + 2) / (v + 1)) := by
  have h1 : (0 : ℝ) < v + 1 := by linarith
  have h2 : (0 : ℝ) < v + 2 := by linarith
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  unfold poaTwo
  split_ifs with h
  · symm; apply min_eq_left
    rw [div_le_div_iff₀ h2 h1]
    nlinarith [mul_le_mul h h (by linarith) hs0]
  · symm; apply min_eq_right
    push Not at h
    rw [div_le_div_iff₀ h1 h2]
    nlinarith [mul_lt_mul'' h h hs0 hs0]

/-- The first branch is strictly increasing on `v ≥ 1`. -/
theorem branch1_strictMonoOn :
    StrictMonoOn (fun v : ℝ => 2 * (v + 1) / (v + 2)) (Set.Ici 1) := by
  intro a ha b hb hab
  simp only [Set.mem_Ici] at ha hb
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- The second branch is strictly decreasing on `v ≥ 1`. -/
theorem branch2_strictAntiOn :
    StrictAntiOn (fun v : ℝ => (v + 2) / (v + 1)) (Set.Ici 1) := by
  intro a ha b hb hab
  simp only [Set.mem_Ici] at ha hb
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- Both branches equal `√2` at `v = √2`. -/
theorem poaTwo_sqrt_two : poaTwo (Real.sqrt 2) = Real.sqrt 2 := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  unfold poaTwo
  rw [if_pos le_rfl, div_eq_iff (by linarith)]
  nlinarith

/-- Corollary 1: `sup_{v ≥ 1} PoA_Cmax(v) = √2`, attained at `v = √2`. -/
theorem cor1_isGreatest : IsGreatest (poaTwo '' Set.Ici 1) (Real.sqrt 2) := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by norm_num)
  refine ⟨⟨Real.sqrt 2, h1, poaTwo_sqrt_two⟩, ?_⟩
  rintro y ⟨v, hv, rfl⟩
  simp only [Set.mem_Ici] at hv
  unfold poaTwo
  split_ifs with h
  · rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_le_mul h h (by linarith) hs0]
  · push Not at h
    rw [div_le_iff₀ (by linarith)]
    nlinarith

/-- At `v = 1` the PoA equals `4/3`. -/
theorem poaTwo_one : poaTwo 1 = 4 / 3 := by
  have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by norm_num)
  unfold poaTwo
  rw [if_pos h1]
  norm_num

/-- The PoA tends to `1` as `v → ∞`. -/
theorem poaTwo_tendsto : Tendsto poaTwo atTop (𝓝 1) := by
  have hev : (fun v : ℝ => 1 + 1 / (v + 1)) =ᶠ[atTop] poaTwo := by
    filter_upwards [eventually_gt_atTop (Real.sqrt 2)] with v hv
    have hv0 : 0 < v := lt_of_le_of_lt (Real.sqrt_nonneg 2) hv
    unfold poaTwo
    rw [if_neg (not_le.mpr hv)]
    field_simp
    ring
  refine Tendsto.congr' hev ?_
  have : Tendsto (fun v : ℝ => 1 / (v + 1)) atTop (𝓝 0) := by
    have h := tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_id)
    simpa [Function.comp_def] using h
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).add this




/-- Theorem 1, lower-bound construction: with `F(σ) = h m ℓ (m ℓ + 1)/2 + (m - h) m ℓ` and
`F̂ = m h ℓ (h ℓ + 1)/2 + (m - h)(m + h) ℓ`, the ratio tends to `m / h` as `ℓ → ∞`. -/
theorem thm1_ratio_tendsto (m h : ℝ) (hh : 0 < h) (hm : 0 < m) :
    Tendsto (fun ℓ : ℕ => (h * m * ℓ * (m * ℓ + 1) / 2 + (m - h) * m * ℓ) /
      (m * h * ℓ * (h * ℓ + 1) / 2 + (m - h) * (m + h) * ℓ)) atTop (𝓝 (m / h)) := by
  have hev : (fun ℓ : ℕ => (h * m ^ 2 / 2 + (h * m / 2 + (m - h) * m) * (1 / (ℓ : ℝ))) /
      (m * h ^ 2 / 2 + (m * h / 2 + (m - h) * (m + h)) * (1 / (ℓ : ℝ)))) =ᶠ[atTop]
      (fun ℓ : ℕ => (h * m * ℓ * (m * ℓ + 1) / 2 + (m - h) * m * ℓ) /
      (m * h * ℓ * (h * ℓ + 1) / 2 + (m - h) * (m + h) * ℓ)) := by
    filter_upwards [eventually_gt_atTop 0] with ℓ hℓ
    have hl : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
    rw [← mul_div_mul_right _ _ (pow_pos hl 2).ne']
    congr 1 <;> field_simp <;> ring
  refine Tendsto.congr' hev ?_
  have h0 : Tendsto (fun ℓ : ℕ => 1 / (ℓ : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have hlim : m / h = (h * m ^ 2 / 2 + (h * m / 2 + (m - h) * m) * 0) /
      (m * h ^ 2 / 2 + (m * h / 2 + (m - h) * (m + h)) * 0) := by
    field_simp
    ring
  rw [hlim]
  refine Tendsto.div (tendsto_const_nhds.add (tendsto_const_nhds.mul h0))
    (tendsto_const_nhds.add (tendsto_const_nhds.mul h0)) ?_
  simp only [mul_zero, add_zero]
  positivity

/-- `g_i(R, p) ≥ s_i R - p`. -/
theorem gfun_ge {m : ℕ} (s : Fin m → ℝ) (i : Fin m) (R p : ℝ) : s i * R - p ≤ gfun s i R p := by
  unfold gfun
  split_ifs with h
  · linarith
  · exact le_max_right _ _

/-- `(R, p) = (1, 0)` is feasible in the threshold-capacity problem. -/
theorem UT_one_mem {m : ℕ} (s : Fin m → ℝ) (h : ℕ) (hm : 0 < m) (hs : ∀ i, 0 < s i) :
    (1 : ℝ) ∈ {R : ℝ | ∃ p : ℝ,
    p + ∑ i ∈ univ.filter (fun i : Fin m => (i : ℕ) < h), posPart (s i * R - p)
        + ∑ i ∈ univ.filter (fun i : Fin m => h ≤ (i : ℕ)), gfun s i R p ≤ ∑ i, s i ∧
    p + ∑ i ∈ univ.filter (fun i : Fin m => h ≤ (i : ℕ)), gfun s i R p ≤ capE s p ∧
    0 ≤ p ∧ p ≤ s ⟨m - 1, by omega⟩ ∧ 1 ≤ R} := by
  have hg : ∀ i, gfun s i 1 0 = s i := by
    intro i; unfold gfun
    rw [if_neg (by have := hs i; linarith), mul_one, sub_zero]
    exact max_eq_right (hs i).le
  have hp : ∀ i, posPart (s i * 1 - 0) = s i := by
    intro i; unfold posPart; rw [mul_one, sub_zero]; exact max_eq_left (hs i).le
  have hsplit := sum_filter_add_sum_filter_not univ (fun i : Fin m => (i : ℕ) < h) s
  have hnot : univ.filter (fun i : Fin m => ¬ (i : ℕ) < h) =
      univ.filter (fun i : Fin m => h ≤ (i : ℕ)) := by
    ext i; simp
  rw [hnot] at hsplit
  have hcap : capE s 0 = ∑ i, s i := by
    unfold capE; rw [filter_true_of_mem (fun i _ => (hs i).le)]
  have hH : 0 ≤ ∑ i ∈ univ.filter (fun i : Fin m => (i : ℕ) < h), s i :=
    sum_nonneg (fun i _ => (hs i).le)
  refine ⟨0, ?_, ?_, le_rfl, (hs _).le, le_rfl⟩
  · simp only [hp, hg, zero_add]; linarith
  · simp only [hg, zero_add, hcap]; linarith

/-- The constraint set of the threshold-capacity problem is bounded by `1 + (m-1) s_m / S`. -/
theorem UT_mem_le {m : ℕ} (s : Fin m → ℝ) (h : ℕ) (hm : 0 < m) (hs : ∀ i, 0 < s i) (R p : ℝ)
    (h1 : p + ∑ i ∈ univ.filter (fun i : Fin m => (i : ℕ) < h), posPart (s i * R - p)
        + ∑ i ∈ univ.filter (fun i : Fin m => h ≤ (i : ℕ)), gfun s i R p ≤ ∑ i, s i)
    (hp : p ≤ s ⟨m - 1, by omega⟩) :
    R ≤ 1 + ((m : ℝ) - 1) * s ⟨m - 1, by omega⟩ / ∑ i, s i := by
  have hS : 0 < ∑ i, s i := sum_pos (fun i _ => hs i) ⟨⟨0, hm⟩, mem_univ _⟩
  have hH : ∑ i ∈ univ.filter (fun i : Fin m => (i : ℕ) < h), (s i * R - p) ≤
      ∑ i ∈ univ.filter (fun i : Fin m => (i : ℕ) < h), posPart (s i * R - p) :=
    sum_le_sum (fun i _ => le_max_left _ _)
  have hL : ∑ i ∈ univ.filter (fun i : Fin m => h ≤ (i : ℕ)), (s i * R - p) ≤
      ∑ i ∈ univ.filter (fun i : Fin m => h ≤ (i : ℕ)), gfun s i R p :=
    sum_le_sum (fun i _ => gfun_ge s i R p)
  have hsplit := sum_filter_add_sum_filter_not univ (fun i : Fin m => (i : ℕ) < h)
    (fun i => s i * R - p)
  have hnot : univ.filter (fun i : Fin m => ¬ (i : ℕ) < h) =
      univ.filter (fun i : Fin m => h ≤ (i : ℕ)) := by
    ext i; simp
  rw [hnot] at hsplit
  have htot : ∑ i, (s i * R - p) = (∑ i, s i) * R - m * p := by
    rw [sum_sub_distrib, ← sum_mul]; simp
  have key : (∑ i, s i) * R ≤ (∑ i, s i) + ((m : ℝ) - 1) * p := by linarith
  have hm1 : (0 : ℝ) ≤ (m : ℝ) - 1 := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have key2 : (∑ i, s i) * R ≤ (∑ i, s i) + ((m : ℝ) - 1) * s ⟨m - 1, by omega⟩ := by
    nlinarith [mul_le_mul_of_nonneg_left hp hm1]
  rw [← sub_le_iff_le_add', le_div_iff₀ hS]
  nlinarith

/-- Theorem 3, first inequality of (UT-old): `U_T ≤ 1 + (m - 1) s_m / S`. -/
theorem UT_le {m : ℕ} (s : Fin m → ℝ) (h : ℕ) (hm : 0 < m) (hs : ∀ i, 0 < s i) :
    UT s h hm ≤ 1 + ((m : ℝ) - 1) * s ⟨m - 1, by omega⟩ / ∑ i, s i := by
  unfold UT
  refine csSup_le ⟨1, UT_one_mem s h hm hs⟩ ?_
  rintro R ⟨p, h1, -, -, hp, -⟩
  exact UT_mem_le s h hm hs R p h1 hp

/-- `U_T ≥ 1`. -/
theorem one_le_UT {m : ℕ} (s : Fin m → ℝ) (h : ℕ) (hm : 0 < m) (hs : ∀ i, 0 < s i) :
    1 ≤ UT s h hm := by
  unfold UT
  refine le_csSup ⟨1 + ((m : ℝ) - 1) * s ⟨m - 1, by omega⟩ / ∑ i, s i, ?_⟩
    (UT_one_mem s h hm hs)
  rintro R ⟨p, h1, -, -, hp, -⟩
  exact UT_mem_le s h hm hs R p h1 hp

/-- Theorem 3, second inequality of (UT-old):
`1 + (m - 1) s_m / S ≤ 1 + (1 - 1/m) s_m / s_1` for nondecreasing positive speeds. -/
theorem UT_bound_chain {m : ℕ} (s : Fin m → ℝ) (hm : 0 < m) (hs : ∀ i, 0 < s i)
    (hmono : Monotone s) :
    1 + ((m : ℝ) - 1) * s ⟨m - 1, by omega⟩ / ∑ i, s i ≤
      1 + (1 - 1 / (m : ℝ)) * s ⟨m - 1, by omega⟩ / s ⟨0, hm⟩ := by
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hS : (m : ℝ) * s ⟨0, hm⟩ ≤ ∑ i, s i := by
    have := sum_le_sum (fun (i : Fin m) (_ : i ∈ univ) =>
      hmono (show (⟨0, hm⟩ : Fin m) ≤ i from Fin.mk_le_of_le_val (Nat.zero_le _)))
    simpa using this
  have h0 := hs ⟨0, hm⟩
  have hl := hs ⟨m - 1, by omega⟩
  have hSpos : 0 < (m : ℝ) * s ⟨0, hm⟩ := by positivity
  have e : (1 - 1 / (m : ℝ)) * s ⟨m - 1, by omega⟩ / s ⟨0, hm⟩ =
      ((m : ℝ) - 1) * s ⟨m - 1, by omega⟩ / ((m : ℝ) * s ⟨0, hm⟩) := by
    field_simp
  rw [e, add_le_add_iff_left]
  apply div_le_div_of_nonneg_left _ hSpos hS
  have : (0 : ℝ) ≤ (m : ℝ) - 1 := by linarith
  positivity

/-- The point `R = 1, p = 0, b_i = s_i` is feasible for the fluid program. -/
theorem LF_one_mem {m : ℕ} (s : Fin m → ℝ) (h : ℕ) (hh : 1 ≤ h) (hhm : h < m)
    (hs : ∀ i, 0 < s i) :
    (1 : ℝ) ∈ {R : ℝ | ∃ (p : ℝ) (b : Fin m → ℝ),
    (∑ i ∈ univ.filter (fun i : Fin m => (i : ℕ) < h), s i) * (R - p / s ⟨h - 1, by omega⟩) + p
        + ∑ i ∈ univ.filter (fun i : Fin m => h ≤ (i : ℕ)), b i ≤ ∑ i, s i ∧
    (∀ i : Fin m, h ≤ (i : ℕ) → p ≤ b i ∧ s i * R - p ≤ b i ∧ b i ≤ s i) ∧
    0 ≤ p ∧ p ≤ s ⟨h - 1, by omega⟩ ∧ 1 ≤ R} := by
  have hsplit := sum_filter_add_sum_filter_not univ (fun i : Fin m => (i : ℕ) < h) s
  have hnot : univ.filter (fun i : Fin m => ¬ (i : ℕ) < h) =
      univ.filter (fun i : Fin m => h ≤ (i : ℕ)) := by
    ext i; simp
  rw [hnot] at hsplit
  refine ⟨0, s, ?_, fun i _ => ⟨(hs i).le, by linarith, le_rfl⟩, le_rfl, (hs _).le, le_rfl⟩
  simp only [zero_div, sub_zero, mul_one, add_zero]
  linarith

/-- Remark after Corollary 2: feasibility of the fluid program forces `R ≤ 1 + s_h / s_m`, so
`L_F ≤ 1 + s_h / s_m`. -/
theorem LF_le {m : ℕ} (s : Fin m → ℝ) (h : ℕ) (hh : 1 ≤ h) (hhm : h < m) (hs : ∀ i, 0 < s i) :
    LF s h hh hhm ≤ 1 + s ⟨h - 1, by omega⟩ / s ⟨m - 1, by omega⟩ := by
  unfold LF
  refine csSup_le ⟨1, LF_one_mem s h hh hhm hs⟩ ?_
  rintro R ⟨p, b, -, hb, -, hp, -⟩
  obtain ⟨-, h2, h3⟩ := hb ⟨m - 1, by omega⟩ (by simp only; omega)
  have hl := hs ⟨m - 1, by omega⟩
  rw [← sub_le_iff_le_add', le_div_iff₀ hl]
  nlinarith

/-- `L_F ≥ 1`. -/
theorem one_le_LF {m : ℕ} (s : Fin m → ℝ) (h : ℕ) (hh : 1 ≤ h) (hhm : h < m)
    (hs : ∀ i, 0 < s i) : 1 ≤ LF s h hh hhm := by
  unfold LF
  refine le_csSup ⟨1 + s ⟨h - 1, by omega⟩ / s ⟨m - 1, by omega⟩, ?_⟩ (LF_one_mem s h hh hhm hs)
  rintro R ⟨p, b, -, hb, -, hp, -⟩
  obtain ⟨-, h2, h3⟩ := hb ⟨m - 1, by omega⟩ (by simp only; omega)
  have hl := hs ⟨m - 1, by omega⟩
  rw [← sub_le_iff_le_add', le_div_iff₀ hl]
  nlinarith

/-- Corollary 3, the speed condition: for `h = 1` and `m ≥ 2` positive speeds,
`S > (2·1 - 1) s_m`. -/
theorem cor3_condition {m : ℕ} (s : Fin m → ℝ) (hm : 2 ≤ m) (hs : ∀ i, 0 < s i) :
    (2 * 1 - 1 : ℝ) * s ⟨m - 1, by omega⟩ < ∑ i, s i := by
  have h0 := hs ⟨0, by omega⟩
  have hsub : ({⟨0, by omega⟩, ⟨m - 1, by omega⟩} : Finset (Fin m)) ⊆ univ := subset_univ _
  have hne : (⟨0, by omega⟩ : Fin m) ≠ ⟨m - 1, by omega⟩ := by
    intro h; simp only [Fin.mk.injEq] at h; omega
  have := sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => (hs i).le)
  rw [sum_pair hne] at this
  linarith

/-- Corollary 3, two machines: `S / s_1 = 1 + v` with `v = s_2 / s_1`. -/
theorem cor3_two (s₁ s₂ : ℝ) (h₁ : 0 < s₁) : (∑ i, ![s₁, s₂] i) / ![s₁, s₂] 0 = 1 + s₂ / s₁ := by
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp




/-- Lemma 7, bound `B_1` for one choice of counts. -/
theorem posCost_ge_B1 {m : ℕ} (s : Fin m → ℝ) (hm : 0 < m) (hs : ∀ i, 0 < s i)
    (hmono : Monotone s) (k : Fin m → ℕ) :
    ((∑ i, k i : ℕ) : ℝ) ^ 2 / (2 * ∑ i, s i) + ((∑ i, k i : ℕ) : ℝ) / (2 * s ⟨m - 1, by omega⟩)
      ≤ posCost s k := by
  have hS : 0 < ∑ i, s i := sum_pos (fun i _ => hs i) ⟨⟨0, hm⟩, mem_univ _⟩
  have hl := hs ⟨m - 1, by omega⟩
  have hcs := sq_sum_div_le_sum_sq_div univ (fun i => (k i : ℝ)) (fun i _ => hs i)
  have hlin : ((∑ i, k i : ℕ) : ℝ) / s ⟨m - 1, by omega⟩ ≤ ∑ i, (k i : ℝ) / s i := by
    rw [Nat.cast_sum, sum_div]
    refine sum_le_sum (fun i _ => div_le_div_of_nonneg_left (Nat.cast_nonneg _) (hs i) ?_)
    exact hmono (by have := i.isLt; show (i : ℕ) ≤ m - 1; omega)
  have e : posCost s k = (∑ i, (k i : ℝ) ^ 2 / s i) / 2 + (∑ i, (k i : ℝ) / s i) / 2 := by
    unfold posCost
    rw [sum_div, sum_div, ← sum_add_distrib]
    refine sum_congr rfl (fun i _ => ?_)
    have := hs i
    field_simp
  rw [e, Nat.cast_sum]
  rw [Nat.cast_sum] at hlin
  have e1 : (∑ i, (k i : ℝ)) ^ 2 / (2 * ∑ i, s i) = (∑ i, (k i : ℝ)) ^ 2 / (∑ i, s i) / 2 := by
    rw [div_div, mul_comm]
  have e2 : (∑ i, (k i : ℝ)) / (2 * s ⟨m - 1, by omega⟩) =
      (∑ i, (k i : ℝ)) / s ⟨m - 1, by omega⟩ / 2 := by
    rw [div_div, mul_comm]
  rw [e1, e2]
  linarith

/-- Lemma 7, bound `B_2` for one choice of counts. -/
theorem posCost_ge_B2 {m : ℕ} (s : Fin m → ℝ) (hm : 0 < m) (hs : ∀ i, 0 < s i)
    (k : Fin m → ℕ) :
    (((∑ i, k i : ℕ) : ℝ) + m / 2) ^ 2 / (2 * ∑ i, s i) - (1 / 8) * ∑ i, 1 / s i
      ≤ posCost s k := by
  have hS : 0 < ∑ i, s i := sum_pos (fun i _ => hs i) ⟨⟨0, hm⟩, mem_univ _⟩
  have hcs := sq_sum_div_le_sum_sq_div univ (fun i => (k i : ℝ) + 1 / 2) (fun i _ => hs i)
  have hsum : ∑ i, ((k i : ℝ) + 1 / 2) = ((∑ i, k i : ℕ) : ℝ) + m / 2 := by
    rw [sum_add_distrib, Nat.cast_sum]; simp; ring
  rw [hsum] at hcs
  have e : posCost s k = (∑ i, ((k i : ℝ) + 1 / 2) ^ 2 / s i) / 2 - (1 / 8) * ∑ i, 1 / s i := by
    unfold posCost
    rw [sum_div, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl (fun i _ => ?_)
    have := hs i
    field_simp
    ring
  rw [e]
  have e1 : (((∑ i, k i : ℕ) : ℝ) + m / 2) ^ 2 / (2 * ∑ i, s i) =
      (((∑ i, k i : ℕ) : ℝ) + m / 2) ^ 2 / (∑ i, s i) / 2 := by
    rw [div_div, mul_comm]
  rw [e1]
  linarith

theorem Dq_nonempty {m : ℕ} (s : Fin m → ℝ) (hm : 0 < m) (q : ℕ) :
    {x : ℝ | ∃ k : Fin m → ℕ, ∑ i, k i = q ∧ x = posCost s k}.Nonempty := by
  refine ⟨_, fun i => if i = ⟨0, hm⟩ then q else 0, ?_, rfl⟩
  simp

/-- Lemma 7, (B1): `D_q ≥ q^2 / (2S) + q / (2 s_m)`. -/
theorem lemma7_B1 {m : ℕ} (s : Fin m → ℝ) (hm : 0 < m) (hs : ∀ i, 0 < s i)
    (hmono : Monotone s) (q : ℕ) :
    (q : ℝ) ^ 2 / (2 * ∑ i, s i) + (q : ℝ) / (2 * s ⟨m - 1, by omega⟩) ≤ Dq s q := by
  unfold Dq
  refine le_csInf (Dq_nonempty s hm q) ?_
  rintro x ⟨k, hk, rfl⟩
  have := posCost_ge_B1 s hm hs hmono k
  rwa [hk] at this

/-- Lemma 7, (B2): `D_q ≥ (q + m/2)^2 / (2S) - (1/8) Σ_i 1/s_i`. -/
theorem lemma7_B2 {m : ℕ} (s : Fin m → ℝ) (hm : 0 < m) (hs : ∀ i, 0 < s i) (q : ℕ) :
    ((q : ℝ) + m / 2) ^ 2 / (2 * ∑ i, s i) - (1 / 8) * ∑ i, 1 / s i ≤ Dq s q := by
  unfold Dq
  refine le_csInf (Dq_nonempty s hm q) ?_
  rintro x ⟨k, hk, rfl⟩
  have := posCost_ge_B2 s hm hs k
  rwa [hk] at this

/-- Proof of Theorem 6, first step: if `S ≥ (2h - 1) s_m` then
`D_q ≥ q (q + 2h - 1) / (2S)`. -/
theorem Dq_ge_of_speed {m : ℕ} (s : Fin m → ℝ) (hm : 0 < m) (hs : ∀ i, 0 < s i)
    (hmono : Monotone s) (h : ℕ)
    (hcond : (2 * (h : ℝ) - 1) * s ⟨m - 1, by omega⟩ ≤ ∑ i, s i) (q : ℕ) :
    (q : ℝ) * (q + 2 * h - 1) / (2 * ∑ i, s i) ≤ Dq s q := by
  refine le_trans ?_ (lemma7_B1 s hm hs hmono q)
  have hS : 0 < ∑ i, s i := sum_pos (fun i _ => hs i) ⟨⟨0, hm⟩, mem_univ _⟩
  have hl := hs ⟨m - 1, by omega⟩
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have key : (q : ℝ) * (2 * h - 1) / (2 * ∑ i, s i) ≤ (q : ℝ) / (2 * s ⟨m - 1, by omega⟩) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hcond hq]
  have e : (q : ℝ) * (q + 2 * h - 1) / (2 * ∑ i, s i) =
      (q : ℝ) ^ 2 / (2 * ∑ i, s i) + (q : ℝ) * (2 * h - 1) / (2 * ∑ i, s i) := by
    field_simp; ring
  rw [e]
  linarith

/-- Lemma 8, tail bound (A-tail): if `a_r ≤ h/S_H + T + (r - N - 1)/S_H` for `r > N`, then
`A_{N+y} ≤ A_N + (T + (h - 1/2)/S_H) y + y^2 / (2 S_H)`, where `A_k = Σ_{r=1}^k a_r`. -/
theorem lemma8_tail (a : ℕ → ℝ) (N h : ℕ) (SH T : ℝ) (hSH : 0 < SH)
    (ha : ∀ r, N < r → a r ≤ h / SH + T + ((r : ℝ) - N - 1) / SH) (y : ℕ) :
    ∑ r ∈ Icc 1 (N + y), a r ≤
      ∑ r ∈ Icc 1 N, a r + (T + ((h : ℝ) - 1 / 2) / SH) * y + (y : ℝ) ^ 2 / (2 * SH) := by
  induction y with
  | zero => simp
  | succ y ih =>
    rw [← add_assoc, sum_Icc_succ_top (by omega)]
    have hy := ha (N + y + 1) (by omega)
    push_cast at hy ⊢
    have e : ((h : ℝ) / SH + T + ((N : ℝ) + y + 1 - N - 1) / SH) =
        (T + ((h : ℝ) - 1 / 2) / SH) * 1 + ((y : ℝ) + 1) ^ 2 / (2 * SH) - (y : ℝ) ^ 2 / (2 * SH)
        := by
      field_simp; ring
    rw [e] at hy
    nlinarith




/-- `(t + r - 1) / r = ⌈t / r⌉` for `r ≥ 1`, so `G r q` is the paper's `Σ_{t=1}^q ⌈t/r⌉`. -/
theorem G_eq_ceil (r q : ℕ) (hr : 1 ≤ r) :
    G r q = ∑ t ∈ Icc 1 q, ⌈(t : ℚ) / r⌉₊ := by
  unfold G
  refine sum_congr rfl (fun t _ => ?_)
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  have hr' : (0 : ℚ) < ((r' + 1 : ℕ) : ℚ) := by positivity
  rw [show t + (r' + 1) - 1 = t + r' by omega]
  have hdm := Nat.div_add_mod (t + r') (r' + 1)
  have hml := Nat.mod_lt (t + r') (by omega : 0 < r' + 1)
  apply le_antisymm
  · -- `(t + r - 1) / r ≤ ⌈t / r⌉`
    have hc : (t : ℚ) / ((r' + 1 : ℕ) : ℚ) ≤ ⌈(t : ℚ) / ((r' + 1 : ℕ) : ℚ)⌉₊ := Nat.le_ceil _
    rw [div_le_iff₀ hr'] at hc
    have hc' : t ≤ ⌈(t : ℚ) / ((r' + 1 : ℕ) : ℚ)⌉₊ * (r' + 1) := by exact_mod_cast hc
    rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
    simp only [Nat.add_sub_cancel]
    nlinarith
  · -- `⌈t / r⌉ ≤ (t + r - 1) / r`
    rw [Nat.ceil_le, div_le_iff₀ hr']
    have : t ≤ (t + r') / (r' + 1) * (r' + 1) := by
      nlinarith [mul_comm (r' + 1) ((t + r') / (r' + 1))]
    exact_mod_cast this

/-- Closed form: `2 r G_r(q) = q^2 + r q + b (r - b)` with `b = q mod r`. -/
theorem two_mul_G (r q : ℕ) (hr : 1 ≤ r) :
    2 * (r * G r q) = q * q + r * q + (q % r) * (r - q % r) := by
  induction q with
  | zero => simp [G]
  | succ q ih =>
    have hG : G r (q + 1) = G r q + (q / r + 1) := by
      unfold G
      rw [sum_Icc_succ_top (by omega)]
      congr 1
      rw [show q + 1 + r - 1 = q + 1 * r by omega, Nat.add_mul_div_right _ _ (by omega)]
    have hdm := Nat.div_add_mod q r
    have hml := Nat.mod_lt q (by omega : 0 < r)
    rw [hG]
    set a := q / r with ha
    set b := q % r with hb
    rcases Nat.lt_or_ge (b + 1) r with hlt | hge
    · have hmod : (q + 1) % r = b + 1 := by
        rw [← hdm, show r * a + b + 1 = b + 1 + r * a by ring, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt hlt]
      rw [hmod]
      obtain ⟨e, he⟩ : ∃ e, r = b + 1 + e := ⟨r - (b + 1), by omega⟩
      have h1 : r - b = e + 1 := by omega
      have h2 : r - (b + 1) = e := by omega
      rw [h1] at ih
      rw [h2]
      nlinarith
    · have hrb : r = b + 1 := by omega
      have hmod : (q + 1) % r = 0 := by
        rw [← hdm, show r * a + b + 1 = r * (a + 1) by rw [hrb]; ring]
        exact Nat.mul_mod_right _ _
      rw [hmod]
      have h1 : r - b = 1 := by omega
      rw [h1] at ih
      simp only [Nat.sub_zero, zero_mul, add_zero]
      nlinarith

/-- The monotone quantity `f(r) = r q + b (r - b)`, `b = q mod r`, increases from `r` to `r + 1`. -/
theorem G_step (r q : ℕ) (hr : 1 ≤ r) :
    r * q + (q % r) * (r - q % r) ≤ (r + 1) * q + (q % (r + 1)) * (r + 1 - q % (r + 1)) := by
  have hdm := Nat.div_add_mod q r
  have hml := Nat.mod_lt q (by omega : 0 < r)
  generalize q / r = a at hdm
  generalize hb : q % r = b at hdm hml ⊢
  obtain ⟨e, he⟩ : ∃ e, r = b + 1 + e := ⟨r - (b + 1), by omega⟩
  have h1 : r - b = e + 1 := by omega
  rw [h1]
  rcases le_or_gt a b with hab | hab
  · obtain ⟨d, hd⟩ : ∃ d, b = a + d := ⟨b - a, by omega⟩
    have hdr : d < r + 1 := by omega
    have hmod : q % (r + 1) = d := by
      rw [← hdm, hd, show r * a + (a + d) = d + (r + 1) * a by ring, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt hdr]
    have h2 : r + 1 - d = a + e + 2 := by omega
    rw [hmod, h2]
    subst hd
    subst he
    nlinarith
  · have hbr : b * (e + 1) ≤ a * r := by
      rw [he]; nlinarith
    have : b * (e + 1) ≤ q := by nlinarith
    nlinarith [Nat.zero_le ((q % (r + 1)) * (r + 1 - q % (r + 1)))]

/-- Lemma 3: for `1 ≤ h ≤ m` and every `q`, `h G_h(q) ≤ m G_m(q)`. -/
theorem lemma3 (q h m : ℕ) (hh : 1 ≤ h) (hhm : h ≤ m) : h * G h q ≤ m * G m q := by
  have key : ∀ k, h * q + (q % h) * (h - q % h) ≤ (h + k) * q + (q % (h + k)) * (h + k - q % (h + k)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => exact ih.trans (by simpa [add_assoc] using G_step (h + k) q (by omega))
  obtain ⟨k, rfl⟩ : ∃ k, m = h + k := ⟨m - h, by omega⟩
  have e1 := two_mul_G h q hh
  have e2 := two_mul_G (h + k) q (by omega)
  have := key k
  omega




theorem before_le {n m : ℕ} (p : Fin n → ℝ) (hp : ∀ j, 0 ≤ p j) (h : ℕ) (σ : Fin n → Fin m) (i : Fin m)
    (j : Fin n) : before p h σ i j ≤ ∑ k ∈ univ.filter (fun k => σ k = i ∧ k ≠ j), p k := by
  unfold before
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => hp k)
  intro k; simp only [mem_filter, mem_univ, true_and]; tauto

theorem before_nonneg {n m : ℕ} (p : Fin n → ℝ) (hp : ∀ j, 0 ≤ p j) (h : ℕ) (σ : Fin n → Fin m) (i : Fin m)
    (j : Fin n) : 0 ≤ before p h σ i j := sum_nonneg (fun k _ => hp k)

/-- Summing the jobs other than `t` over machines gives `P - p_t`. -/
theorem sum_machines_filter_ne {n m : ℕ} (p : Fin n → ℝ) (σ : Fin n → Fin m) (t : Fin n) :
    ∑ i, ∑ k ∈ univ.filter (fun k => σ k = i ∧ k ≠ t), p k = ∑ k, p k - p t := by
  simp_rw [sum_filter]
  rw [sum_comm]
  have : ∀ k : Fin n, (∑ i : Fin m, if σ k = i ∧ k ≠ t then p k else 0) =
      if k ≠ t then p k else 0 := by
    intro k
    by_cases hk : k = t
    · simp [hk]
    · simp [hk]
  simp_rw [this]
  rw [← sum_filter, filter_ne', sum_erase_eq_sub (mem_univ t)]

/-- Total load: summing machine loads gives `P`. -/
theorem sum_machines_filter {n m : ℕ} (p : Fin n → ℝ) (σ : Fin n → Fin m) :
    ∑ i, ∑ k ∈ univ.filter (fun k => σ k = i), p k = ∑ k, p k := by
  simp_rw [sum_filter]
  rw [sum_comm]
  simp

/-- In any centralized schedule, `s_i · max_j C_j ≥` load of machine `i`. -/
theorem load_le_sched {n m : ℕ} (p : Fin n → ℝ) (hp : ∀ j, 0 ≤ p j) (s : Fin m → ℝ) (hs : ∀ i, 0 < s i)
    (x : (Fin n → Fin m) × Equiv.Perm (Fin n)) (i : Fin m) (hn : 0 < n) :
    ∑ k ∈ univ.filter (fun k => x.1 k = i), p k ≤ s i * ⨆ j, schedCompl p s x j := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hbdd : BddAbove (Set.range (fun j => schedCompl p s x j)) := Set.finite_range _ |>.bddAbove
  have hsc_nonneg : ∀ j, 0 ≤ schedCompl p s x j := fun j =>
    div_nonneg (sum_nonneg (fun k _ => hp k)) (hs _).le
  rcases (univ.filter (fun k => x.1 k = i)).eq_empty_or_nonempty with hemp | hne
  · rw [hemp, sum_empty]
    exact mul_nonneg (hs i).le ((hsc_nonneg ⟨0, hn⟩).trans (le_ciSup hbdd _))
  · obtain ⟨j, hj, hmax⟩ := exists_max_image _ (fun k => x.2 k) hne
    simp only [mem_filter, mem_univ, true_and] at hj
    have hfil : univ.filter (fun k => x.1 k = x.1 j ∧ x.2 k ≤ x.2 j) =
        univ.filter (fun k => x.1 k = i) := by
      ext k
      simp only [mem_filter, mem_univ, true_and, hj]
      constructor
      · exact fun h => h.1
      · intro hk
        exact ⟨hk, hmax k (by simpa using hk)⟩
    have hle : schedCompl p s x j ≤ ⨆ j, schedCompl p s x j := le_ciSup hbdd j
    have hval : schedCompl p s x j = (∑ k ∈ univ.filter (fun k => x.1 k = i), p k) / s i := by
      unfold schedCompl; rw [hfil, hj]
    rw [hval, div_le_iff₀ (hs i)] at hle
    linarith [mul_comm (s i) (⨆ j, schedCompl p s x j)]

/-- In any centralized schedule, `max_j C_j ≥ p_t / s_m`. -/
theorem pt_le_sched {n m : ℕ} (p : Fin n → ℝ) (hp : ∀ j, 0 ≤ p j) (s : Fin m → ℝ) (hs : ∀ i, 0 < s i)
    (hmono : Monotone s) (hm : 0 < m) (x : (Fin n → Fin m) × Equiv.Perm (Fin n)) (t : Fin n) :
    p t / s ⟨m - 1, by omega⟩ ≤ ⨆ j, schedCompl p s x j := by
  have : Nonempty (Fin n) := ⟨t⟩
  have hbdd : BddAbove (Set.range (fun j => schedCompl p s x j)) := Set.finite_range _ |>.bddAbove
  refine le_trans ?_ (le_ciSup hbdd t)
  unfold schedCompl
  have h1 : p t ≤ ∑ k ∈ univ.filter (fun k => x.1 k = x.1 t ∧ x.2 k ≤ x.2 t), p k :=
    single_le_sum (f := p) (fun k _ => hp k) (by simp)
  have h2 : s (x.1 t) ≤ s ⟨m - 1, by omega⟩ :=
    hmono (by have := (x.1 t).isLt; show ((x.1 t : Fin m) : ℕ) ≤ m - 1; omega)
  calc p t / s ⟨m - 1, by omega⟩ ≤ p t / s (x.1 t) :=
        div_le_div_of_nonneg_left (hp t) (hs _) h2
    _ ≤ _ := div_le_div_of_nonneg_right h1 (hs _).le

/-- Theorem 3, the bound `PoA_Cmax ≤ 1 + (m - 1) s_m / S`, proved directly for any equilibrium
(via the critical-job inequality `S R - (m - 1) p ≤ S` used in the proof of Theorem 3). -/
theorem thm3_upper_simple {m : ℕ} (s : Fin m → ℝ) (h : ℕ) (hm : 0 < m) (hs : ∀ i, 0 < s i)
    (hmono : Monotone s) :
    UpperCmax s h (1 + ((m : ℝ) - 1) * s ⟨m - 1, by omega⟩ / ∑ i, s i) := by
  intro n p hp σ hσ
  have hp0 : ∀ j, 0 ≤ p j := fun j => (hp j).le
  have hS : 0 < ∑ i, s i := sum_pos (fun i _ => hs i) ⟨⟨0, hm⟩, mem_univ _⟩
  have hsm := hs ⟨m - 1, by omega⟩
  have hm1 : (0 : ℝ) ≤ (m : ℝ) - 1 := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  set c := 1 + ((m : ℝ) - 1) * s ⟨m - 1, by omega⟩ / ∑ i, s i with hc
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    unfold makespan optMakespan
    simp
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨t, ht⟩ := exists_eq_ciSup_of_finite (f := fun j => compl p s h σ j)
  unfold makespan
  rw [← ht]
  set R := compl p s h σ t
  -- equilibrium inequalities at the critical job
  have hne : ∀ i, s i * R ≤ p t + ∑ k ∈ univ.filter (fun k => σ k = i ∧ k ≠ t), p k := by
    intro i
    have h1 := hσ t i
    rw [le_div_iff₀ (hs i)] at h1
    linarith [before_le p hp0 h σ i t, mul_comm (s i) R]
  have hsum : (∑ i, s i) * R ≤ (m : ℝ) * p t + (∑ k, p k - p t) := by
    have := sum_le_sum (fun i (_ : i ∈ univ) => hne i)
    rw [sum_add_distrib, sum_machines_filter_ne] at this
    simpa [sum_mul] using this
  -- optimum
  obtain ⟨x, hx⟩ := exists_eq_ciInf_of_finite
    (f := fun x : (Fin n → Fin m) × Equiv.Perm (Fin n) => ⨆ j, schedCompl p s x j)
  unfold optMakespan
  rw [← hx]
  set M := ⨆ j, schedCompl p s x j
  have hP : ∑ k, p k ≤ (∑ i, s i) * M := by
    rw [← sum_machines_filter p x.1, sum_mul]
    exact sum_le_sum (fun i _ => load_le_sched p hp0 s hs x i hn)
  have hpt : p t ≤ s ⟨m - 1, by omega⟩ * M := by
    have := pt_le_sched p hp0 s hs hmono hm x t
    rwa [div_le_iff₀ hsm, mul_comm] at this
  have key : (∑ i, s i) * R ≤ (∑ i, s i) * (c * M) := by
    have e : (∑ i, s i) * (c * M) = (∑ i, s i) * M + ((m : ℝ) - 1) * (s ⟨m - 1, by omega⟩ * M) := by
      rw [hc]; field_simp
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left hpt hm1]
  exact le_of_mul_le_mul_left key hS

/-- Lemma 6, summed deviation inequality: for jobs indexed in nondecreasing order of requirement
(`p` monotone), every equilibrium satisfies `S_H F(σ) ≤ Σ_j (n - j + h) p_j` (paper indexing
`j = 1, ..., n`; here `j` is `0`-based, so the coefficient is `n - 1 - j + h`). -/
theorem lemma6_sum_arch {n m : ℕ} (s : Fin m → ℝ) (h : ℕ) (hs : ∀ i, 0 < s i) (p : Fin n → ℝ)
    (hp : ∀ j, 0 < p j) (hpm : Monotone p) (σ : Fin n → Fin m) (hσ : IsNE p s h σ) :
    (∑ i ∈ univ.filter (fun i : Fin m => (i : ℕ) < h), s i) * totalCT p s h σ ≤
      ∑ j : Fin n, ((n : ℝ) - 1 - (j : ℕ) + h) * p j := by
  have hp0 : ∀ j, 0 ≤ p j := fun j => (hp j).le
  set H := univ.filter (fun i : Fin m => (i : ℕ) < h)
  -- SPT priority means smaller index
  have hprec : ∀ (i : Fin m), (i : ℕ) < h → ∀ k j, prec p h i k j → k < j := by
    intro i hi k j hkj
    unfold prec at hkj
    rw [if_pos hi] at hkj
    rcases hkj with hlt | ⟨-, hlt⟩
    · by_contra hc
      push Not at hc
      exact absurd (hpm hc) (not_le.mpr hlt)
    · exact hlt
  have hjob : ∀ j, (∑ i ∈ H, s i) * compl p s h σ j ≤
      (H.card : ℝ) * p j + ∑ k ∈ univ.filter (fun k => k < j), p k := by
    intro j
    have h1 : ∀ i ∈ H, s i * compl p s h σ j ≤
        p j + ∑ k ∈ univ.filter (fun k => σ k = i ∧ k < j), p k := by
      intro i hi
      simp only [H, mem_filter, mem_univ, true_and] at hi
      have := hσ j i
      rw [le_div_iff₀ (hs i)] at this
      have hb : before p h σ i j ≤ ∑ k ∈ univ.filter (fun k => σ k = i ∧ k < j), p k := by
        unfold before
        refine sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => hp0 k)
        intro k
        simp only [mem_filter, mem_univ, true_and]
        rintro ⟨h1, -, h3⟩
        exact ⟨h1, hprec i hi k j h3⟩
      linarith [mul_comm (s i) (compl p s h σ j)]
    have h2 := sum_le_sum h1
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_mul] at h2
    have h3 : ∑ i ∈ H, ∑ k ∈ univ.filter (fun k => σ k = i ∧ k < j), p k ≤
        ∑ k ∈ univ.filter (fun k => k < j), p k := by
      calc ∑ i ∈ H, ∑ k ∈ univ.filter (fun k => σ k = i ∧ k < j), p k
          ≤ ∑ i, ∑ k ∈ univ.filter (fun k => σ k = i ∧ k < j), p k :=
            sum_le_sum_of_subset_of_nonneg (subset_univ _)
              (fun i _ _ => sum_nonneg (fun k _ => hp0 k))
        _ = ∑ k ∈ univ.filter (fun k => k < j), p k := by
            simp_rw [sum_filter]
            rw [sum_comm]
            refine sum_congr rfl (fun k _ => ?_)
            by_cases hk : k < j <;> simp [hk]
    linarith
  have hcard : (H.card : ℝ) ≤ h := by
    have : H.card ≤ h := by
      calc H.card ≤ (Finset.range h).card := by
            refine card_le_card_of_injOn (fun i => (i : ℕ)) ?_ ?_
            · intro i hi
              simp only [H, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hi
              simpa using hi
            · intro a _ b _ hab; exact Fin.ext hab
        _ = h := card_range h
    exact_mod_cast this
  unfold totalCT
  rw [mul_sum]
  calc ∑ j, (∑ i ∈ H, s i) * compl p s h σ j
      ≤ ∑ j, ((h : ℝ) * p j + ∑ k ∈ univ.filter (fun k => k < j), p k) := by
        refine sum_le_sum (fun j _ => (hjob j).trans ?_)
        nlinarith [hp0 j]
    _ = ∑ j : Fin n, ((n : ℝ) - 1 - (j : ℕ) + h) * p j := by
        rw [sum_add_distrib]
        have hswap : ∑ j : Fin n, ∑ k ∈ univ.filter (fun k => k < j), p k =
            ∑ k : Fin n, ((n : ℝ) - 1 - (k : ℕ)) * p k := by
          simp_rw [sum_filter]
          rw [sum_comm]
          refine sum_congr rfl (fun k _ => ?_)
          rw [← sum_filter, sum_const, nsmul_eq_mul]
          congr 1
          have : (univ.filter (fun j : Fin n => k < j)) = Finset.Ioi k := by
            ext j; simp
          rw [this, Fin.card_Ioi]
          have := k.isLt
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
          push_cast; ring
        rw [hswap, ← sum_add_distrib]
        refine sum_congr rfl (fun j _ => ?_)
        ring

end Zhang2026SptLpt



set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open Zhang2026SptLpt in
theorem solution {n m : ℕ} (s : Fin m → ℝ) (h : ℕ) (hs : ∀ i, 0 < s i) (p : Fin n → ℝ)
    (hp : ∀ j, 0 < p j) (hpm : Monotone p) (σ : Fin n → Fin m) (hσ : IsNE p s h σ) :
    (∑ i ∈ univ.filter (fun i : Fin m => (i : ℕ) < h), s i) * totalCT p s h σ ≤
      ∑ j : Fin n, ((n : ℝ) - 1 - (j : ℕ) + h) * p j := by
  apply Zhang2026SptLpt.lemma6_sum_arch <;> assumption
