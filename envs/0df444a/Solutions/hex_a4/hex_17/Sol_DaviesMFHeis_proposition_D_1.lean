-- Prove2me | solution 1 for DaviesMFHeis.proposition_D_1
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-10T20:39:25.784536+00:00
-- url     : https://prove2.me/submissions/20b911fc-fac3-4fc7-96b2-9e95432c4d52

/- Adapted from the Apache-2.0 Formal Papers formalization of arXiv:2607.21798v1. -/
import Definitions.hex_83.hex_65.Def_DaviesMFHeis_Model

namespace Papers.arxiv_2607_21798
open Finset

private theorem sum_consecutive_pairs {N : ℕ} (f : Fin (N + 1) → Fin (N + 1) → ℝ) :
    (∑ u, ∑ v, if v.val = u.val + 1 then f u v else 0) =
      ∑ i : Fin N, f i.castSucc i.succ := by
  rw [Fin.sum_univ_castSucc]
  have hz : (∑ v : Fin (N + 1), if v.val = (Fin.last N).val + 1 then f (Fin.last N) v else 0) = 0 :=
    sum_eq_zero fun v _ ↦ if_neg (by have := v.isLt; simp only [Fin.val_last]; omega)
  rw [hz, add_zero]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sum_eq_single i.succ]
  · simp
  · intro j _ hj
    exact if_neg (fun h ↦ hj (Fin.ext h))
  · simp

/-- Splitting an ordered-pair sum supported on the adjacent edges into the two orientations. -/
theorem path_sum_adjacent {N : ℕ} (T : Fin (N + 1) → Fin (N + 1) → ℝ)
    (hT : ∀ u v, u.val ≠ v.val + 1 → v.val ≠ u.val + 1 → T u v = 0) :
    (∑ u, ∑ v, T u v) = (∑ i : Fin N, T i.castSucc i.succ) + ∑ i : Fin N, T i.succ i.castSucc := by
  have hsplit (u v : Fin (N + 1)) : T u v =
      (if v.val = u.val + 1 then T u v else 0) + (if u.val = v.val + 1 then T u v else 0) := by
    by_cases h₁ : v.val = u.val + 1
    · have h₂ : u.val ≠ v.val + 1 := by omega
      rw [if_neg h₂, if_pos h₁, add_zero]
    by_cases h₂ : u.val = v.val + 1
    · rw [if_neg h₁, if_pos h₂, zero_add]
    simp only [if_neg h₁, if_neg h₂, add_zero, hT u v h₂ h₁]
  trans ∑ u, ∑ v, ((if v.val = u.val + 1 then T u v else 0) +
    (if u.val = v.val + 1 then T u v else 0))
  · exact sum_congr rfl fun u _ ↦ sum_congr rfl fun v _ ↦ hsplit u v
  simp only [sum_add_distrib]
  rw [sum_consecutive_pairs, Finset.sum_comm (f := fun u v : Fin (N + 1) ↦
    if u.val = v.val + 1 then T u v else 0), sum_consecutive_pairs]

private def edgeIndicator {N : ℕ} (i : Fin N) (x : Fin (N + 1)) : ℝ :=
  if i.castSucc < x then 1 else 0

private theorem path_telescope {N : ℕ} (g : Fin (N + 1) → ℝ) (x : Fin (N + 1)) :
    ∑ i, edgeIndicator i x * (g i.succ - g i.castSucc) = g x - g 0 := by
  induction x using Fin.induction with
  | zero => simp [edgeIndicator]
  | succ i ih =>
    have hstep (j : Fin N) : edgeIndicator j i.succ = edgeIndicator j i.castSucc +
        if j = i then 1 else 0 := by
      simp only [edgeIndicator, Fin.castSucc_lt_succ_iff, Fin.castSucc_lt_castSucc_iff]
      rcases lt_trichotomy j i with h | rfl | h
      · simp [h, h.le, h.ne]
      · simp
      · simp [h.not_ge, h.not_gt, h.ne']
    simp_rw [hstep, add_mul, sum_add_distrib]
    rw [ih]
    simp [ite_mul]

private theorem path_partition {N : ℕ} (p : Fin (N + 1) → ℝ) (i : Fin N) :
    (∑ u ∈ Iic i.castSucc, p u) + (∑ u ∈ Ici i.succ, p u) = ∑ u, p u := by
  rw [← sum_union]
  · congr 1
    ext u
    simp only [mem_union, mem_Iic, mem_Ici, mem_univ, iff_true]
    change u.val ≤ i.val ∨ i.val + 1 ≤ u.val
    omega
  · apply disjoint_left.mpr
    intro u hl hr
    have h₁ := mem_Iic.mp hl
    have h₂ := mem_Ici.mp hr
    exact (not_le_of_gt Fin.castSucc_lt_succ) (h₂.trans h₁)

private theorem path_median {N : ℕ} {p : Fin (N + 1) → ℝ} (hp : ∀ u, 0 ≤ p u)
    (hnorm : ∑ u, p u = 1) :
    ∃ m : Fin (N + 1), ∀ i : Fin N,
      (i.castSucc < m →
        ∑ u ∈ Iic i.castSucc, p u ≤ ∑ u ∈ Ici i.succ, p u) ∧
      (m ≤ i.castSucc →
        ∑ u ∈ Ici i.succ, p u ≤ ∑ u ∈ Iic i.castSucc, p u) := by
  classical
  let A := univ.filter fun x : Fin (N + 1) ↦ 1 / 2 ≤ ∑ u ∈ Iic x, p u
  have hlast : (Iic (Fin.last N)) = univ := by ext u; simp [Fin.le_last]
  have hA : A.Nonempty := ⟨Fin.last N, mem_filter.mpr ⟨mem_univ _, by rw [hlast, hnorm]; norm_num⟩⟩
  let m := A.min' hA
  have hm : 1 / 2 ≤ ∑ u ∈ Iic m, p u := (mem_filter.mp (A.min'_mem hA)).2
  refine ⟨m, fun i ↦ ?_⟩
  have hpart := (path_partition p i).trans hnorm
  constructor
  · intro hlt
    have hn : i.castSucc ∉ A := fun h ↦ hlt.not_ge (A.min'_le _ h)
    have hh : ∑ u ∈ Iic i.castSucc, p u < 1 / 2 :=
      lt_of_not_ge (fun h ↦ hn (mem_filter.mpr ⟨mem_univ _, h⟩))
    linarith
  · intro hle
    have hh := sum_le_sum_of_subset_of_nonneg (Iic_subset_Iic.mpr hle) (fun u _ _ ↦ hp u)
    linarith only [hh, hpart, hm]

private theorem path_anchored_sum {N : ℕ} (p g : Fin (N + 1) → ℝ) (m : Fin (N + 1)) :
    ∑ x, p x * (g x - g m) =
      ∑ i : Fin N, (∑ x, p x * (edgeIndicator i x - edgeIndicator i m)) *
        (g i.succ - g i.castSucc) := by
  calc
    _ = ∑ x, ∑ i : Fin N, p x * (edgeIndicator i x - edgeIndicator i m) *
        (g i.succ - g i.castSucc) := by
      apply sum_congr rfl
      intro x _
      simp only [mul_assoc, ← mul_sum, sub_mul, sum_sub_distrib, path_telescope]
      ring
    _ = _ := by rw [sum_comm]; simp only [sum_mul]

private theorem path_coefficient {N : ℕ} {p : Fin (N + 1) → ℝ} (hp : ∀ u, 0 ≤ p u)
    (hnorm : ∑ u, p u = 1) (m : Fin (N + 1)) (i : Fin N)
    (hm : (i.castSucc < m → ∑ u ∈ Iic i.castSucc, p u ≤ ∑ u ∈ Ici i.succ, p u) ∧
      (m ≤ i.castSucc → ∑ u ∈ Ici i.succ, p u ≤ ∑ u ∈ Iic i.castSucc, p u)) :
    |∑ x, p x * (edgeIndicator i x - edgeIndicator i m)| =
      min (∑ u ∈ Iic i.castSucc, p u) (∑ u ∈ Ici i.succ, p u) := by
  have hset : univ.filter (fun x : Fin (N + 1) ↦ i.castSucc < x) = Ici i.succ := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_Ici]
    change i.val < x.val ↔ i.val + 1 ≤ x.val
    omega
  have hright : (∑ x, p x * edgeIndicator i x) = ∑ u ∈ Ici i.succ, p u := by
    simp only [edgeIndicator, mul_ite, mul_one, mul_zero, ← sum_filter, hset]
  simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, hright, hnorm]
  have hpart := (path_partition p i).trans hnorm
  rcases lt_or_ge i.castSucc m with h | h
  · rw [edgeIndicator, if_pos h, one_mul, min_eq_left (hm.1 h)]
    have hh := sum_nonneg (s := Iic i.castSucc) (fun u _ ↦ hp u)
    rw [abs_of_nonpos (by linarith)]
    linarith
  · rw [edgeIndicator, if_neg (not_lt_of_ge h), mul_zero, sub_zero,
      abs_of_nonneg (sum_nonneg fun u _ ↦ hp u), min_eq_right (hm.2 h)]

/-- The one-dimensional Cheeger inequality in Dirichlet-form form. The edge masses
`c` are stationary currents. The weighted degree condition is the maximum total exit
rate bound, and the cut condition needs only the single-edge prefix cuts. -/
theorem path_dirichlet_cheeger {N : ℕ} (p : Fin (N + 1) → ℝ) (c : Fin N → ℝ)
    (hp : ∀ u, 0 ≤ p u) (hnorm : ∑ u, p u = 1) (hc : ∀ i, 0 ≤ c i)
    {Φ B : ℝ} (hΦ : 0 ≤ Φ) (hB : 0 ≤ B)
    (hcut : ∀ i : Fin N, Φ * min (∑ u ∈ Iic i.castSucc, p u) (∑ u ∈ Ici i.succ, p u) ≤ c i)
    (hdeg : ∀ u : Fin (N + 1),
      (∑ i : Fin N, if u = i.castSucc ∨ u = i.succ then c i else 0) ≤ B * p u)
    (f : Fin (N + 1) → ℝ) :
    Φ ^ 2 * (∑ u, p u * (f u - ∑ v, p v * f v) ^ 2) ≤
      2 * B * ∑ i : Fin N, c i * (f i.succ - f i.castSucc) ^ 2 := by
  obtain ⟨m, hm⟩ := path_median hp hnorm
  let g := fun u ↦ f u - f m
  let S := ∑ u, p u * (g u) ^ 2
  let E := ∑ i : Fin N, c i * (f i.succ - f i.castSucc) ^ 2
  let K (i : Fin N) := ∑ x, p x * (edgeIndicator i x - edgeIndicator i m)
  let d (i : Fin N) := g i.succ - g i.castSucc
  let b (i : Fin N) := g i.succ + g i.castSucc
  have hS : 0 ≤ S := sum_nonneg fun u _ ↦ mul_nonneg (hp u) (sq_nonneg _)
  have hE : 0 ≤ E := sum_nonneg fun i _ ↦ mul_nonneg (hc i) (sq_nonneg _)
  have he : (∑ i, c i * (d i) ^ 2) = E := by
    dsimp [E, d, g]
    simp only [sub_sub_sub_cancel_right]
  have hrepr : S = ∑ i, K i * (d i * b i) := by
    have h := path_anchored_sum p (fun x ↦ (g x) ^ 2) m
    have h0 : g m = 0 := sub_self _
    have hadd (i : Fin N) : g i.succ ^ 2 - g i.castSucc ^ 2 = d i * b i := by
      dsimp [d, b]
      ring
    simpa only [h0, zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, sub_zero,
      hadd, S, K] using h
  have hL : Φ * S ≤ ∑ i, c i * |d i| * |b i| := by
    rw [hrepr, mul_sum]
    apply sum_le_sum
    intro i _
    have kk := (path_coefficient hp hnorm m i (hm i))
    have hi : Φ * |K i| ≤ c i := by dsimp only [K]; rw [kk]; exact hcut i
    calc
      _ ≤ Φ * |K i * (d i * b i)| := mul_le_mul_of_nonneg_left (le_abs_self _) hΦ
      _ = (Φ * |K i|) * (|d i| * |b i|) := by rw [abs_mul, abs_mul]; ring
      _ ≤ c i * |d i| * |b i| := by
        rw [mul_assoc (c i)]
        exact mul_le_mul_of_nonneg_right hi (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have hsumB : (∑ i, c i * b i ^ 2) ≤ 2 * B * S := by
    have hpoint (i : Fin N) : b i ^ 2 ≤ 2 * ((g i.castSucc) ^ 2 + (g i.succ) ^ 2) := by
      dsimp [b]
      nlinarith only [sq_nonneg (g i.succ - g i.castSucc)]
    have hid (i : Fin N) :
        (∑ u, (if u = i.castSucc ∨ u = i.succ then c i else 0) * (g u) ^ 2) =
          c i * ((g i.castSucc) ^ 2 + (g i.succ) ^ 2) := by
      have hf (u : Fin (N + 1)) : (if u = i.castSucc ∨ u = i.succ then c i else 0) =
          (if u = i.castSucc then c i else 0) + (if u = i.succ then c i else 0) := by
        have hne : i.castSucc ≠ i.succ := ne_of_lt Fin.castSucc_lt_succ
        by_cases hl : u = i.castSucc <;> by_cases hr : u = i.succ <;> simp_all
      simp only [hf, add_mul, ite_mul, zero_mul, sum_add_distrib]
      simp [mul_add]
    calc
      _ ≤ ∑ i, 2 * (c i * ((g i.castSucc) ^ 2 + (g i.succ) ^ 2)) := by
        apply sum_le_sum
        intro i _
        linarith only [mul_le_mul_of_nonneg_left (hpoint i) (hc i)]
      _ = 2 * ∑ u, (∑ i : Fin N, if u = i.castSucc ∨ u = i.succ then c i else 0) * (g u) ^ 2 := by
        rw [← mul_sum]
        simp_rw [← hid, sum_mul]
        rw [sum_comm]
      _ ≤ 2 * ∑ u, B * p u * (g u) ^ 2 := by
        gcongr with u
        exact hdeg u
      _ = _ := by dsimp only [S]; simp only [mul_assoc, mul_sum]
  have hCS := sum_sq_le_sum_mul_sum_of_sq_le_mul (univ : Finset (Fin N))
    (r := fun i ↦ c i * |d i| * |b i|) (f := fun i ↦ c i * (d i) ^ 2)
    (g := fun i ↦ c i * (b i) ^ 2) (fun i _ ↦ mul_nonneg (hc i) (sq_nonneg _))
    (fun i _ ↦ mul_nonneg (hc i) (sq_nonneg _)) (by
      intro i _
      apply le_of_eq
      rw [mul_pow, mul_pow, sq_abs, sq_abs]
      ring)
  rw [he] at hCS
  have hfin : Φ ^ 2 * S ≤ 2 * B * E := by
    rcases hS.eq_or_lt with hz | hz
    · rw [← hz, mul_zero]
      positivity
    apply le_of_mul_le_mul_right _ hz
    calc
      _ = (Φ * S) ^ 2 := by ring
      _ ≤ _ := pow_le_pow_left₀ (mul_nonneg hΦ hS) hL 2
      _ ≤ _ := hCS
      _ ≤ _ := mul_le_mul_of_nonneg_left hsumB hE
      _ = _ := by ring
  have hvar : (∑ u, p u * (f u - ∑ v, p v * f v) ^ 2) ≤ S := by
    let μ := ∑ v, p v * f v
    have hh (a : ℝ) : ∑ u, p u * (f u - a) ^ 2 =
        (∑ u, p u * (f u) ^ 2) - 2 * a * μ + a ^ 2 := by
      have heq (u) : p u * (f u - a) ^ 2 =
          p u * (f u) ^ 2 - (2 * a) * (p u * f u) + a ^ 2 * p u := by ring
      simp only [heq, sum_add_distrib, sum_sub_distrib, ← mul_sum, hnorm, mul_one, μ]
    change (∑ u, p u * (f u - μ) ^ 2) ≤ ∑ u, p u * (f u - f m) ^ 2
    rw [hh, hh]
    nlinarith only [sq_nonneg (μ - f m)]
  exact (mul_le_mul_of_nonneg_left hvar (sq_nonneg Φ)).trans hfin

variable {N : ℕ}

/-- The row-sum infinity norm in Proposition D.1. -/
noncomputable def pathGeneratorNorm (L : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) : ℝ :=
  univ.sup' univ_nonempty fun u ↦ ∑ v, |L u v|

/-- The minimum of the prefix-cut stationary current divided by the smaller cut mass.
The matrix uses the column-source convention, and the path has at least one edge. -/
noncomputable def pathPrefixConductance [NeZero N]
    (L : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (p : Fin (N + 1) → ℝ) : ℝ :=
  univ.inf' univ_nonempty fun i : Fin N ↦
    p i.castSucc * L i.succ i.castSucc /
      min (∑ u ∈ Iic i.castSucc, p u) (∑ u ∈ Ici i.succ, p u)

private theorem path_energy_eq {L : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {p : Fin (N + 1) → ℝ} (hcol : ∀ u, ∑ v, L v u = 0)
    (hband : ∀ u v, u ≠ v → u.val ≠ v.val + 1 → v.val ≠ u.val + 1 → L v u = 0)
    (hrev : ∀ u v, p u * L v u = p v * L u v) (f : Fin (N + 1) → ℝ) :
    (∑ i : Fin N, (p i.castSucc * L i.succ i.castSucc) * (f i.succ - f i.castSucc) ^ 2) =
      -(∑ u, p u * f u * ∑ v, L v u * f v) := by
  have hinc (u) : (∑ v, L v u * f v) = ∑ v, L v u * (f v - f u) := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hcol, zero_mul, sub_zero]
  simp_rw [hinc, mul_sum]
  let T (u v) := p u * f u * (L v u * (f v - f u))
  have hed := path_sum_adjacent T (by
    intro u v h₁ h₂
    by_cases he : u = v
    · simp [T, he]
    · simp [T, hband u v he h₁ h₂])
  change _ = -(∑ u, ∑ v, T u v)
  rw [hed, ← sum_add_distrib, ← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  dsimp [T]
  linear_combination f i.succ * (f i.succ - f i.castSucc) * hrev i.castSucc i.succ

private theorem path_degree_eq {L : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {p : Fin (N + 1) → ℝ} (hcol : ∀ u, ∑ v, L v u = 0)
    (hband : ∀ u v, u ≠ v → u.val ≠ v.val + 1 → v.val ≠ u.val + 1 → L v u = 0)
    (hrev : ∀ u v, p u * L v u = p v * L u v) (u : Fin (N + 1)) :
    (∑ i : Fin N, if u = i.castSucc ∨ u = i.succ then p i.castSucc * L i.succ i.castSucc else 0) =
      p u * (-L u u) := by
  let T (a b) := if u = a ∧ a ≠ b then p a * L b a else 0
  have hedge := path_sum_adjacent T (by
    intro a b h₁ h₂
    by_cases e : a = b
    · simp [T, e]
    · simp [T, hband a b e h₁ h₂])
  have hrow (a) : (∑ b, T a b) = (if u = a then p a * (-L a a) else 0) := by
    by_cases h : u = a
    · have hsplit (b) : L b a = (if a ≠ b then L b a else 0) + (if a = b then L b a else 0) := by
        by_cases e : a = b <;> simp [e]
      have hsum := sum_congr (s₁ := univ) rfl (fun b _ ↦ hsplit b)
      simp only [sum_add_distrib, hcol, sum_ite_eq, mem_univ, ite_true] at hsum
      have hneg : (∑ b, if a ≠ b then L b a else 0) = -L a a := by linarith only [hsum]
      rw [← hneg, mul_sum]
      simp [T, h, mul_ite]
    · simp [T, h]
  simp only [hrow, sum_ite_eq, mem_univ, ite_true] at hedge
  rw [← sum_add_distrib] at hedge
  rw [hedge]
  apply sum_congr rfl
  intro i _
  have hlr : i.castSucc ≠ i.succ := ne_of_lt Fin.castSucc_lt_succ
  simp only [T, hrev i.succ i.castSucc]
  by_cases he : u = i.castSucc <;> by_cases he' : u = i.succ <;> simp_all

/-- Weighted Poincaré inequality for arbitrary real observables. -/
theorem pathGenerator_poincare [NeZero N] (L : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (p : Fin (N + 1) → ℝ) (hp : ∀ u, 0 < p u) (hnorm : ∑ u, p u = 1)
    (hcol : ∀ u, ∑ v, L v u = 0) (hoff : ∀ u v, u ≠ v → 0 ≤ L v u)
    (hband : ∀ u v, u ≠ v → u.val ≠ v.val + 1 → v.val ≠ u.val + 1 → L v u = 0)
    (hrev : ∀ u v, p u * L v u = p v * L u v) (f : Fin (N + 1) → ℝ) :
    pathPrefixConductance L p ^ 2 * (∑ u, p u * (f u - ∑ v, p v * f v) ^ 2) ≤
      2 * pathGeneratorNorm L * (-(∑ u, p u * f u * ∑ v, L v u * f v)) := by
  let c (i : Fin N) := p i.castSucc * L i.succ i.castSucc
  let t (i : Fin N) := min (∑ u ∈ Iic i.castSucc, p u) (∑ u ∈ Ici i.succ, p u)
  let Φ := pathPrefixConductance L p
  let B := pathGeneratorNorm L
  have hc (i : Fin N) : 0 ≤ c i := mul_nonneg (hp _).le (hoff _ _ (ne_of_lt Fin.castSucc_lt_succ))
  have ht (i : Fin N) : 0 < t i := lt_min
    (sum_pos (fun u _ ↦ hp u) ⟨i.castSucc, mem_Iic.mpr le_rfl⟩)
    (sum_pos (fun u _ ↦ hp u) ⟨i.succ, mem_Ici.mpr le_rfl⟩)
  have hΦ : 0 ≤ Φ := le_inf' _ _ (fun i _ ↦ div_nonneg (hc i) (ht i).le)
  have hcut (i) : Φ * t i ≤ c i := (le_div_iff₀ (ht i)).mp
    (inf'_le (fun j : Fin N ↦ c j / t j) (mem_univ i))
  have hnormB (u) : -L u u ≤ B := calc
    _ ≤ |L u u| := neg_le_abs _
    _ ≤ ∑ v, |L u v| := single_le_sum (fun v _ ↦ abs_nonneg (L u v)) (mem_univ u)
    _ ≤ _ := le_sup' (fun x ↦ ∑ v, |L x v|) (mem_univ u)
  have hB : 0 ≤ B := (sum_nonneg (s := univ) (fun v _ ↦ abs_nonneg (L 0 v))).trans
    (le_sup' (fun x ↦ ∑ v, |L x v|) (mem_univ 0))
  have hCheeg := path_dirichlet_cheeger p c (fun u ↦ (hp u).le) hnorm hc hΦ hB hcut
    (fun u ↦ (path_degree_eq hcol hband hrev u).le.trans
      ((mul_le_mul_of_nonneg_left (hnormB u) (hp u).le).trans_eq (mul_comm ..))) f
  have henergy := path_energy_eq hcol hband hrev f
  rw [← henergy]
  exact hCheeg

/-- The path estimate applies to the real part of every nonzero complex
eigenvalue. The mixed imaginary terms cancel between the two real observables. -/
theorem pathGenerator_complex_bound {N : ℕ} [NeZero N]
    (L : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (p : Fin (N + 1) → ℝ) (hp : ∀ u, 0 < p u) (hnorm : ∑ u, p u = 1)
    (hcol : ∀ u, ∑ v, L v u = 0) (hoff : ∀ u v, u ≠ v → 0 ≤ L v u)
    (hband : ∀ u v, u ≠ v → u.val ≠ v.val + 1 → v.val ≠ u.val + 1 → L v u = 0)
    (hrev : ∀ u v, p u * L v u = p v * L u v)
    (μ : ℂ) (hμ : μ ≠ 0) (x : Fin (N + 1) → ℂ) (hx : x ≠ 0)
    (he : ∀ u, ∑ v, (L u v : ℂ) * x v = μ * x u) :
    pathPrefixConductance L p ^ 2 / (2 * pathGeneratorNorm L) ≤ -μ.re := by
  classical
  let f (u) := x u / (p u : ℂ)
  have hpf (u) : (p u : ℂ) * f u = x u := mul_div_cancel₀ _ (by exact_mod_cast (hp u).ne')
  have hzero : ∑ u, x u = 0 := by
    apply (mul_eq_zero.mp _).resolve_left hμ
    rw [mul_sum]
    simp_rw [← he, sum_comm (f := fun u v ↦ (L u v : ℂ) * x v), ← sum_mul,
      ← Complex.ofReal_sum, hcol, Complex.ofReal_zero, zero_mul, sum_const_zero]
  have center := hzero
  simp_rw [← hpf] at center
  have hR := congrArg Complex.re center
  have hI := congrArg Complex.im center
  simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.zero_re] at hR
  simp only [Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero, Complex.zero_im] at hI
  have back (u) : ∑ v, (L v u : ℂ) * f v = μ * f u := by
    have ht (v) : (L u v : ℂ) * x v = (p u : ℂ) * ((L v u : ℂ) * f v) := by
      rw [← hpf v, ← mul_assoc, ← mul_assoc, mul_comm (L u v : ℂ), ← Complex.ofReal_mul,
        ← hrev u v, Complex.ofReal_mul]
    have h := he u
    simp only [ht, ← mul_sum] at h
    rw [← hpf u, mul_left_comm] at h
    exact mul_left_cancel₀ (by exact_mod_cast (hp u).ne') h
  have br (u) := congrArg Complex.re (back u)
  have bi (u) := congrArg Complex.im (back u)
  simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] at br
  simp only [Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero] at bi
  let Q := fun (g : Fin (N+1) → ℝ) ↦ ∑ u, p u * g u ^ 2
  have obs := pathGenerator_poincare L p hp hnorm hcol hoff hband hrev
  have r := obs (fun u ↦ (f u).re)
  have i := obs (fun u ↦ (f u).im)
  simp only [hR, sub_zero, br] at r
  simp only [hI, sub_zero, bi] at i
  have energy :
      -(∑ u, p u * (f u).re * (μ.re * (f u).re - μ.im * (f u).im)) +
      -(∑ u, p u * (f u).im * (μ.re * (f u).im + μ.im * (f u).re)) =
      -μ.re * (Q (fun u ↦ (f u).re) + Q (fun u ↦ (f u).im)) := by
    simp only [Q, ← sum_neg_distrib, mul_add, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ ↦ by ring
  have bound := add_le_add r i
  rw [← mul_add, ← mul_add, energy, ← mul_assoc] at bound
  obtain ⟨u, hu⟩ := Function.ne_iff.mp hx
  have hfu : f u ≠ 0 := div_ne_zero hu (by exact_mod_cast (hp u).ne')
  have hq : 0 < Q (fun v ↦ (f v).re) + Q (fun v ↦ (f v).im) := by
    simp only [Q, ← sum_add_distrib, ← mul_add]
    apply sum_pos' (fun v _ ↦ mul_nonneg (hp v).le (add_nonneg (sq_nonneg _) (sq_nonneg _)))
    refine ⟨u, mem_univ _, mul_pos (hp u) ?_⟩
    simpa only [pow_two, Complex.normSq_apply] using Complex.normSq_pos.mpr hfu
  have hB : 0 < pathGeneratorNorm L := by
    by_contra! h
    have hz (a b) : L a b = 0 := by
      apply abs_nonpos_iff.mp
      exact (single_le_sum (fun j _ ↦ abs_nonneg (L a j)) (mem_univ b)).trans
        ((le_sup' (fun z ↦ ∑ j, |L z j|) (mem_univ a)).trans h)
    have hc := he u
    simp only [hz, Complex.ofReal_zero, zero_mul, sum_const_zero] at hc
    exact (mul_ne_zero hμ hu) hc.symm
  exact (div_le_iff₀ (mul_pos two_pos hB)).mpr
    ((le_of_mul_le_mul_right bound hq).trans_eq (mul_comm ..))

end Papers.arxiv_2607_21798

open Matrix MFHeisGibbs Set DaviesMFHeis

theorem solution (N : ℕ) (hN : 1 ≤ N) (p : Fin (N + 1) → ℝ) (hp : ∀ i, 0 < p i)
    (hp1 : ∑ i, p i = 1) (L : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (hoff : ∀ i j, i ≠ j → 0 ≤ L i j) (hcol : ∀ j, ∑ i, L i j = 0)
    (hbd : ∀ i j : Fin (N + 1), 1 < |(i : ℤ) - (j : ℤ)| → L i j = 0)
    (hrev : ∀ i j, p j * L i j = p i * L j i) :
    let mass : ℕ → ℕ → ℝ := fun a b =>
      ∑ i : Fin (N + 1), if a ≤ (i : ℕ) ∧ (i : ℕ) ≤ b then p i else 0
    let Φ : ℝ := ⨅ m : Fin N,
      p m.castSucc * L m.succ m.castSucc / min (mass 0 m) (mass (m + 1) N)
    let normL : ℝ := ⨆ i, ∑ j, |L i j|
    ((Φ ^ 2 / (2 * normL) : ℝ) : EReal) ≤ matGap (L.map (fun r : ℝ => (r : ℂ))) := by
  classical
  have : NeZero N := ⟨by omega⟩
  dsimp only
  have lower (m : Fin N) : (∑ i : Fin (N+1), if 0 ≤ (i : ℕ) ∧ (i : ℕ) ≤ m then p i else 0) =
      ∑ i ∈ Finset.Iic m.castSucc, p i := by
    rw [← Finset.sum_filter]
    congr 1
    ext i
    simp [Fin.le_def]
  have upper (m : Fin N) : (∑ i : Fin (N+1), if (m : ℕ) + 1 ≤ (i : ℕ) ∧ (i : ℕ) ≤ N then p i else 0) =
      ∑ i ∈ Finset.Ici m.succ, p i := by
    have hlast (i : Fin (N+1)) : (i : ℕ) ≤ N := by omega
    rw [← Finset.sum_filter]
    congr 1
    ext i
    simp [hlast, Fin.le_def]
  simp_rw [lower, upper]
  rw [← Finset.inf'_univ_eq_ciInf, ← Finset.sup'_univ_eq_ciSup]
  unfold matGap gap gapOn
  apply le_sInf
  rintro _ ⟨μ, ⟨⟨x, _, hx, he⟩, hμ⟩, rfl⟩
  apply EReal.coe_le_coe_iff.mpr
  refine Papers.arxiv_2607_21798.pathGenerator_complex_bound L p hp hp1 hcol
    (fun u v h => hoff v u h.symm) ?_ (fun u v => hrev v u) μ hμ x hx ?_
  · intro u v huv h₁ h₂
    apply hbd
    have hvu : u.val ≠ v.val := fun h => huv (Fin.ext h)
    rw [lt_abs]
    omega
  · intro u
    exact congrFun he u
