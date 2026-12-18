-- Prove2me | solution 1 for OrderTrotter.lemma_7
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:59:56.728415+00:00
-- url     : https://prove2.me/submissions/8f3dddee-a63b-4bce-949c-35884dcd0d7d

import Mathlib
import Definitions.hex_0a.hex_22.Def_OrderTrotter_Digraph

set_option autoImplicit false

open Filter Topology

open OrderTrotter

namespace L7Aux

open Classical

variable {V E : Type*}

/-- Walk step with an explicit index equation. -/
lemma walk_step (src tgt : E → V) {N : ℕ} {e : Fin N → E} (he : IsWalk src tgt e)
    (a b : ℕ) (ha : a < N) (hb : b < N) (hab : b = a + 1) :
    tgt (e ⟨a, ha⟩) = src (e ⟨b, hb⟩) := by
  subst hab
  exact he a hb

lemma fin_congr {N : ℕ} (e : Fin N → E) (a b : ℕ) (ha : a < N) (hb : b < N) (hab : a = b) :
    e ⟨a, ha⟩ = e ⟨b, hb⟩ := by
  subst hab
  rfl

/-- The segment `e_i, …, e_{j-1}`. -/
def seg {N : ℕ} (e : Fin N → E) (i j : ℕ) (hj : j ≤ N) : Fin (j - i) → E :=
  fun k => e ⟨i + k, by have := k.isLt; omega⟩

/-- The walk `e` with the segment `e_i, …, e_{j-1}` removed. -/
def exc {N : ℕ} (e : Fin N → E) (i j : ℕ) (hij : i ≤ j) (hj : j ≤ N) : Fin (N - (j - i)) → E :=
  fun k => if h : (k : ℕ) < i then e ⟨k, by omega⟩ else e ⟨k + (j - i), by have := k.isLt; omega⟩

lemma fin_sum_eq (M : ℕ) (g : Fin M → ℝ) (F : ℕ → ℝ) (h : ∀ k : Fin M, g k = F k) :
    ∑ k, g k = ∑ k ∈ Finset.range M, F k := by
  rw [← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl (fun k _ => h k)

/-- The weight of a walk splits as the weight of a segment plus the weight of the rest. -/
lemma sum_split (w : E → ℝ) {N : ℕ} (e : Fin N → E) (i j : ℕ) (hij : i ≤ j) (hj : j ≤ N) :
    ∑ k, w (e k) = ∑ k, w (seg e i j hj k) + ∑ k, w (exc e i j hij hj k) := by
  set F : ℕ → ℝ := fun k => if h : k < N then w (e ⟨k, h⟩) else 0 with hF
  have h1 : ∑ k, w (e k) = ∑ k ∈ Finset.range N, F k :=
    fin_sum_eq N _ F (fun k => by simp [hF, k.isLt])
  have h2 : ∑ k, w (seg e i j hj k) = ∑ k ∈ Finset.range (j - i), F (i + k) :=
    fin_sum_eq (j - i) _ (fun k => F (i + k)) (fun k => by
      have := k.isLt
      simp only [hF, seg]
      rw [dif_pos (by omega)])
  have h3 : ∑ k, w (exc e i j hij hj k) =
      ∑ k ∈ Finset.range (N - (j - i)), (if k < i then F k else F (k + (j - i))) :=
    fin_sum_eq (N - (j - i)) _ _ (fun k => by
      have := k.isLt
      simp only [hF, exc]
      by_cases hk : (k : ℕ) < i
      · rw [dif_pos hk, if_pos hk, dif_pos (by omega)]
      · rw [dif_neg hk, if_neg hk, dif_pos (by omega)])
  rw [h1, h2, h3]
  have hA : ∑ k ∈ Finset.range (N - (j - i)), (if k < i then F k else F (k + (j - i))) =
      ∑ k ∈ Finset.range i, F k + ∑ k ∈ Finset.Ico j N, F k := by
    rw [← Finset.sum_range_add_sum_Ico _ (show i ≤ N - (j - i) by omega)]
    congr 1
    · apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mem_range] at hk
      rw [if_pos hk]
    · rw [Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range]
      rw [show N - (j - i) - i = N - j by omega]
      apply Finset.sum_congr rfl
      intro k hk
      rw [if_neg (by omega)]
      congr 1
      omega
  have hB : ∑ k ∈ Finset.range (j - i), F (i + k) = ∑ k ∈ Finset.Ico i j, F k := by
    rw [Finset.sum_Ico_eq_sum_range]
  rw [hA, hB, ← Finset.sum_range_add_sum_Ico _ (show j ≤ N by omega),
    ← Finset.sum_range_add_sum_Ico _ (show i ≤ j by omega)]
  ring

lemma seg_closed (src tgt : E → V) {N : ℕ} (e : Fin N → E) (he : IsWalk src tgt e)
    (i j : ℕ) (hij : i < j) (hj : j < N)
    (hv : src (e ⟨i, by omega⟩) = src (e ⟨j, hj⟩)) :
    IsClosedWalk src tgt (seg e i j hj.le) := by
  refine ⟨by omega, ?_, ?_⟩
  · intro k hk
    simp only [seg]
    exact walk_step src tgt he _ _ _ _ (by omega)
  · simp only [seg]
    rw [walk_step src tgt he (i + (j - i - 1)) j (by omega) hj (by omega), ← hv]
    exact congrArg src (fin_congr e _ _ _ _ (by omega))

lemma exc_walk (src tgt : E → V) {N : ℕ} (e : Fin N → E) (he : IsWalk src tgt e)
    (i j : ℕ) (hij : i < j) (hj : j < N)
    (hv : src (e ⟨i, by omega⟩) = src (e ⟨j, hj⟩)) :
    IsWalk src tgt (exc e i j hij.le hj.le) := by
  intro k hk
  simp only [exc]
  by_cases h1 : k + 1 < i
  · rw [dif_pos (by omega), dif_pos h1]
    exact walk_step src tgt he _ _ _ _ rfl
  · by_cases h2 : k < i
    · rw [dif_pos h2, dif_neg h1]
      have hk1 : k + 1 = i := by omega
      rw [walk_step src tgt he k i (by omega) (by omega) hk1.symm, hv]
      exact congrArg src (fin_congr e _ _ _ _ (by omega))
    · rw [dif_neg h2, dif_neg h1]
      exact walk_step src tgt he _ _ _ _ (by omega)

lemma exc_closed (src tgt : E → V) {N : ℕ} (e : Fin N → E) (he : IsClosedWalk src tgt e)
    (i j : ℕ) (hij : i < j) (hj : j < N)
    (hv : src (e ⟨i, by omega⟩) = src (e ⟨j, hj⟩)) :
    IsClosedWalk src tgt (exc e i j hij.le hj.le) := by
  obtain ⟨hN, hw, hc⟩ := he
  refine ⟨by omega, exc_walk src tgt e hw i j hij hj hv, ?_⟩
  simp only [exc]
  rw [dif_neg (by omega)]
  have hlast : tgt (e ⟨N - (j - i) - 1 + (j - i), by omega⟩) = tgt (e ⟨N - 1, by omega⟩) :=
    congrArg tgt (fin_congr e _ _ _ _ (by omega))
  rw [hlast, hc]
  by_cases hi : 0 < i
  · rw [dif_pos hi]
  · rw [dif_neg hi]
    have hi0 : i = 0 := by omega
    have : src (e ⟨0, hN⟩) = src (e ⟨i, by omega⟩) := congrArg src (fin_congr e _ _ _ _ hi0.symm)
    rw [this, hv]
    exact congrArg src (fin_congr e _ _ _ _ (by omega))

/-- Pigeonhole: a walk with more edges than vertices revisits a starting vertex. -/
lemma exists_repeat [Fintype V] (src : E → V) {N : ℕ} (e : Fin N → E) (hN : Fintype.card V < N) :
    ∃ i j : ℕ, ∃ (hij : i < j) (hj : j < N), src (e ⟨i, by omega⟩) = src (e ⟨j, hj⟩) := by
  obtain ⟨x, y, hxy, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin N => src (e k))
    (by simpa using hN)
  rcases lt_or_gt_of_ne (Fin.val_injective.ne hxy) with h | h
  · exact ⟨x, y, h, y.isLt, by simpa using hf⟩
  · exact ⟨y, x, h, x.isLt, by simpa using hf.symm⟩

section Main

variable [Fintype V] [Fintype E] (src tgt : E → V) (w : E → ℝ)

/-- Every closed walk contains a closed walk with at most `card V` edges. -/
lemma short_closed : ∀ (N : ℕ) (e : Fin N → E), IsClosedWalk src tgt e →
    ∃ (M : ℕ) (f : Fin M → E), M ≤ Fintype.card V ∧ IsClosedWalk src tgt f := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro e he
    by_cases hN : N ≤ Fintype.card V
    · exact ⟨N, e, hN, he⟩
    · push Not at hN
      obtain ⟨i, j, hij, hj, hv⟩ := exists_repeat src e hN
      exact ih (j - i) (by omega) _ (seg_closed src tgt e he.2.1 i j hij hj hv)

/-- Closed walks with at most `card V` edges, as a finite type. -/
abbrev Short (V E : Type*) [Fintype V] := Σ M : Fin (Fintype.card V + 1), (Fin M → E)

/-- The (finite) set of mean weights of short closed walks. -/
noncomputable def shortMeans : Finset ℝ :=
  ((Finset.univ : Finset (Short V E)).filter (fun t => IsClosedWalk src tgt t.2)).image
    (fun t => walkMean w t.2)

lemma mem_shortMeans {M : ℕ} (hM : M ≤ Fintype.card V) (f : Fin M → E)
    (hf : IsClosedWalk src tgt f) : walkMean w f ∈ shortMeans src tgt w := by
  unfold shortMeans
  rw [Finset.mem_image]
  exact ⟨⟨⟨M, by omega⟩, f⟩, by simp [hf], rfl⟩

lemma shortMeans_nonempty (hcyc : ∃ (N : ℕ) (e : Fin N → E), IsClosedWalk src tgt e) :
    (shortMeans src tgt w).Nonempty := by
  obtain ⟨N, e, he⟩ := hcyc
  obtain ⟨M, f, hM, hf⟩ := short_closed src tgt N e he
  exact ⟨_, mem_shortMeans src tgt w hM f hf⟩

/-- Every closed walk has total weight at least `N · m₀`, `m₀` the least short-cycle mean. -/
lemma closed_bound (hne : (shortMeans src tgt w).Nonempty) :
    ∀ (N : ℕ) (e : Fin N → E), IsClosedWalk src tgt e →
      (N : ℝ) * (shortMeans src tgt w).min' hne ≤ ∑ k, w (e k) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro e he
    by_cases hN : N ≤ Fintype.card V
    · have hmem := mem_shortMeans src tgt w hN e he
      have hle := Finset.min'_le _ _ hmem
      have hNpos : (0 : ℝ) < N := by exact_mod_cast he.1
      unfold walkMean at hle
      rw [le_div_iff₀ hNpos] at hle
      linarith
    · push Not at hN
      obtain ⟨i, j, hij, hj, hv⟩ := exists_repeat src e hN
      have h1 := ih (j - i) (by omega) _ (seg_closed src tgt e he.2.1 i j hij hj hv)
      have h2 := ih (N - (j - i)) (by omega) _ (exc_closed src tgt e he i j hij hj hv)
      rw [sum_split w e i j hij.le hj.le]
      have hc : ((j - i : ℕ) : ℝ) + ((N - (j - i) : ℕ) : ℝ) = N := by
        rw [← Nat.cast_add]
        congr 1
        omega
      have hc' : ((j - i : ℕ) : ℝ) * (shortMeans src tgt w).min' hne +
          ((N - (j - i) : ℕ) : ℝ) * (shortMeans src tgt w).min' hne =
          (N : ℝ) * (shortMeans src tgt w).min' hne := by rw [← add_mul, hc]
      linarith

/-- A uniform bound on the weights. -/
noncomputable def Wb : ℝ := ∑ x, |w x|

lemma abs_le_Wb (x : E) : |w x| ≤ Wb w :=
  Finset.single_le_sum (f := fun x => |w x|) (fun _ _ => abs_nonneg _) (Finset.mem_univ x)

/-- Every walk with `N` edges has total weight at least `N · m₀ − B`. -/
lemma open_bound (hne : (shortMeans src tgt w).Nonempty) :
    ∀ (N : ℕ) (e : Fin N → E), IsWalk src tgt e →
      (N : ℝ) * (shortMeans src tgt w).min' hne -
          Fintype.card V * (Wb w + |(shortMeans src tgt w).min' hne|) ≤ ∑ k, w (e k) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro e he
    by_cases hN : N ≤ Fintype.card V
    · have hsum : -((N : ℝ) * Wb w) ≤ ∑ k, w (e k) := by
        have : ∀ k, -(Wb w) ≤ w (e k) := fun k => by
          have := abs_le_Wb w (e k)
          have := neg_abs_le (w (e k))
          linarith
        calc -((N : ℝ) * Wb w) = ∑ _k : Fin N, -(Wb w) := by simp
          _ ≤ ∑ k, w (e k) := Finset.sum_le_sum (fun k _ => this k)
      have hNle : (N : ℝ) ≤ Fintype.card V := by exact_mod_cast hN
      have hW : 0 ≤ Wb w := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
      have hm1 := le_abs_self ((shortMeans src tgt w).min' hne)
      have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      nlinarith [abs_nonneg ((shortMeans src tgt w).min' hne)]
    · push Not at hN
      obtain ⟨i, j, hij, hj, hv⟩ := exists_repeat src e hN
      have h1 := closed_bound src tgt w hne (j - i) _ (seg_closed src tgt e he i j hij hj hv)
      have h2 := ih (N - (j - i)) (by omega) _ (exc_walk src tgt e he i j hij hj hv)
      rw [sum_split w e i j hij.le hj.le]
      have hc : ((j - i : ℕ) : ℝ) + ((N - (j - i) : ℕ) : ℝ) = N := by
        rw [← Nat.cast_add]
        congr 1
        omega
      have hc' : ((j - i : ℕ) : ℝ) * (shortMeans src tgt w).min' hne +
          ((N - (j - i) : ℕ) : ℝ) * (shortMeans src tgt w).min' hne =
          (N : ℝ) * (shortMeans src tgt w).min' hne := by rw [← add_mul, hc]
      linarith

/-- Repeating a closed walk gives a walk of every length. -/
lemma repeat_walk {N₀ : ℕ} (C : Fin N₀ → E) (hN₀ : 0 < N₀) (hC : IsClosedWalk src tgt C)
    (N : ℕ) : IsWalk src tgt (repeatWalk C hN₀ N) := by
  intro i hi
  simp only [repeatWalk]
  have hm := Nat.mod_lt i hN₀
  by_cases h : i % N₀ + 1 < N₀
  · have : (i + 1) % N₀ = i % N₀ + 1 := by
      rw [Nat.add_mod, Nat.one_mod_eq_one.mpr (by omega), Nat.mod_eq_of_lt h]
    exact walk_step src tgt hC.2.1 _ _ _ _ this
  · have h1 : i % N₀ = N₀ - 1 := by omega
    have h2 : (i + 1) % N₀ = 0 := by
      have hd := Nat.div_add_mod i N₀
      rw [h1] at hd
      have : i + 1 = N₀ * (i / N₀ + 1) := by
        rw [Nat.mul_add, Nat.mul_one]
        generalize N₀ * (i / N₀) = t at hd ⊢
        omega
      rw [this, Nat.mul_mod_right]
    rw [congrArg tgt (fin_congr C _ _ _ (by omega) h1), hC.2.2]
    exact congrArg src (fin_congr C _ _ _ _ h2.symm)

/-- The weight of the first `N` edges of `C, C, C, …`. -/
lemma repeat_sum {N₀ : ℕ} (C : Fin N₀ → E) (hN₀ : 0 < N₀) (N : ℕ) :
    |∑ k, w (repeatWalk C hN₀ N k) - (N : ℝ) / N₀ * ∑ k, w (C k)| ≤
      2 * N₀ * Wb w := by
  set g : ℕ → ℝ := fun k => if h : k < N₀ then w (C ⟨k, h⟩) else 0 with hg
  have hrep : ∑ k, w (repeatWalk C hN₀ N k) = ∑ k ∈ Finset.range N, g (k % N₀) :=
    fin_sum_eq N _ _ (fun k => by
      simp only [repeatWalk, hg]
      rw [dif_pos (Nat.mod_lt _ hN₀)])
  have hC : ∑ k, w (C k) = ∑ k ∈ Finset.range N₀, g k :=
    fin_sum_eq N₀ _ _ (fun k => by simp only [hg]; rw [dif_pos k.isLt])
  have hper : ∀ q : ℕ, ∑ k ∈ Finset.range (q * N₀), g (k % N₀) = q * ∑ k ∈ Finset.range N₀, g k := by
    intro q
    induction q with
    | zero => simp
    | succ q ihq =>
      rw [show (q + 1) * N₀ = q * N₀ + N₀ by ring, Finset.sum_range_add, ihq]
      have : ∑ k ∈ Finset.range N₀, g ((q * N₀ + k) % N₀) = ∑ k ∈ Finset.range N₀, g k := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [Finset.mem_range] at hk
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
      rw [this]
      push_cast
      ring
  have hgb : ∀ k, |g k| ≤ Wb w := fun k => by
    simp only [hg]
    split_ifs
    · exact abs_le_Wb w _
    · simp only [abs_zero]
      exact Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hpart : ∀ r : ℕ, |∑ k ∈ Finset.range r, g k| ≤ r * Wb w := fun r => by
    calc |∑ k ∈ Finset.range r, g k| ≤ ∑ k ∈ Finset.range r, |g k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.range r, Wb w := Finset.sum_le_sum (fun k _ => hgb k)
      _ = r * Wb w := by simp
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < N₀ ∧ N = q * N₀ + r :=
    ⟨N / N₀, N % N₀, Nat.mod_lt _ hN₀, by rw [Nat.mul_comm]; exact (Nat.div_add_mod N N₀).symm⟩
  rw [hrep, hC, Finset.sum_range_add, hper]
  have hshift : ∑ k ∈ Finset.range r, g ((q * N₀ + k) % N₀) = ∑ k ∈ Finset.range r, g k := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  rw [hshift]
  have hN0 : (0 : ℝ) < N₀ := by exact_mod_cast hN₀
  have hS := hpart N₀
  have hR := hpart r
  have hrle : (r : ℝ) ≤ N₀ := by exact_mod_cast hr.le
  have hW : 0 ≤ Wb w := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have key : (q : ℝ) * ∑ k ∈ Finset.range N₀, g k + ∑ k ∈ Finset.range r, g k -
      ((q * N₀ + r : ℕ) : ℝ) / N₀ * ∑ k ∈ Finset.range N₀, g k =
      ∑ k ∈ Finset.range r, g k - (r : ℝ) / N₀ * ∑ k ∈ Finset.range N₀, g k := by
    push_cast
    field_simp
    ring
  rw [key]
  have h3 : |(r : ℝ) / N₀ * ∑ k ∈ Finset.range N₀, g k| ≤ N₀ * Wb w := by
    rw [abs_mul, abs_div, abs_of_nonneg (Nat.cast_nonneg r), abs_of_pos hN0]
    calc (r : ℝ) / N₀ * |∑ k ∈ Finset.range N₀, g k| ≤ 1 * (N₀ * Wb w) := by
          apply mul_le_mul _ hS (abs_nonneg _) zero_le_one
          rw [div_le_one hN0]
          exact hrle
      _ = N₀ * Wb w := one_mul _
  calc |∑ k ∈ Finset.range r, g k - (r : ℝ) / N₀ * ∑ k ∈ Finset.range N₀, g k|
      ≤ |∑ k ∈ Finset.range r, g k| + |(r : ℝ) / N₀ * ∑ k ∈ Finset.range N₀, g k| :=
        abs_sub _ _
    _ ≤ r * Wb w + N₀ * Wb w := add_le_add hR h3
    _ ≤ 2 * N₀ * Wb w := by nlinarith

end Main

end L7Aux

lemma tendsto_sub_div (m B : ℝ) : Tendsto (fun N : ℕ => m - B / N) atTop (𝓝 m) := by
  have h := (tendsto_const_nhds (x := m)).sub (tendsto_const_div_atTop_nhds_zero_nat B)
  simpa using h

lemma tendsto_add_div (m B : ℝ) : Tendsto (fun N : ℕ => m + B / N) atTop (𝓝 m) := by
  have h := (tendsto_const_nhds (x := m)).add (tendsto_const_div_atTop_nhds_zero_nat B)
  simpa using h

open L7Aux in
/-- Lemma 7 (arXiv:2610.03672v1, p. 14). -/
theorem solution {V E : Type*} [Fintype V] [Fintype E] (src tgt : E → V) (w : E → ℝ)
    (hcyc : ∃ (N : ℕ) (e : Fin N → E), IsClosedWalk src tgt e) :
    Tendsto (fun N : ℕ => minWalkMean src tgt w N) atTop (𝓝 (minCycleMean src tgt w)) ∧
    ∃ (N₀ : ℕ) (C : Fin N₀ → E) (hN₀ : 0 < N₀),
      IsClosedWalk src tgt C ∧ walkMean w C = minCycleMean src tgt w ∧
      (∀ N, IsWalk src tgt (repeatWalk C hN₀ N)) ∧
      Tendsto (fun N : ℕ => walkMean w (repeatWalk C hN₀ N)) atTop
        (𝓝 (minCycleMean src tgt w)) := by
  classical
  have hne := shortMeans_nonempty src tgt w hcyc
  obtain ⟨t, ht, htm⟩ : ∃ t ∈ (Finset.univ : Finset (Short V E)).filter
      (fun t => IsClosedWalk src tgt t.2), walkMean w t.2 = (shortMeans src tgt w).min' hne := by
    have h1 := Finset.min'_mem (shortMeans src tgt w) hne
    have h2 : (shortMeans src tgt w).min' hne ∈ ((Finset.univ : Finset (Short V E)).filter
        (fun t => IsClosedWalk src tgt t.2)).image (fun t => walkMean w t.2) := h1
    rw [Finset.mem_image] at h2
    exact h2
  rw [Finset.mem_filter] at ht
  have hCclosed : IsClosedWalk src tgt t.2 := ht.2
  have hN₀ : 0 < (t.1 : ℕ) := hCclosed.1
  -- the minimum cycle mean is the least short-cycle mean
  have hmin : minCycleMean src tgt w = (shortMeans src tgt w).min' hne := by
    unfold minCycleMean
    apply IsLeast.csInf_eq
    refine ⟨⟨t.1, t.2, hCclosed, htm.symm⟩, ?_⟩
    rintro m ⟨N, e, he, rfl⟩
    have hb := closed_bound src tgt w hne N e he
    have hNpos : (0 : ℝ) < N := by exact_mod_cast he.1
    unfold walkMean
    rw [le_div_iff₀ hNpos]
    linarith [hb]
  rw [hmin]
  set m₀ := (shortMeans src tgt w).min' hne with hm₀
  -- the repeated optimal cycle
  have hrepW : ∀ N, IsWalk src tgt (repeatWalk t.2 hN₀ N) :=
    repeat_walk src tgt t.2 hN₀ hCclosed
  have hCsum : ∑ k, w (t.2 k) = (t.1 : ℕ) * m₀ := by
    have hN0 : (0 : ℝ) < (t.1 : ℕ) := by exact_mod_cast hN₀
    have := htm
    unfold walkMean at this
    rw [div_eq_iff hN0.ne'] at this
    linarith
  have hrep_up : ∀ N : ℕ, 1 ≤ N →
      walkMean w (repeatWalk t.2 hN₀ N) ≤ m₀ + 2 * (t.1 : ℕ) * Wb w / N := by
    intro N hN
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    have hb := repeat_sum w t.2 hN₀ N
    rw [hCsum] at hb
    have hN0 : (0 : ℝ) < (t.1 : ℕ) := by exact_mod_cast hN₀
    rw [show (N : ℝ) / (t.1 : ℕ) * ((t.1 : ℕ) * m₀) = N * m₀ by field_simp] at hb
    unfold walkMean
    rw [div_le_iff₀ hNpos, add_mul, div_mul_cancel₀ _ hNpos.ne']
    have := (abs_le.mp hb).2
    linarith
  have hrep_lo : ∀ N : ℕ, 1 ≤ N →
      m₀ - 2 * (t.1 : ℕ) * Wb w / N ≤ walkMean w (repeatWalk t.2 hN₀ N) := by
    intro N hN
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    have hb := repeat_sum w t.2 hN₀ N
    rw [hCsum] at hb
    have hN0 : (0 : ℝ) < (t.1 : ℕ) := by exact_mod_cast hN₀
    rw [show (N : ℝ) / (t.1 : ℕ) * ((t.1 : ℕ) * m₀) = N * m₀ by field_simp] at hb
    unfold walkMean
    rw [le_div_iff₀ hNpos, sub_mul, div_mul_cancel₀ _ hNpos.ne']
    have := (abs_le.mp hb).1
    linarith
  -- lower bound for all walks
  have hwalk_lo : ∀ N : ℕ, 1 ≤ N → ∀ e : Fin N → E, IsWalk src tgt e →
      m₀ - Fintype.card V * (Wb w + |m₀|) / N ≤ walkMean w e := by
    intro N hN e he
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    have hb := open_bound src tgt w hne N e he
    unfold walkMean
    rw [le_div_iff₀ hNpos, sub_mul, div_mul_cancel₀ _ hNpos.ne']
    linarith
  refine ⟨?_, ⟨t.1, t.2, hN₀, hCclosed, htm, hrepW, ?_⟩⟩
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (tendsto_sub_div m₀ (Fintype.card V * (Wb w + |m₀|)))
      (tendsto_add_div m₀ (2 * (t.1 : ℕ) * Wb w))
    · filter_upwards [eventually_ge_atTop 1] with N hN
      unfold minWalkMean
      refine le_csInf ⟨_, repeatWalk t.2 hN₀ N, hrepW N, rfl⟩ ?_
      rintro m ⟨e, he, rfl⟩
      exact hwalk_lo N hN e he
    · filter_upwards [eventually_ge_atTop 1] with N hN
      unfold minWalkMean
      refine le_trans (csInf_le ⟨m₀ - Fintype.card V * (Wb w + |m₀|) / N, ?_⟩
        ⟨repeatWalk t.2 hN₀ N, hrepW N, rfl⟩) (hrep_up N hN)
      rintro m ⟨e, he, rfl⟩
      exact hwalk_lo N hN e he
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (tendsto_sub_div m₀ (2 * (t.1 : ℕ) * Wb w)) (tendsto_add_div m₀ (2 * (t.1 : ℕ) * Wb w))
    · filter_upwards [eventually_ge_atTop 1] with N hN using hrep_lo N hN
    · filter_upwards [eventually_ge_atTop 1] with N hN using hrep_up N hN
