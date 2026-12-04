-- Prove2me | solution 1 for TightContinualCounting.LowerBounds.lemma_11
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T10:54:55.07539+00:00
-- url     : https://prove2.me/submissions/508e6e6f-d4c0-43dd-b5ce-b7be6ae20070

import Mathlib
import Definitions.hex_f6.hex_9e.Def_TightContinualCounting_LowerBounds_sampling

open MeasureTheory
open scoped ENNReal
open TightContinualCounting.LowerBounds

lemma l11_anc_div (H : ℕ) (x : Fin (4 ^ H)) {h i : ℕ} (hhi : h ≤ i) (hi : i ≤ H) :
    ancestor H x h = ancestor H x i / 4 ^ (i - h) := by
  unfold ancestor
  rw [Nat.div_div_eq_div_mul, ← pow_add]
  congr 2; omega

lemma l11_factor (H : ℕ) (w : ℕ → ℕ → Fin 4 → ℝ) (s i : ℕ) (hsi : s ≤ i) (hi : i ≤ H) :
    ∃ g : ℕ → ℝ, ∀ x, pathSum H w s x = g (ancestor H x i) := by
  refine ⟨fun n => ∑ h ∈ Finset.range (min s H),
    w h (n / 4 ^ (i - h)) ⟨(n / 4 ^ (i - (h + 1))) % 4, Nat.mod_lt _ (by decide)⟩, fun x => ?_⟩
  unfold pathSum
  refine Finset.sum_congr rfl fun h hh => ?_
  rw [Finset.mem_range] at hh
  have h1 : h + 1 ≤ i := by omega
  rw [l11_anc_div H x (by omega : h ≤ i) hi]
  congr 1
  ext
  simp only [pathChild]
  have := l11_anc_div H x h1 hi
  unfold ancestor at this
  rw [this]
  rfl

/-- Reindex leaves by (depth-t ancestor, child, rest). -/
lemma l11_reindex (H t : ℕ) (ht : t < H) (F : ℕ → Fin 4 → ℝ) :
    ∑ j : Fin (4 ^ H), F (ancestor H j t) (pathChild H j t) =
      (4 ^ (H - (t + 1)) : ℝ) * ∑ u : Fin (4 ^ t), ∑ c : Fin 4, F u c := by
  set M := 4 ^ (H - (t + 1)) with hM
  have hMpos : 0 < M := by positivity
  have hcard : 4 ^ t * 4 * M = 4 ^ H := by
    rw [hM, ← pow_succ, ← pow_add]; congr 1; omega
  let e : Fin (4 ^ t) × Fin 4 × Fin M ≃ Fin (4 ^ H) :=
    (((Equiv.prodAssoc _ _ _).symm.trans
      ((finProdFinEquiv.prodCongr (Equiv.refl _)).trans finProdFinEquiv)).trans (finCongr hcard))
  have he : ∀ u c s, ((e (u, c, s)) : ℕ) = s + M * (c + 4 * u) := by
    intro u c s; simp [e, finProdFinEquiv]
  have hq : ∀ (u : Fin (4 ^ t)) (c : Fin 4) (s : Fin M),
      ((e (u, c, s)) : ℕ) / M = c + 4 * u := by
    intro u c s
    rw [he, Nat.add_mul_div_left _ _ hMpos, Nat.div_eq_of_lt s.isLt, zero_add]
  have hanc : ∀ u c s, ancestor H (e (u, c, s)) t = u := by
    intro u c s
    unfold ancestor
    have : 4 ^ (H - t) = M * 4 := by rw [hM, ← pow_succ]; congr 1; omega
    rw [this, ← Nat.div_div_eq_div_mul, hq]
    omega
  have hchild : ∀ u c s, pathChild H (e (u, c, s)) t = c := by
    intro u c s
    ext
    simp only [pathChild]
    rw [← hM, hq]
    omega
  rw [← e.sum_comp, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  simp only [hanc, hchild, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hM]; push_cast; rfl

lemma l11_pathSum_succ (H t : ℕ) (ht : t < H) (w : ℕ → ℕ → Fin 4 → ℝ) (j : Fin (4 ^ H)) :
    pathSum H w (t + 1) j = pathSum H w t j + w t (ancestor H j t) (pathChild H j t) := by
  unfold pathSum
  rw [min_eq_left (by omega : t + 1 ≤ H), min_eq_left ht.le, Finset.sum_range_succ]

lemma l11_sum_zero (H : ℕ) (w : ℕ → ℕ → Fin 4 → ℝ) (hs : ∀ h v, ∑ i : Fin 4, w h v i = 0) :
    ∀ t ≤ H, ∑ j : Fin (4 ^ H), pathSum H w t j = 0 := by
  intro t
  induction t with
  | zero => intro _; simp [pathSum]
  | succ t ih =>
    intro ht
    simp only [l11_pathSum_succ H t (by omega), Finset.sum_add_distrib, ih (by omega), zero_add]
    rw [l11_reindex H t (by omega) (fun u c => w t u c)]
    simp [hs]

lemma l11_sum_sq (H : ℕ) (w : ℕ → ℕ → Fin 4 → ℝ) (a : ℝ)
    (hs : ∀ h v, ∑ i : Fin 4, w h v i = 0) (hb : ∀ h v, ∑ i : Fin 4, (w h v i) ^ 2 ≤ 4 * a ^ 2) :
    ∀ t ≤ H, ∑ j : Fin (4 ^ H), (pathSum H w t j) ^ 2 ≤ t * 4 ^ H * a ^ 2 := by
  intro t
  induction t with
  | zero => intro _; simp [pathSum]
  | succ t ih =>
    intro ht
    obtain ⟨g, hg⟩ := l11_factor H w t t le_rfl (by omega)
    have h1 := ih (by omega)
    simp only [l11_pathSum_succ H t (by omega), hg] at h1 ⊢
    have e1 := l11_reindex H t (by omega) (fun u c => (g u + w t u c) ^ 2)
    have e2 := l11_reindex H t (by omega) (fun u c => (g u) ^ 2)
    rw [e1]; rw [e2] at h1
    have key : ∀ u : Fin (4 ^ t), ∑ c : Fin 4, (g u + w t u c) ^ 2 ≤
        ∑ c : Fin 4, (g u) ^ 2 + 4 * a ^ 2 := by
      intro u
      have hsu := hs t u; have hbu := hb t u
      simp only [Fin.sum_univ_four] at hsu hbu ⊢
      have e : ∀ g w0 w1 w2 w3 : ℝ, (g + w0) ^ 2 + (g + w1) ^ 2 + (g + w2) ^ 2 + (g + w3) ^ 2 =
          g ^ 2 + g ^ 2 + g ^ 2 + g ^ 2 + 2 * g * (w0 + w1 + w2 + w3) +
            (w0 ^ 2 + w1 ^ 2 + w2 ^ 2 + w3 ^ 2) := by intros; ring
      rw [e, hsu]; linarith
    have hM : (4 : ℝ) ^ (H - (t + 1)) * 4 ^ t * 4 = 4 ^ H := by
      rw [← pow_add, ← pow_succ]; congr 1; omega
    calc (4 : ℝ) ^ (H - (t + 1)) * ∑ u : Fin (4 ^ t), ∑ c : Fin 4, (g u + w t u c) ^ 2
        ≤ (4 : ℝ) ^ (H - (t + 1)) * ∑ u : Fin (4 ^ t), (∑ c : Fin 4, (g u) ^ 2 + 4 * a ^ 2) := by
          gcongr with u; exact key u
      _ = (4 : ℝ) ^ (H - (t + 1)) * ∑ u : Fin (4 ^ t), ∑ c : Fin 4, (g u) ^ 2 +
            (4 : ℝ) ^ (H - (t + 1)) * 4 ^ t * 4 * a ^ 2 := by
          rw [Finset.sum_add_distrib, mul_add]; simp; ring
      _ ≤ t * 4 ^ H * a ^ 2 + 4 ^ H * a ^ 2 := by rw [hM]; linarith
      _ = _ := by push_cast; ring

/-- Half the L1 norm of a centered path sum, by Cauchy–Schwarz. -/
lemma l11_negpart (H : ℕ) (w : ℕ → ℕ → Fin 4 → ℝ) (a : ℝ) (ha : 0 ≤ a)
    (hs : ∀ h v, ∑ i : Fin 4, w h v i = 0) (hb : ∀ h v, ∑ i : Fin 4, (w h v i) ^ 2 ≤ 4 * a ^ 2) :
    ∑ j : Fin (4 ^ H), max 0 (-pathSum H w H j) ≤ 4 ^ H * a * Real.sqrt H / 2 := by
  have h0 := l11_sum_zero H w hs H le_rfl
  have h2 := l11_sum_sq H w a hs hb H le_rfl
  have habs : ∀ j, max 0 (-pathSum H w H j) = (|pathSum H w H j| - pathSum H w H j) / 2 := by
    intro j
    rcases le_total 0 (pathSum H w H j) with h | h
    · rw [abs_of_nonneg h, max_eq_left (by linarith)]; ring
    · rw [abs_of_nonpos h, max_eq_right (by linarith)]; ring
  simp only [habs, ← Finset.sum_div, Finset.sum_sub_distrib, h0, sub_zero]
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j : Fin (4 ^ H) => |pathSum H w H j|)
  simp only [sq_abs, Finset.card_univ, Fintype.card_fin] at hcs
  push_cast at hcs
  have hS : 0 ≤ ∑ j : Fin (4 ^ H), |pathSum H w H j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hR : 0 ≤ (4 : ℝ) ^ H * a * Real.sqrt H := by positivity
  have : ∑ j : Fin (4 ^ H), |pathSum H w H j| ≤ 4 ^ H * a * Real.sqrt H := by
    refine (pow_le_pow_iff_left₀ hS hR two_ne_zero).1 ?_
    have hsq : ((4 : ℝ) ^ H * a * Real.sqrt H) ^ 2 = 4 ^ H * (H * 4 ^ H * a ^ 2) := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; ring
    rw [hsq]
    exact hcs.trans (by gcongr)
  linarith

lemma l11_div_eq {k : ℕ} (hk : 0 < k) (s j : ℕ) : s / k = j ↔ j * k ≤ s ∧ s < j * k + k := by
  constructor
  · rintro rfl
    exact ⟨Nat.div_mul_le_self s k, by
      have := Nat.lt_div_mul_add (a := s) hk; linarith⟩
  · rintro ⟨h1, h2⟩
    apply le_antisymm
    · have : s / k < j + 1 := (Nat.div_lt_iff_lt_mul hk).2 (by linarith)
      omega
    · exact (Nat.le_div_iff_mul_le hk).2 h1

lemma l11_card_Ico (N a b : ℕ) (hb : b ≤ N) :
    (Finset.univ.filter fun s : Fin N => a ≤ s.val ∧ s.val < b).card = b - a := by
  rw [← Nat.card_Ico, ← Finset.card_map Fin.valEmbedding]
  congr 1
  ext m
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
    Finset.mem_Ico]
  constructor
  · rintro ⟨s, hs, rfl⟩; exact hs
  · intro hm; exact ⟨⟨m, by omega⟩, hm, rfl⟩

lemma l11_mem_node (H k h v : ℕ) (hk : 0 < k) (t : Fin (k * 4 ^ H)) :
    t ∈ nodeCoordinates H k h v ↔ t.val / (k * 4 ^ (H - h)) = v := by
  have hK : 0 < k * 4 ^ (H - h) := by positivity
  rw [l11_div_eq hK]
  simp only [nodeCoordinates, Finset.mem_filter, Finset.mem_univ, true_and]
  have e1 : k * (v * 4 ^ (H - h)) = v * (k * 4 ^ (H - h)) := by ring
  have e2 : k * ((v + 1) * 4 ^ (H - h)) = v * (k * 4 ^ (H - h)) + k * 4 ^ (H - h) := by ring
  rw [e1, e2]

lemma l11_node_nonempty (H k h v : ℕ) (hk : 0 < k) (hh : h ≤ H) (hv : v < 4 ^ h) :
    (nodeCoordinates H k h v).Nonempty := by
  have hlt : k * (v * 4 ^ (H - h)) < k * 4 ^ H := by
    have : (v + 1) * 4 ^ (H - h) ≤ 4 ^ h * 4 ^ (H - h) := Nat.mul_le_mul_right _ hv
    rw [← pow_add, Nat.add_sub_cancel' hh] at this
    have h4 : 0 < 4 ^ (H - h) := by positivity
    have : v * 4 ^ (H - h) < 4 ^ H := by nlinarith
    exact Nat.mul_lt_mul_of_pos_left this hk
  refine ⟨⟨_, hlt⟩, ?_⟩
  simp only [nodeCoordinates, Finset.mem_filter, Finset.mem_univ, true_and, le_refl]
  have h4 : 0 < 4 ^ (H - h) := by positivity
  apply Nat.mul_lt_mul_of_pos_left _ hk
  nlinarith

lemma l11_anc_lt (H : ℕ) (j : Fin (4 ^ H)) (h : ℕ) (hh : h ≤ H) : ancestor H j h < 4 ^ h := by
  unfold ancestor
  rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.add_sub_cancel' hh]
  exact j.isLt

lemma l11_probe_shift (φ : ProbeRule) {d : ℕ} (u : Finset (Fin d)) (hu : u.Nonempty)
    (y e : Fin d → ℝ) (κ : ℝ) (hy : ∀ t ∈ u, y t = e t + κ) :
    probe φ u y = probe φ u e + κ := by
  cases φ with
  | mid =>
    have hmax : coordinateMax u y = coordinateMax u e + κ := by
      simp only [coordinateMax, hu, dif_pos]
      rw [Finset.sup'_congr hu rfl hy]
      apply le_antisymm
      · exact Finset.sup'_le _ _ fun t ht => by have := Finset.le_sup' e ht; linarith
      · obtain ⟨t, ht, hm⟩ := Finset.exists_mem_eq_sup' hu e
        rw [hm]; exact Finset.le_sup' (fun t => e t + κ) ht
    have hmin : coordinateMin u y = coordinateMin u e + κ := by
      simp only [coordinateMin, hu, dif_pos]
      rw [Finset.inf'_congr hu rfl hy]
      apply le_antisymm
      · obtain ⟨t, ht, hm⟩ := Finset.exists_mem_eq_inf' hu e
        rw [hm]; exact Finset.inf'_le (fun t => e t + κ) ht
      · exact Finset.le_inf' _ _ fun t ht => by have := Finset.inf'_le e ht; linarith
    simp only [probe, midProbe, hmax, hmin]; ring
  | mean =>
    have hc : (u.card : ℝ) ≠ 0 := by exact_mod_cast hu.card_pos.ne'
    simp only [probe, meanProbe, Finset.sum_congr rfl hy, Finset.sum_add_distrib, Finset.sum_const,
      nsmul_eq_mul]
    field_simp

/-- Base residual: output minus the truth of `x`, on the first `k * 4^H` coordinates. -/
noncomputable def l11e {n : ℕ} (H k : ℕ) (hq : k * 4 ^ H ≤ n) (x : Fin (4 ^ H) → Bool)
    (W : Fin n → ℝ) : Fin (k * 4 ^ H) → ℝ :=
  fun t => (W ⟨t.val, lt_of_lt_of_le t.isLt hq⟩ -
    ContinualCounting.prefixSum (ContinualCounting.bitVec (expand n k x))
      ⟨t.val, lt_of_lt_of_le t.isLt hq⟩) / (k : ℝ)

lemma l11_shift {n : ℕ} (H k : ℕ) (hk : 0 < k) (hq : k * 4 ^ H ≤ n) (x : Fin (4 ^ H) → Bool)
    (W : Fin n → ℝ) (j : Fin (4 ^ H)) (t : Fin (k * 4 ^ H)) :
    (t.val / k < j.val → shiftedResidual H k hq x W j t = l11e H k hq x W t) ∧
    (j.val < t.val / k → shiftedResidual H k hq x W j t =
      l11e H k hq x W t - (if x j then -1 else 1)) := by
  set σ : ℝ := if x j then -1 else 1
  have hbit : ∀ s : Fin n, ContinualCounting.bitVec (expand n k (TightContinualCounting.LowerBounds.flip x j)) s =
      ContinualCounting.bitVec (expand n k x) s + (if s.val / k = j.val then σ else 0) := by
    intro s
    simp only [ContinualCounting.bitVec, expand, TightContinualCounting.LowerBounds.flip]
    by_cases hs : s.val / k = j.val
    · have hlt : s.val / k < 4 ^ H := hs ▸ j.isLt
      have hj : (⟨s.val / k, hlt⟩ : Fin (4 ^ H)) = j := Fin.ext hs
      simp only [hlt, dif_pos, hj, if_true, hs, σ]
      cases hx : x j <;> simp [hx]
    · have hne : ∀ h1, (⟨s.val / k, h1⟩ : Fin (4 ^ H)) ≠ j := fun h1 he => hs (congrArg Fin.val he)
      simp only [hs, if_false, add_zero]
      simp [hne]
  have hdiff : ∀ s : Fin n, ContinualCounting.prefixSum
      (ContinualCounting.bitVec (expand n k (TightContinualCounting.LowerBounds.flip x j))) s =
      ContinualCounting.prefixSum (ContinualCounting.bitVec (expand n k x)) s +
        σ * ((Finset.univ.filter fun r : Fin n => r ≤ s ∧ r.val / k = j.val).card : ℝ) := by
    intro s
    simp only [ContinualCounting.prefixSum, hbit, Finset.sum_add_distrib]
    congr 1
    rw [← Finset.sum_filter, Finset.filter_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  constructor
  · intro ht
    have hc : (Finset.univ.filter fun r : Fin n =>
        r ≤ ⟨t.val, lt_of_lt_of_le t.isLt hq⟩ ∧ r.val / k = j.val) = ∅ := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_and]
      intro hr hrj
      have : r.val / k ≤ t.val / k := Nat.div_le_div_right (Fin.le_def.1 hr)
      omega
    simp only [shiftedResidual, l11e, hdiff, hc, Finset.card_empty, Nat.cast_zero, mul_zero,
      add_zero]
  · intro ht
    have hc : (Finset.univ.filter fun r : Fin n =>
        r ≤ ⟨t.val, lt_of_lt_of_le t.isLt hq⟩ ∧ r.val / k = j.val) =
        Finset.univ.filter fun r : Fin n => j.val * k ≤ r.val ∧ r.val < j.val * k + k := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, l11_div_eq hk]
      have := (l11_div_eq hk t.val (t.val / k)).1 rfl
      constructor
      · rintro ⟨_, h⟩; exact h
      · rintro ⟨h1, h2⟩
        refine ⟨?_, h1, h2⟩
        have : (j.val + 1) * k ≤ t.val / k * k := Nat.mul_le_mul_right _ ht
        nlinarith
    have hjn : j.val * k + k ≤ n := by
      have : (j.val + 1) * k ≤ 4 ^ H * k := Nat.mul_le_mul_right _ j.isLt
      nlinarith
    have hcard := l11_card_Ico n (j.val * k) (j.val * k + k) hjn
    simp only [shiftedResidual, l11e, hdiff, hc, hcard, Nat.add_sub_cancel_left]
    have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    field_simp
    ring

noncomputable def l11p (H k : ℕ) (φ : ProbeRule) (e : Fin (k * 4 ^ H) → ℝ) (h v c : ℕ) : ℝ :=
  probe φ (nodeCoordinates H k (h + 1) (4 * v + c)) e

/-- Path weights after the shift, written through the base residual `e` and the sign `σ`. -/
noncomputable def l11w (H k : ℕ) (a : ℝ) (φ : ProbeRule) (e : Fin (k * 4 ^ H) → ℝ) (σ : ℝ)
    (h v : ℕ) (i : Fin 4) : ℝ :=
  if i.val = 0 then clip a (1 / 2 + σ * (l11p H k φ e h v 3 - l11p H k φ e h v 1))
  else if i.val = 1 then clip a (1 / 2 - σ * (l11p H k φ e h v 2 - l11p H k φ e h v 0))
  else if i.val = 2 then clip a (1 / 2 - σ * (l11p H k φ e h v 3 - l11p H k φ e h v 1))
  else clip a (1 / 2 + σ * (l11p H k φ e h v 2 - l11p H k φ e h v 0))

lemma l11_clip_neg (a z : ℝ) (ha : 0 ≤ a) : clip a (-z) = -clip a z := by
  simp only [clip, min_def, max_def]
  split_ifs <;> linarith

lemma l11_weight_eq {n : ℕ} (H k : ℕ) (hk : 0 < k) (hq : k * 4 ^ H ≤ n) (a : ℝ) (ha : 0 ≤ a)
    (φ : ProbeRule) (x : Fin (4 ^ H) → Bool) (W : Fin n → ℝ) (j : Fin (4 ^ H)) (h : ℕ)
    (hh : h < H) :
    scoreWeight H k a φ (-(if x j then -1 else 1)) (shiftedResidual H k hq x W j) h
        (ancestor H j h) (pathChild H j h) =
      l11w H k a φ (l11e H k hq x W) (if x j then -1 else 1) h (ancestor H j h)
        (pathChild H j h) := by
  set σ : ℝ := if x j then -1 else 1 with hσdef
  have hσ : σ * σ = 1 := by rw [hσdef]; split_ifs <;> norm_num
  set v := ancestor H j h with hv
  set i := pathChild H j h with hi
  set D := 4 ^ (H - (h + 1)) with hD
  have hDpos : 0 < D := by positivity
  have hjD : j.val / D = 4 * v + i.val := by
    have h1 : v = j.val / D / 4 := by
      rw [hv, ancestor, Nat.div_div_eq_div_mul, hD, ← pow_succ]; congr 2; omega
    have h2 : i.val = j.val / D % 4 := by rw [hi]; rfl
    omega
  have hP : ∀ c : ℕ, c < 4 → c ≠ i.val →
      probe φ (nodeCoordinates H k (h + 1) (4 * v + c)) (shiftedResidual H k hq x W j) =
        l11p H k φ (l11e H k hq x W) h v c + -σ * (if i.val < c then 1 else 0) := by
    intro c hc hci
    apply l11_probe_shift
    · exact l11_node_nonempty H k (h + 1) _ hk hh (by
        have := l11_anc_lt H j h hh.le; rw [pow_succ]; omega)
    intro t ht
    rw [l11_mem_node H k (h + 1) _ hk, ← hD, ← Nat.div_div_eq_div_mul] at ht
    rcases Nat.lt_or_gt_of_ne hci with hlt | hlt
    · have : t.val / k < j.val := by
        by_contra hcon
        have := Nat.div_le_div_right (c := D) (not_lt.1 hcon)
        omega
      rw [(l11_shift H k hk hq x W j t).1 this, if_neg (by omega)]; ring
    · have : j.val < t.val / k := by
        by_contra hcon
        have := Nat.div_le_div_right (c := D) (not_lt.1 hcon)
        omega
      rw [(l11_shift H k hk hq x W j t).2 this, if_pos hlt]; ring
  obtain ⟨iv, hiv⟩ := i
  simp only [scoreWeight, l11w]
  interval_cases iv
  · rw [hP 3 (by norm_num) (by norm_num), hP 1 (by norm_num) (by norm_num)]
    simp only [Fin.val_mk, Nat.reduceLT, Nat.reduceEqDiff, one_ne_zero, OfNat.ofNat_ne_zero, if_true, if_false]
    rw [← l11_clip_neg _ _ ha]; congr 1; ring
  · rw [hP 2 (by norm_num) (by norm_num), hP 0 (by norm_num) (by norm_num)]
    simp only [Fin.val_mk, Nat.reduceLT, Nat.reduceEqDiff, one_ne_zero, OfNat.ofNat_ne_zero, if_true, if_false]
    congr 1; linear_combination hσ
  · rw [hP 3 (by norm_num) (by norm_num), hP 1 (by norm_num) (by norm_num)]
    simp only [Fin.val_mk, Nat.reduceLT, Nat.reduceEqDiff, one_ne_zero, OfNat.ofNat_ne_zero, if_true, if_false]
    congr 1; linear_combination hσ
  · rw [hP 2 (by norm_num) (by norm_num), hP 0 (by norm_num) (by norm_num)]
    simp only [Fin.val_mk, Nat.reduceLT, Nat.reduceEqDiff, one_ne_zero, OfNat.ofNat_ne_zero, if_true, if_false]
    rw [← l11_clip_neg _ _ ha]; congr 1; ring

lemma l11_clip_abs (a z : ℝ) (ha : 0 ≤ a) : |clip a z| ≤ a := by
  unfold clip
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

lemma l11_f (a u : ℝ) (ha : 1 < a) :
    1 - (clip a (1 / 2 + u) + clip a (1 / 2 - u)) ≤ |u| / (a - 1) ∧
    1 - (clip a (1 / 2 + u) + clip a (1 / 2 - u)) ≤ u ^ 2 / (a - 1) ^ 2 := by
  have hf : 0 ≤ clip a (1 / 2 + u) + clip a (1 / 2 - u) := by
    simp only [clip, min_def, max_def]; split_ifs <;> linarith
  have ha1 : 0 < a - 1 := by linarith
  by_cases hu : |u| ≤ a - 1 / 2
  · have h1 : clip a (1 / 2 + u) + clip a (1 / 2 - u) = 1 := by
      rw [abs_le] at hu
      simp only [clip, min_def, max_def]; split_ifs <;> linarith
    rw [h1, sub_self]; exact ⟨by positivity, by positivity⟩
  · push_neg at hu
    have h1 : 1 ≤ |u| / (a - 1) := by rw [le_div_iff₀ ha1]; linarith
    have h2 : 1 ≤ u ^ 2 / (a - 1) ^ 2 := by
      rw [le_div_iff₀ (by positivity), one_mul, ← sq_abs u]
      exact pow_le_pow_left₀ ha1.le (by linarith) 2
    exact ⟨by linarith, by linarith⟩

noncomputable def l11m (H k : ℕ) (a : ℝ) (φ : ProbeRule) (e : Fin (k * 4 ^ H) → ℝ) (σ : ℝ)
    (h v : ℕ) : ℝ := (∑ i : Fin 4, l11w H k a φ e σ h v i) / 4

noncomputable def l11c (H k : ℕ) (a : ℝ) (φ : ProbeRule) (e : Fin (k * 4 ^ H) → ℝ) (σ : ℝ)
    (h v : ℕ) (i : Fin 4) : ℝ := l11w H k a φ e σ h v i - l11m H k a φ e σ h v

lemma l11_c_sum (H k : ℕ) (a : ℝ) (φ : ProbeRule) (e : Fin (k * 4 ^ H) → ℝ) (σ : ℝ) (h v : ℕ) :
    ∑ i : Fin 4, l11c H k a φ e σ h v i = 0 := by
  simp only [l11c, l11m, Fin.sum_univ_four]; ring

lemma l11_c_sq (H k : ℕ) (a : ℝ) (ha : 0 ≤ a) (φ : ProbeRule) (e : Fin (k * 4 ^ H) → ℝ) (σ : ℝ)
    (h v : ℕ) : ∑ i : Fin 4, (l11c H k a φ e σ h v i) ^ 2 ≤ 4 * a ^ 2 := by
  have hw : ∀ i, (l11w H k a φ e σ h v i) ^ 2 ≤ a ^ 2 := by
    intro i
    have : |l11w H k a φ e σ h v i| ≤ a := by
      unfold l11w; split_ifs <;> exact l11_clip_abs _ _ ha
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
  have := hw 0; have := hw 1; have := hw 2; have := hw 3
  simp only [l11c, l11m, Fin.sum_univ_four]
  nlinarith [sq_nonneg (l11w H k a φ e σ h v 0 + l11w H k a φ e σ h v 1 +
    l11w H k a φ e σ h v 2 + l11w H k a φ e σ h v 3)]

lemma l11_m_bound (H k : ℕ) (a : ℝ) (ha : 1 < a) (φ : ProbeRule) (e : Fin (k * 4 ^ H) → ℝ)
    (σ : ℝ) (hσ : σ * σ = 1) (h v : ℕ) :
    1 / 2 - l11m H k a φ e σ h v ≤
      (|l11p H k φ e h v 3 - l11p H k φ e h v 1| + |l11p H k φ e h v 2 - l11p H k φ e h v 0|) /
        (4 * (a - 1)) ∧
    1 / 2 - l11m H k a φ e σ h v ≤
      ((l11p H k φ e h v 3 - l11p H k φ e h v 1) ^ 2 +
        (l11p H k φ e h v 2 - l11p H k φ e h v 0) ^ 2) / (4 * (a - 1) ^ 2) := by
  set d13 := l11p H k φ e h v 3 - l11p H k φ e h v 1
  set d02 := l11p H k φ e h v 2 - l11p H k φ e h v 0
  have hσa : |σ| = 1 := by
    have : |σ| * |σ| = 1 := by rw [← abs_mul, hσ, abs_one]
    nlinarith [abs_nonneg σ]
  have e1 : 1 / 2 - l11m H k a φ e σ h v =
      ((1 - (clip a (1 / 2 + σ * d13) + clip a (1 / 2 - σ * d13))) +
        (1 - (clip a (1 / 2 + σ * d02) + clip a (1 / 2 - σ * d02)))) / 4 := by
    simp only [l11m, l11w, Fin.sum_univ_four]; norm_num; ring
  obtain ⟨a1, b1⟩ := l11_f a (σ * d13) ha
  obtain ⟨a2, b2⟩ := l11_f a (σ * d02) ha
  rw [abs_mul, hσa, one_mul] at a1 a2
  rw [mul_pow, sq σ, hσ, one_mul] at b1 b2
  rw [e1]
  constructor
  · rw [div_le_div_iff₀ (by norm_num) (by linarith)]
    have := add_le_add a1 a2
    rw [← add_div, le_div_iff₀ (by linarith)] at this
    nlinarith
  · rw [div_le_div_iff₀ (by norm_num) (by nlinarith)]
    have := add_le_add b1 b2
    rw [← add_div, le_div_iff₀ (by nlinarith)] at this
    nlinarith

lemma l11_reindex_anc (H t : ℕ) (ht : t < H) (G : ℕ → ℝ) :
    ∑ j : Fin (4 ^ H), G (ancestor H j t) = (4 ^ (H - t) : ℝ) * ∑ u : Fin (4 ^ t), G u := by
  have := l11_reindex H t ht (fun u _ => G u)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  rw [this, ← Finset.mul_sum, ← mul_assoc]
  congr 1
  push_cast
  rw [← pow_succ]; congr 1; omega

lemma l11_measure (N : ℕ) (hN : 0 < N) (P : Fin N → Prop) [DecidablePred P] :
    uniformFinite (Fin N) {j | P j} =
      ENNReal.ofReal (((Finset.univ.filter P).card : ℝ) / N) := by
  have hS : {j | P j} = ((Finset.univ.filter P : Finset (Fin N)) : Set (Fin N)) := by
    ext; simp
  rw [uniformFinite, Measure.smul_apply, hS, Measure.count_apply_finset, Fintype.card_fin,
    smul_eq_mul, ENNReal.ofReal_div_of_pos (by exact_mod_cast hN), ENNReal.ofReal_natCast,
    ENNReal.ofReal_natCast, ENNReal.div_eq_inv_mul]

lemma l11_main {n : ℕ} (H k : ℕ) (hk : 0 < k) (hH : 1 ≤ H) (hq : k * 4 ^ H ≤ n) (a : ℝ)
    (ha : 1 < a) (φ : ProbeRule) (x : Fin (4 ^ H) → Bool) (W : Fin n → ℝ)
    (Bnd : ℕ → ℕ → ℝ) (K : ℝ) (hBnn : ∀ h v, 0 ≤ Bnd h v)
    (hB : ∀ σ : ℝ, σ * σ = 1 → ∀ h v, 1 / 2 - l11m H k a φ (l11e H k hq x W) σ h v ≤ Bnd h v)
    (hK : ∑ h ∈ Finset.range H, (4 ^ (H - h) : ℝ) * ∑ u : Fin (4 ^ h), Bnd h u ≤ 4 ^ H * K) :
    ENNReal.ofReal (1 - 4 * a / Real.sqrt H - 4 * K / H) ≤
      uniformFinite (Fin (4 ^ H))
        {j | (H : ℝ) / 4 ≤ score H k a φ j (shiftedResidual H k hq x W j)} := by
  classical
  set e := l11e H k hq x W
  have ha0 : 0 ≤ a := by linarith
  let P : ℝ → Fin (4 ^ H) → ℝ := fun σ j => pathSum H (l11c H k a φ e σ) H j
  let G : Fin (4 ^ H) → ℝ := fun j => max 0 (-P 1 j) + max 0 (-P (-1) j) +
    ∑ h ∈ Finset.range H, Bnd h (ancestor H j h)
  have hG0 : ∀ j, 0 ≤ G j := fun j => by
    have := Finset.sum_nonneg fun h (_ : h ∈ Finset.range H) => hBnn h (ancestor H j h)
    simp only [G]; positivity
  -- pointwise: failure forces G > H/4
  have hpt : ∀ j, score H k a φ j (shiftedResidual H k hq x W j) < (H : ℝ) / 4 → (H : ℝ) / 4 < G j := by
    intro j hj
    set σ : ℝ := if x j then -1 else 1 with hσdef
    have hσ : σ * σ = 1 := by rw [hσdef]; split_ifs <;> norm_num
    have hsc : pathSum H (scoreWeight H k a φ (-σ) (shiftedResidual H k hq x W j)) H j ≤
        score H k a φ j (shiftedResidual H k hq x W j) := by
      unfold score
      rw [hσdef]; split_ifs
      · norm_num
      · norm_num
    have hps : pathSum H (scoreWeight H k a φ (-σ) (shiftedResidual H k hq x W j)) H j =
        P σ j + ∑ h ∈ Finset.range H, l11m H k a φ e σ h (ancestor H j h) := by
      simp only [P, pathSum, min_self, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun h hh => ?_
      rw [Finset.mem_range] at hh
      rw [hσdef, l11_weight_eq H k hk hq a ha0 φ x W j h hh, ← hσdef]
      simp only [l11c]; ring
    have hm : ∑ h ∈ Finset.range H, (1 / 2 - l11m H k a φ e σ h (ancestor H j h)) ≤
        ∑ h ∈ Finset.range H, Bnd h (ancestor H j h) :=
      Finset.sum_le_sum fun h _ => hB σ hσ h _
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hm
    have hneg : -P σ j ≤ max 0 (-P 1 j) + max 0 (-P (-1) j) := by
      rw [hσdef]; split_ifs
      · exact (le_max_right _ _).trans (le_add_of_nonneg_left (le_max_left _ _))
      · exact (le_max_right _ _).trans (le_add_of_nonneg_right (le_max_left _ _))
    simp only [G]
    linarith
  -- Markov
  set F := Finset.univ.filter fun j : Fin (4 ^ H) =>
    score H k a φ j (shiftedResidual H k hq x W j) < (H : ℝ) / 4
  have hFG : (F.card : ℝ) * ((H : ℝ) / 4) ≤ ∑ j, G j := by
    rw [← nsmul_eq_mul]
    refine (Finset.card_nsmul_le_sum _ _ _ fun j hj => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ => hG0 j)
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact (hpt j hj).le
  have hGsum : ∑ j, G j ≤ 4 ^ H * (a * Real.sqrt H + K) := by
    have h1 := l11_negpart H (l11c H k a φ e 1) a ha0 (l11_c_sum H k a φ e 1)
      (l11_c_sq H k a ha0 φ e 1)
    have h2 := l11_negpart H (l11c H k a φ e (-1)) a ha0 (l11_c_sum H k a φ e (-1))
      (l11_c_sq H k a ha0 φ e (-1))
    have h3 : ∑ j : Fin (4 ^ H), ∑ h ∈ Finset.range H, Bnd h (ancestor H j h) =
        ∑ h ∈ Finset.range H, (4 ^ (H - h) : ℝ) * ∑ u : Fin (4 ^ h), Bnd h u := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun h hh =>
        l11_reindex_anc H h (Finset.mem_range.1 hh) (fun v => Bnd h v)
    simp only [G, Finset.sum_add_distrib, h3]
    simp only [P] at h1 h2 ⊢
    linarith
  -- good set
  have hcompl : (Finset.univ.filter fun j : Fin (4 ^ H) =>
      (H : ℝ) / 4 ≤ score H k a φ j (shiftedResidual H k hq x W j)).card = 4 ^ H - F.card := by
    have := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun j : Fin (4 ^ H) => score H k a φ j (shiftedResidual H k hq x W j) < (H : ℝ) / 4)
    simp only [Finset.card_univ, Fintype.card_fin, not_lt] at this
    simp only [F]; omega
  rw [l11_measure _ (by positivity), hcompl]
  apply ENNReal.ofReal_le_ofReal
  have hFle : F.card ≤ 4 ^ H := by
    simpa using Finset.card_le_univ F
  rw [Nat.cast_sub hFle]
  have hN : (0 : ℝ) < ((4 ^ H : ℕ) : ℝ) := by positivity
  have hHpos : (0 : ℝ) < H := by exact_mod_cast hH
  have hsq : Real.sqrt H * Real.sqrt H = H := Real.mul_self_sqrt hHpos.le
  have hsqpos : 0 < Real.sqrt H := Real.sqrt_pos.2 hHpos
  have key : (F.card : ℝ) / ((4 ^ H : ℕ) : ℝ) ≤ 4 * a / Real.sqrt H + 4 * K / H := by
    have h1 : (F.card : ℝ) / ((4 ^ H : ℕ) : ℝ) ≤ 4 * (a * Real.sqrt H + K) / H := by
      rw [div_le_div_iff₀ hN hHpos]; push_cast; linarith
    have e2 : 4 * (a * Real.sqrt H) / H = 4 * a / Real.sqrt H := by
      rw [div_eq_div_iff hHpos.ne' hsqpos.ne']; linear_combination 4 * a * hsq
    rw [mul_add, add_div, e2] at h1
    exact h1
  rw [sub_div, div_self hN.ne']
  linarith

lemma l11_D (H h : ℕ) (hh : h < H) : 4 ^ (H - h) = 4 ^ (H - (h + 1)) * 4 := by
  rw [← pow_succ]; congr 1; omega

lemma l11_child_iff (H k h v : ℕ) (hk : 0 < k) (hh : h < H) (c : Fin 4) (t : Fin (k * 4 ^ H)) :
    t ∈ nodeCoordinates H k (h + 1) (4 * v + c) ↔
      t ∈ nodeCoordinates H k h v ∧ t.val / (k * 4 ^ (H - (h + 1))) % 4 = c.val := by
  rw [l11_mem_node H k _ _ hk, l11_mem_node H k _ _ hk, l11_D H h hh, ← mul_assoc,
    show t.val / (k * 4 ^ (H - (h + 1)) * 4) = t.val / (k * 4 ^ (H - (h + 1))) / 4 from
      (Nat.div_div_eq_div_mul _ _ _).symm]
  have := c.isLt
  omega

lemma l11_sum_children (H k h v : ℕ) (hk : 0 < k) (hh : h < H) (F : Fin (k * 4 ^ H) → ℝ) :
    ∑ t ∈ nodeCoordinates H k h v, F t =
      ∑ c : Fin 4, ∑ t ∈ nodeCoordinates H k (h + 1) (4 * v + c), F t := by
  let g : Fin (k * 4 ^ H) → Fin 4 := fun t =>
    ⟨t.val / (k * 4 ^ (H - (h + 1))) % 4, Nat.mod_lt _ (by norm_num)⟩
  rw [← Finset.sum_fiberwise_of_maps_to (g := g) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr ?_ fun _ _ => rfl
  ext t
  rw [Finset.mem_filter, l11_child_iff H k h v hk hh c t]
  simp only [g, Fin.ext_iff]

lemma l11_card_node (H k h v : ℕ) (hh : h ≤ H) (hv : v < 4 ^ h) :
    (nodeCoordinates H k h v).card = k * 4 ^ (H - h) := by
  unfold nodeCoordinates
  rw [l11_card_Ico]
  · rw [show k * ((v + 1) * 4 ^ (H - h)) = k * (v * 4 ^ (H - h)) + k * 4 ^ (H - h) by ring]
    omega
  · have : (v + 1) * 4 ^ (H - h) ≤ 4 ^ h * 4 ^ (H - h) := Nat.mul_le_mul_right _ hv
    rw [← pow_add, Nat.add_sub_cancel' hh] at this
    exact Nat.mul_le_mul_left _ this

lemma l11_sum_fin_children (h : ℕ) (g : ℕ → ℝ) :
    ∑ u : Fin (4 ^ h), ∑ c : Fin 4, g (4 * u + c) = ∑ u : Fin (4 ^ (h + 1)), g u := by
  rw [← Fintype.sum_prod_type', ← (finProdFinEquiv.trans (finCongr (pow_succ 4 h).symm)).sum_comp]
  refine Fintype.sum_congr _ _ fun p => ?_
  simp [finProdFinEquiv]; ring_nf

lemma l11_e_bound {n : ℕ} (H k : ℕ) (hk : 0 < k) (hq : k * 4 ^ H ≤ n) (x : Fin (4 ^ H) → Bool)
    (W : Fin n → ℝ) (t : Fin (k * 4 ^ H)) : |l11e H k hq x W t| ≤ residualMax k x W / k := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  unfold l11e residualMax
  rw [abs_div, abs_of_pos hk']
  gcongr
  exact (norm_le_pi_norm (W - ContinualCounting.prefixSum
    (ContinualCounting.bitVec (expand n k x))) ⟨t.val, lt_of_lt_of_le t.isLt hq⟩)

lemma l11_lemma4 {d : ℕ} (v : Fin d → ℝ) (u u' : Finset (Fin d)) (hu' : u'.Nonempty)
    (hsub : u' ⊆ u) :
    |midProbe u' v - midProbe u v| ≤ (rangePotential u v - rangePotential u' v) / 2 := by
  have hu : u.Nonempty := hu'.mono hsub
  have h1 : u'.sup' hu' v ≤ u.sup' hu v := Finset.sup'_mono v hsub hu'
  have h2 : u.inf' hu v ≤ u'.inf' hu' v := Finset.inf'_mono v hsub hu'
  simp only [midProbe, rangePotential, coordinateMax, coordinateMin, hu, hu', dif_pos]
  rw [abs_le]; constructor <;> linarith

lemma l11_range_bounds {d : ℕ} (v : Fin d → ℝ) (u : Finset (Fin d)) (hu : u.Nonempty) (B : ℝ)
    (hB : ∀ t, |v t| ≤ B) : 0 ≤ rangePotential u v ∧ rangePotential u v ≤ 2 * B := by
  obtain ⟨t, ht⟩ := hu
  have hu : u.Nonempty := ⟨t, ht⟩
  have h1 : u.inf' hu v ≤ v t := Finset.inf'_le v ht
  have h2 : v t ≤ u.sup' hu v := Finset.le_sup' v ht
  have h3 : u.sup' hu v ≤ B := Finset.sup'_le _ _ fun s _ => (abs_le.1 (hB s)).2
  have h4 : -B ≤ u.inf' hu v := Finset.le_inf' _ _ fun s _ => (abs_le.1 (hB s)).1
  simp only [rangePotential, coordinateMax, coordinateMin, hu, dif_pos]
  constructor <;> linarith

lemma l11_mid_level (H k : ℕ) (hk : 0 < k) (e : Fin (k * 4 ^ H) → ℝ) (h v : ℕ) (hh : h < H)
    (hv : v < 4 ^ h) :
    |l11p H k .mid e h v 3 - l11p H k .mid e h v 1| + |l11p H k .mid e h v 2 - l11p H k .mid e h v 0|
      ≤ 2 * rangePotential (nodeCoordinates H k h v) e -
        (∑ c : Fin 4, rangePotential (nodeCoordinates H k (h + 1) (4 * v + c)) e) / 2 := by
  have hc : ∀ c : Fin 4, |l11p H k .mid e h v c - midProbe (nodeCoordinates H k h v) e| ≤
      (rangePotential (nodeCoordinates H k h v) e -
        rangePotential (nodeCoordinates H k (h + 1) (4 * v + c)) e) / 2 := by
    intro c
    apply l11_lemma4
    · exact l11_node_nonempty H k _ _ hk hh (by have := c.isLt; rw [pow_succ]; omega)
    · intro t ht; exact ((l11_child_iff H k h v hk hh c t).1 ht).1
  have h0 := hc 0; have h1 := hc 1; have h2 := hc 2; have h3 := hc 3
  simp only [Fin.sum_univ_four]
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two] at h0 h1 h2 h3 ⊢
  have a1 := abs_sub_le (l11p H k .mid e h v 3) (midProbe (nodeCoordinates H k h v) e)
    (l11p H k .mid e h v 1)
  have a2 := abs_sub_le (l11p H k .mid e h v 2) (midProbe (nodeCoordinates H k h v) e)
    (l11p H k .mid e h v 0)
  rw [abs_sub_comm (midProbe _ e)] at a1 a2
  unfold l11p probe at *
  simp only [add_zero, show ((3 : Fin 4) : ℕ) = 3 from rfl] at *
  linarith

lemma l11_D_real (H h : ℕ) (hh : h < H) : (4 : ℝ) ^ (H - h) = 4 ^ (H - (h + 1)) * 4 := by
  rw [← pow_succ]; congr 1; omega

lemma l11_mid_total {n : ℕ} (H k : ℕ) (hk : 0 < k) (hq : k * 4 ^ H ≤ n) (x : Fin (4 ^ H) → Bool)
    (W : Fin n → ℝ) :
    ∑ h ∈ Finset.range H, (4 ^ (H - h) : ℝ) * ∑ u : Fin (4 ^ h),
      (|l11p H k .mid (l11e H k hq x W) h u 3 - l11p H k .mid (l11e H k hq x W) h u 1| +
        |l11p H k .mid (l11e H k hq x W) h u 2 - l11p H k .mid (l11e H k hq x W) h u 0|) ≤
      4 ^ H * (4 * residualMax k x W / k) := by
  set e := l11e H k hq x W
  set R := residualMax k x W
  let ρ : ℕ → ℕ → ℝ := fun h v => rangePotential (nodeCoordinates H k h v) e
  let T : ℕ → ℝ := fun h => (4 : ℝ) ^ (H - h) * ∑ u : Fin (4 ^ h), ρ h u
  have hR := l11_e_bound H k hk hq x W
  have hρ : ∀ h ≤ H, ∀ v < 4 ^ h, 0 ≤ ρ h v ∧ ρ h v ≤ 2 * (R / k) := fun h hh v hv =>
    l11_range_bounds e _ (l11_node_nonempty H k h v hk hh hv) _ hR
  have step : ∀ h ∈ Finset.range H, (4 ^ (H - h) : ℝ) * ∑ u : Fin (4 ^ h),
      (|l11p H k .mid e h u 3 - l11p H k .mid e h u 1| +
        |l11p H k .mid e h u 2 - l11p H k .mid e h u 0|) ≤ 2 * (T h - T (h + 1)) := by
    intro h hh
    rw [Finset.mem_range] at hh
    have h1 : ∑ u : Fin (4 ^ h), (|l11p H k .mid e h u 3 - l11p H k .mid e h u 1| +
        |l11p H k .mid e h u 2 - l11p H k .mid e h u 0|) ≤
        ∑ u : Fin (4 ^ h), (2 * ρ h u - (∑ c : Fin 4, ρ (h + 1) (4 * u + c)) / 2) :=
      Finset.sum_le_sum fun u _ => l11_mid_level H k hk e h u hh u.isLt
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div,
      l11_sum_fin_children h (ρ (h + 1))] at h1
    have h4 : (0 : ℝ) ≤ 4 ^ (H - h) := by positivity
    have := mul_le_mul_of_nonneg_left h1 h4
    simp only [T]
    rw [l11_D_real H h hh] at this ⊢
    linarith
  have hT0 : T 0 ≤ 4 ^ H * (2 * (R / k)) := by
    have hs : ∑ u : Fin (4 ^ 0), ρ 0 u ≤ 2 * (R / k) := by
      calc ∑ u : Fin (4 ^ 0), ρ 0 u ≤ ∑ u : Fin (4 ^ 0), 2 * (R / k) :=
            Finset.sum_le_sum fun u _ => (hρ 0 (Nat.zero_le _) u u.isLt).2
        _ = _ := by simp
    simp only [T, Nat.sub_zero]
    gcongr
  have hTH : 0 ≤ T H := by
    simp only [T]
    exact mul_nonneg (by positivity)
      (Finset.sum_nonneg fun u _ => (hρ H le_rfl u u.isLt).1)
  calc _ ≤ ∑ h ∈ Finset.range H, 2 * (T h - T (h + 1)) := Finset.sum_le_sum step
    _ = 2 * (T 0 - T H) := by rw [← Finset.mul_sum, Finset.sum_range_sub']
    _ ≤ _ := by
      have : 4 * R / k = 2 * (2 * (R / k)) := by ring
      rw [this]; linarith

lemma l11_var_split {d : ℕ} (u : Finset (Fin d)) (hu : u.Nonempty) (e : Fin d → ℝ) (μ : ℝ) :
    ∑ t ∈ u, (e t - μ) ^ 2 =
      ∑ t ∈ u, (e t - meanProbe u e) ^ 2 + u.card * (meanProbe u e - μ) ^ 2 := by
  have hc : (u.card : ℝ) ≠ 0 := by exact_mod_cast hu.card_pos.ne'
  have h0 : ∑ t ∈ u, (e t - meanProbe u e) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, meanProbe]
    field_simp; ring
  have : ∀ t ∈ u, (e t - μ) ^ 2 = (e t - meanProbe u e) ^ 2 +
      2 * (meanProbe u e - μ) * (e t - meanProbe u e) + (meanProbe u e - μ) ^ 2 := by
    intro t _; ring
  rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    h0, Finset.sum_const, nsmul_eq_mul]
  ring

noncomputable def l11V (H k : ℕ) (e : Fin (k * 4 ^ H) → ℝ) (h v : ℕ) : ℝ :=
  ∑ t ∈ nodeCoordinates H k h v, (e t - meanProbe (nodeCoordinates H k h v) e) ^ 2

lemma l11_mean_level (H k : ℕ) (hk : 0 < k) (e : Fin (k * 4 ^ H) → ℝ) (h v : ℕ) (hh : h < H)
    (hv : v < 4 ^ h) :
    (k * 4 ^ (H - (h + 1)) : ℝ) *
      ((l11p H k .mean e h v 3 - l11p H k .mean e h v 1) ^ 2 +
        (l11p H k .mean e h v 2 - l11p H k .mean e h v 0) ^ 2) ≤
      2 * (l11V H k e h v - ∑ c : Fin 4, l11V H k e (h + 1) (4 * v + c)) := by
  set pv := meanProbe (nodeCoordinates H k h v) e
  have hsplit : l11V H k e h v = ∑ c : Fin 4, (l11V H k e (h + 1) (4 * v + c) +
      (k * 4 ^ (H - (h + 1)) : ℝ) * (l11p H k .mean e h v c - pv) ^ 2) := by
    rw [l11V, l11_sum_children H k h v hk hh]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hlt : 4 * v + c < 4 ^ (h + 1) := by have := c.isLt; rw [pow_succ]; omega
    rw [l11_var_split _ (l11_node_nonempty H k _ _ hk hh hlt), l11_card_node H k _ _ hh hlt]
    simp only [l11V, l11p, probe]; push_cast; ring
  rw [hsplit, ← Finset.sum_sub_distrib]
  simp only [add_sub_cancel_left, ← Finset.mul_sum, Fin.sum_univ_four]
  have hL : (0 : ℝ) ≤ k * 4 ^ (H - (h + 1)) := by positivity
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
    show ((3 : Fin 4) : ℕ) = 3 from rfl]
  have key : (l11p H k .mean e h v 3 - l11p H k .mean e h v 1) ^ 2 +
      (l11p H k .mean e h v 2 - l11p H k .mean e h v 0) ^ 2 ≤
      2 * ((l11p H k .mean e h v 0 - pv) ^ 2 + (l11p H k .mean e h v 1 - pv) ^ 2 +
        (l11p H k .mean e h v 2 - pv) ^ 2 + (l11p H k .mean e h v 3 - pv) ^ 2) := by
    nlinarith [sq_nonneg (l11p H k .mean e h v 3 + l11p H k .mean e h v 1 - 2 * pv),
      sq_nonneg (l11p H k .mean e h v 2 + l11p H k .mean e h v 0 - 2 * pv)]
  have := mul_le_mul_of_nonneg_left key hL
  linarith

lemma l11_mean_total {n : ℕ} (H k : ℕ) (hk : 0 < k) (hq : k * 4 ^ H ≤ n) (x : Fin (4 ^ H) → Bool)
    (W : Fin n → ℝ) :
    ∑ h ∈ Finset.range H, (4 ^ (H - h) : ℝ) * ∑ u : Fin (4 ^ h),
      ((l11p H k .mean (l11e H k hq x W) h u 3 - l11p H k .mean (l11e H k hq x W) h u 1) ^ 2 +
        (l11p H k .mean (l11e H k hq x W) h u 2 - l11p H k .mean (l11e H k hq x W) h u 0) ^ 2) ≤
      4 ^ H * (8 * residualMeanSquare H k hq x W / (k : ℝ) ^ 2) := by
  set e := l11e H k hq x W
  let U : ℕ → ℝ := fun h => ∑ u : Fin (4 ^ h), l11V H k e h u
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have step : ∀ h ∈ Finset.range H, (4 ^ (H - h) : ℝ) * ∑ u : Fin (4 ^ h),
      ((l11p H k .mean e h u 3 - l11p H k .mean e h u 1) ^ 2 +
        (l11p H k .mean e h u 2 - l11p H k .mean e h u 0) ^ 2) ≤ 8 / k * (U h - U (h + 1)) := by
    intro h hh
    rw [Finset.mem_range] at hh
    have h1 := Finset.sum_le_sum fun (u : Fin (4 ^ h)) (_ : u ∈ Finset.univ) =>
      l11_mean_level H k hk e h u hh u.isLt
    rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib,
      l11_sum_fin_children h (l11V H k e (h + 1))] at h1
    rw [l11_D_real H h hh]
    have e1 : (4 : ℝ) ^ (H - (h + 1)) * 4 = 4 / k * (k * 4 ^ (H - (h + 1))) := by
      field_simp
    rw [e1, mul_assoc]
    calc 4 / (k : ℝ) * ((k * 4 ^ (H - (h + 1))) * _) ≤ 4 / k * (2 * (U h - U (h + 1))) := by
          gcongr
      _ = _ := by ring
  have hUH : 0 ≤ U H := Finset.sum_nonneg fun u _ =>
    Finset.sum_nonneg fun t _ => sq_nonneg _
  have hU0 : U 0 ≤ ∑ t, (e t) ^ 2 := by
    have hV : ∀ v < 4 ^ 0, l11V H k e 0 v ≤ ∑ t, (e t) ^ 2 := by
      intro v hv
      have hne := l11_node_nonempty H k 0 v hk (Nat.zero_le _) hv
      have := l11_var_split _ hne e 0
      simp only [sub_zero] at this
      have h2 : ∑ t ∈ nodeCoordinates H k 0 v, (e t) ^ 2 ≤ ∑ t, (e t) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
      have h3 : 0 ≤ ((nodeCoordinates H k 0 v).card : ℝ) *
          (meanProbe (nodeCoordinates H k 0 v) e) ^ 2 := by positivity
      unfold l11V; linarith
    calc U 0 ≤ ∑ u : Fin (4 ^ 0), ∑ t, (e t) ^ 2 := Finset.sum_le_sum fun u _ => hV u u.isLt
      _ = _ := by simp
  have hE : ∑ t, (e t) ^ 2 = (k * 4 ^ H : ℝ) * residualMeanSquare H k hq x W / (k : ℝ) ^ 2 := by
    simp only [e, l11e, residualMeanSquare, div_pow, ← Finset.sum_div]
    push_cast
    field_simp
  calc _ ≤ ∑ h ∈ Finset.range H, 8 / k * (U h - U (h + 1)) := Finset.sum_le_sum step
    _ = 8 / k * (U 0 - U H) := by rw [← Finset.mul_sum, Finset.sum_range_sub']
    _ ≤ 8 / k * ∑ t, (e t) ^ 2 := by gcongr; linarith
    _ = _ := by rw [hE]; field_simp

theorem solution (n H k : ℕ) (hn : 1 ≤ n) (hH : 1 ≤ H) (hk : 1 ≤ k)
    (hq : k * 4 ^ H ≤ n) (a : ℝ) (ha : 1 < a)
    (x : Fin (4 ^ H) → Bool) (W : Fin n → ℝ) :
    ENNReal.ofReal (1 - 4 * a / Real.sqrt H -
        4 * residualMax k x W / ((k : ℝ) * H * (a - 1))) ≤
      uniformFinite (Fin (4 ^ H))
        {j | (H : ℝ) / 4 ≤ score H k a .mid j (shiftedResidual H k hq x W j)} ∧
    ENNReal.ofReal (1 - 4 * a / Real.sqrt H -
        8 * residualMeanSquare H k hq x W / ((k : ℝ) ^ 2 * H * (a - 1) ^ 2)) ≤
      uniformFinite (Fin (4 ^ H))
        {j | (H : ℝ) / 4 ≤ score H k a .mean j (shiftedResidual H k hq x W j)} := by
  have hk0 : 0 < k := hk
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk0
  have ha1 : 0 < a - 1 := by linarith
  have hHpos : (0 : ℝ) < H := by exact_mod_cast hH
  set e := l11e H k hq x W
  constructor
  · have hm := l11_main H k hk0 hH hq a ha .mid x W
      (fun h v => (|l11p H k .mid e h v 3 - l11p H k .mid e h v 1| +
        |l11p H k .mid e h v 2 - l11p H k .mid e h v 0|) / (4 * (a - 1)))
      (residualMax k x W / (k * (a - 1))) (fun h v => by positivity)
      (fun σ hσ h v => (l11_m_bound H k a ha .mid e σ hσ h v).1) (by
        have := l11_mid_total H k hk0 hq x W
        simp only [← Finset.sum_div, ← mul_div_assoc, ← Finset.sum_div]
        rw [div_le_iff₀ (by positivity)]
        calc _ ≤ 4 ^ H * (4 * residualMax k x W / k) := this
          _ = _ := by field_simp)
    have eq : 4 * residualMax k x W / ((k : ℝ) * H * (a - 1)) =
        4 * (residualMax k x W / (k * (a - 1))) / H := by field_simp
    rw [eq]; exact hm
  · have hm := l11_main H k hk0 hH hq a ha .mean x W
      (fun h v => ((l11p H k .mean e h v 3 - l11p H k .mean e h v 1) ^ 2 +
        (l11p H k .mean e h v 2 - l11p H k .mean e h v 0) ^ 2) / (4 * (a - 1) ^ 2))
      (2 * residualMeanSquare H k hq x W / ((k : ℝ) ^ 2 * (a - 1) ^ 2)) (fun h v => by positivity)
      (fun σ hσ h v => (l11_m_bound H k a ha .mean e σ hσ h v).2) (by
        have := l11_mean_total H k hk0 hq x W
        simp only [← Finset.sum_div, ← mul_div_assoc, ← Finset.sum_div]
        rw [div_le_iff₀ (by positivity)]
        calc _ ≤ 4 ^ H * (8 * residualMeanSquare H k hq x W / (k : ℝ) ^ 2) := this
          _ = _ := by field_simp; ring)
    have eq : 8 * residualMeanSquare H k hq x W / ((k : ℝ) ^ 2 * H * (a - 1) ^ 2) =
        4 * (2 * residualMeanSquare H k hq x W / ((k : ℝ) ^ 2 * (a - 1) ^ 2)) / H := by
      field_simp; ring
    rw [eq]; exact hm
