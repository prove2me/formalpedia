-- Prove2me | solution 1 for CaiZhuInfo.Matrix.layer_scale_entropy
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T00:53:23.505501+00:00
-- url     : https://prove2.me/submissions/cd8a0492-2b2c-4877-b4e4-9d3ace8bee10

import Mathlib
import Definitions.hex_75.hex_ed.Def_CaiZhuInfo_Matrix_LayerData

open MeasureTheory
open scoped Classical ENNReal

namespace CZ_LAY
open CaiZhuInfo.Matrix

variable {G : Type} (L : LayerData G)

noncomputable def qn (n : ℕ) : ℝ :=
  if h : n < L.length then mass L.Q (L.point ⟨n, h⟩) else 0

theorem qn_nonneg (n : ℕ) : 0 ≤ qn L n := by
  unfold qn; split_ifs
  · exact ENNReal.toReal_nonneg
  · exact le_rfl

theorem qn_anti {n k : ℕ} (h : n ≤ k) : qn L k ≤ qn L n := by
  unfold qn
  by_cases hk : k < L.length
  · have hn : n < L.length := lt_of_le_of_lt h hk
    rw [dif_pos hk, dif_pos hn]
    unfold mass
    apply ENNReal.toReal_mono (PMF.apply_ne_top _ _)
    exact L.decreasing ⟨n, hn⟩ ⟨k, hk⟩ h
  · rw [dif_neg hk]; exact qn_nonneg L n

theorem weight_eq (i : Fin L.length) :
    L.weight i = ((i.val + 1 : ℕ) : ℝ) * (qn L i.val - qn L (i.val + 1)) := by
  unfold LayerData.weight qn
  rw [dif_pos i.isLt]

theorem weight_nonneg (i : Fin L.length) : 0 ≤ L.weight i := by
  rw [weight_eq]
  exact mul_nonneg (Nat.cast_nonneg _) (by linarith [qn_anti L (Nat.le_succ i.val)])

theorem sum_mass_point : ∑ i : Fin L.length, mass L.Q (L.point i) = 1 := by
  have h1 : ∑' g, L.Q g = ∑ g ∈ Finset.univ.image L.point, L.Q g := by
    apply tsum_eq_sum
    intro g hg
    by_contra hne
    obtain ⟨i, hi⟩ := (L.covers g).1 hne
    exact hg (Finset.mem_image.2 ⟨i, Finset.mem_univ _, hi⟩)
  rw [PMF.tsum_coe, Finset.sum_image (fun a _ b _ h => L.injective h)] at h1
  unfold mass
  rw [← ENNReal.toReal_sum (fun i _ => PMF.apply_ne_top _ _), ← h1]
  rfl

theorem sum_qn : ∑ i ∈ Finset.range L.length, qn L i = 1 := by
  rw [← Fin.sum_univ_eq_sum_range (fun i => qn L i), ← sum_mass_point L]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold qn; rw [dif_pos i.isLt]

theorem qn_length : qn L L.length = 0 := by
  unfold qn; rw [dif_neg (lt_irrefl _)]

theorem abel_sum (q : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n, ((i + 1 : ℕ) : ℝ) * (q i - q (i + 1)) =
      ∑ i ∈ Finset.range n, q i - n * q n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    push_cast; ring

theorem tele_sum (q : ℕ → ℝ) (k n : ℕ) :
    ∑ i ∈ Finset.range n, (if k ≤ i then q i - q (i + 1) else 0) =
      if k ≤ n then q k - q n else 0 := by
  induction n with
  | zero =>
    by_cases hk : k = 0
    · subst hk; simp
    · simp; intro h; omega
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases h1 : k ≤ n
    · rw [if_pos h1, if_pos h1, if_pos (by omega)]; ring
    · rw [if_neg h1, if_neg h1]
      by_cases h2 : k = n + 1
      · rw [if_pos (by omega)]; subst h2; ring
      · rw [if_neg (by omega)]; ring

theorem sum_weight : ∑ i, L.weight i = 1 := by
  have := abel_sum (qn L) L.length
  rw [qn_length, mul_zero, sub_zero, sum_qn] at this
  rw [← this, ← Fin.sum_univ_eq_sum_range (fun i => ((i + 1 : ℕ) : ℝ) * (qn L i - qn L (i + 1)))]
  exact Finset.sum_congr rfl fun i _ => weight_eq L i

theorem mem_layer_point (i k : Fin L.length) : L.point k ∈ L.layer i ↔ k ≤ i := by
  unfold LayerData.layer
  constructor
  · intro h
    obtain ⟨j, hj, hjk⟩ := Finset.mem_image.1 h
    rw [L.injective hjk] at hj
    simpa using hj
  · intro h
    exact Finset.mem_image.2 ⟨k, by simpa using h, rfl⟩

theorem weight_layerMass_point (i k : Fin L.length) :
    L.weight i * L.layerMass i (L.point k) =
      if k.val ≤ i.val then qn L i.val - qn L (i.val + 1) else 0 := by
  unfold LayerData.layerMass
  rw [weight_eq]
  by_cases h : k ≤ i
  · rw [if_pos ((mem_layer_point L i k).2 h), if_pos (Fin.le_def.1 h)]
    have : ((i.val + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  · rw [if_neg (fun h' => h ((mem_layer_point L i k).1 h')), if_neg (fun h' => h (Fin.le_def.2 h'))]
    ring

theorem mass_point_eq (k : Fin L.length) :
    mass L.Q (L.point k) = ∑ i, L.weight i * L.layerMass i (L.point k) := by
  simp_rw [weight_layerMass_point]
  rw [Fin.sum_univ_eq_sum_range (fun i => if k.val ≤ i then qn L i - qn L (i + 1) else 0),
    tele_sum, if_pos k.isLt.le, qn_length, sub_zero]
  unfold qn; rw [dif_pos k.isLt]

theorem decomposition :
    (∀ i, 0 ≤ L.weight i) ∧ (∑ i, L.weight i) = 1 ∧
    ∀ g, mass L.Q g = ∑ i, L.weight i * L.layerMass i g := by
  refine ⟨weight_nonneg L, sum_weight L, fun g => ?_⟩
  by_cases hg : ∃ k, L.point k = g
  · obtain ⟨k, rfl⟩ := hg
    exact mass_point_eq L k
  · have h0 : L.Q g = 0 := by
      by_contra h; exact hg ((L.covers g).1 h)
    have hm : mass L.Q g = 0 := by unfold mass; rw [h0]; rfl
    rw [hm]
    symm
    apply Finset.sum_eq_zero
    intro i _
    unfold LayerData.layerMass
    rw [if_neg, mul_zero]
    intro hmem
    unfold LayerData.layer at hmem
    obtain ⟨j, _, hj⟩ := Finset.mem_image.1 hmem
    exact hg ⟨j, hj⟩


theorem gibbs {ι : Type} [Fintype ι] (q s : ι → ℝ) (hq : ∀ k, 0 ≤ q k) (hs : ∀ k, 0 ≤ s k)
    (hq1 : ∑ k, q k = 1) (hs1 : ∑ k, s k ≤ 1) (hpos : ∀ k, 0 < q k → 0 < s k) :
    ∑ k, q k * (-Real.log (q k)) ≤ ∑ k, q k * (-Real.log (s k)) := by
  have key : ∀ k, q k * (Real.log (s k) - Real.log (q k)) ≤ s k - q k := by
    intro k
    rcases (hq k).lt_or_eq with h | h
    · have hsk := hpos k h
      have := Real.log_le_sub_one_of_pos (div_pos hsk h)
      rw [Real.log_div hsk.ne' h.ne'] at this
      have h2 : q k * (Real.log (s k) - Real.log (q k)) ≤ q k * (s k / q k - 1) :=
        mul_le_mul_of_nonneg_left this h.le
      have e : q k * (s k / q k - 1) = s k - q k := by field_simp
      linarith
    · rw [← h]; simp [hs k]
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => key k
  rw [Finset.sum_sub_distrib] at hsum
  have : ∑ k, q k * (-Real.log (q k)) - ∑ k, q k * (-Real.log (s k)) =
      ∑ k, q k * (Real.log (s k) - Real.log (q k)) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ => by ring
  linarith

theorem log2_bound (j n : ℕ) (hj : j < n) : Nat.log2 (j + 1) < n + 1 := by
  rw [Nat.log2_lt (by omega)]
  exact lt_of_le_of_lt (by omega : j + 1 ≤ n)
    (lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ n)))

theorem lt_pow_log2 (j : ℕ) : j + 1 < 2 ^ (Nat.log2 (j + 1) + 1) :=
  (Nat.log2_lt (by omega)).1 (Nat.lt_succ_self _)

theorem swap_sum (c : Fin L.length → ℝ) :
    ∑ r : Fin (L.length + 1), ∑ j : Fin L.length,
      (if Nat.log2 (j.val + 1) = r.val then c j else 0) = ∑ j, c j := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single (⟨Nat.log2 (j.val + 1), log2_bound j.val L.length j.isLt⟩ :
    Fin (L.length + 1))]
  · simp
  · intro b _ hb
    rw [if_neg]
    intro h; apply hb; ext; exact h.symm
  · intro h; exact absurd (Finset.mem_univ _) h

noncomputable def rho (r : Fin (L.length + 1)) (k : Fin L.length) : ℝ :=
  ∑ j : Fin L.length, if Nat.log2 (j.val + 1) = r.val then
    (if k ≤ j then L.weight j / ((j.val + 1 : ℕ) : ℝ) else 0) else 0

theorem rho_nonneg (r k) : 0 ≤ rho L r k := by
  unfold rho
  refine Finset.sum_nonneg fun j _ => ?_
  split_ifs
  · exact div_nonneg (weight_nonneg L j) (Nat.cast_nonneg _)
  all_goals exact le_rfl

theorem sum_r_rho (k : Fin L.length) : ∑ r, rho L r k = mass L.Q (L.point k) := by
  unfold rho
  rw [swap_sum L (fun j => if k ≤ j then L.weight j / ((j.val + 1 : ℕ) : ℝ) else 0),
    mass_point_eq]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold LayerData.layerMass
  by_cases h : k ≤ j
  · rw [if_pos h, if_pos ((mem_layer_point L j k).2 h)]; ring
  · rw [if_neg h, if_neg (fun h' => h ((mem_layer_point L j k).1 h')), mul_zero]

theorem card_le_j (j : Fin L.length) :
    (Finset.univ.filter fun k : Fin L.length => k ≤ j).card = j.val + 1 := by
  have : (Finset.univ.filter fun k : Fin L.length => k ≤ j) = Finset.Iic j := by
    ext k; simp
  rw [this, Fin.card_Iic]

theorem sum_k_rho (r : Fin (L.length + 1)) : ∑ k, rho L r k = L.scaleMass r := by
  unfold rho LayerData.scaleMass
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : Nat.log2 (j.val + 1) = r.val
  · simp only [if_pos h]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, card_le_j,
      nsmul_eq_mul]
    have : ((j.val + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  · simp [h]

theorem scaleMass_nonneg (r) : 0 ≤ L.scaleMass r := by
  unfold LayerData.scaleMass
  exact Finset.sum_nonneg fun j _ => by split_ifs; exacts [weight_nonneg L j, le_rfl]

theorem sum_scaleMass : ∑ r, L.scaleMass r = 1 := by
  unfold LayerData.scaleMass
  rw [swap_sum L (fun j => L.weight j), sum_weight]

theorem rho_zero (r k) (hk : ¬ k.val < 2 ^ (r.val + 1)) : rho L r k = 0 := by
  unfold rho
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases h : Nat.log2 (j.val + 1) = r.val
  · rw [if_pos h, if_neg]
    intro hkj
    apply hk
    have := lt_pow_log2 j.val
    rw [h] at this
    have : k.val ≤ j.val := hkj
    omega
  · rw [if_neg h]

noncomputable def sfun (k : Fin L.length) : ℝ :=
  ∑ r : Fin (L.length + 1),
    L.scaleMass r / 2 ^ (r.val + 1) * (if k.val < 2 ^ (r.val + 1) then 1 else 0)

theorem sfun_nonneg (k) : 0 ≤ sfun L k :=
  Finset.sum_nonneg fun r _ => mul_nonneg (div_nonneg (scaleMass_nonneg L r) (by positivity))
    (by split_ifs <;> norm_num)

theorem card_lt_N (N : ℕ) : ((Finset.univ.filter fun k : Fin L.length => k.val < N).card : ℝ) ≤ N := by
  have : (Finset.univ.filter fun k : Fin L.length => k.val < N).card ≤ (Finset.range N).card := by
    apply Finset.card_le_card_of_injOn (fun k => k.val)
    · intro k hk; simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hk
      simp only [Finset.coe_range, Set.mem_Iio]; exact hk.2
    · intro a _ b _ h; exact Fin.ext h
  rw [Finset.card_range] at this
  exact_mod_cast this

theorem sum_sfun : ∑ k, sfun L k ≤ 1 := by
  unfold sfun
  rw [Finset.sum_comm]
  refine le_trans (Finset.sum_le_sum fun r _ => ?_) (le_of_eq (sum_scaleMass L))
  rw [← Finset.mul_sum, Finset.sum_boole]
  have h2 : (0 : ℝ) < 2 ^ (r.val + 1) := by positivity
  have hc := card_lt_N L (2 ^ (r.val + 1))
  push_cast at hc
  calc L.scaleMass r / 2 ^ (r.val + 1) *
        ((Finset.univ.filter fun k : Fin L.length => k.val < 2 ^ (r.val + 1)).card : ℝ)
      ≤ L.scaleMass r / 2 ^ (r.val + 1) * 2 ^ (r.val + 1) :=
        mul_le_mul_of_nonneg_left hc (div_nonneg (scaleMass_nonneg L r) h2.le)
    _ = L.scaleMass r := by field_simp

theorem sfun_ge (r k) (h : 0 < rho L r k) :
    0 < L.scaleMass r ∧ L.scaleMass r / 2 ^ (r.val + 1) ≤ sfun L k := by
  have hk : k.val < 2 ^ (r.val + 1) := by
    by_contra hk; rw [rho_zero L r k hk] at h; exact lt_irrefl _ h
  have hle : rho L r k ≤ L.scaleMass r := by
    rw [← sum_k_rho]
    exact Finset.single_le_sum (fun k _ => rho_nonneg L r k) (Finset.mem_univ k)
  refine ⟨lt_of_lt_of_le h hle, ?_⟩
  have := Finset.single_le_sum (f := fun r' : Fin (L.length + 1) =>
    L.scaleMass r' / 2 ^ (r'.val + 1) * (if k.val < 2 ^ (r'.val + 1) then 1 else 0))
    (fun r' _ => mul_nonneg (div_nonneg (scaleMass_nonneg L r') (by positivity))
      (by split_ifs <;> norm_num)) (Finset.mem_univ r)
  simp only [if_pos hk, mul_one] at this
  exact this

theorem term_bound (r k) :
    rho L r k * (-Real.log (sfun L k)) ≤
      rho L r k * (-Real.log (L.scaleMass r) + (r.val + 1) * Real.log 2) := by
  rcases (rho_nonneg L r k).lt_or_eq with h | h
  · apply mul_le_mul_of_nonneg_left _ h.le
    obtain ⟨hp, hs⟩ := sfun_ge L r k h
    have h2 : (0 : ℝ) < 2 ^ (r.val + 1) := by positivity
    have hpos : 0 < L.scaleMass r / 2 ^ (r.val + 1) := div_pos hp h2
    have := Real.log_le_log hpos hs
    rw [Real.log_div hp.ne' h2.ne', Real.log_pow] at this
    push_cast at this
    linarith
  · rw [← h]; simp

theorem entropy_eq {ι : Type} [Fintype ι] (f : ι → ℝ) :
    FuchsVdGraaf.entropy f = (∑ k, f k * (-Real.log (f k))) / Real.log 2 := by
  unfold FuchsVdGraaf.entropy Real.logb
  rw [Finset.sum_div, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem scale_entropy :
    L.supportEntropy ≤ FuchsVdGraaf.entropy L.scaleMass + L.scaleMean + 1 := by
  have hq0 : ∀ k, 0 ≤ mass L.Q (L.point k) := fun k => ENNReal.toReal_nonneg
  have hq1 : ∑ k, mass L.Q (L.point k) = 1 := sum_mass_point L
  have hpos : ∀ k, 0 < mass L.Q (L.point k) → 0 < sfun L k := by
    intro k hk
    have : ∑ _r : Fin (L.length + 1), (0 : ℝ) < ∑ r, rho L r k := by
      rw [sum_r_rho, Finset.sum_const_zero]; exact hk
    obtain ⟨r, _, hr⟩ := Finset.exists_lt_of_sum_lt this
    obtain ⟨hp, hs⟩ := sfun_ge L r k hr
    exact lt_of_lt_of_le (div_pos hp (by positivity)) hs
  have hg := gibbs (fun k => mass L.Q (L.point k)) (sfun L) hq0 (sfun_nonneg L) hq1
    (sum_sfun L) hpos
  have h2 : ∑ k, mass L.Q (L.point k) * (-Real.log (sfun L k)) ≤
      ∑ r, L.scaleMass r * (-Real.log (L.scaleMass r)) +
        Real.log 2 * ∑ r : Fin (L.length + 1), L.scaleMass r * ((r.val : ℝ) + 1) := by
    calc ∑ k, mass L.Q (L.point k) * (-Real.log (sfun L k))
        = ∑ k, ∑ r, rho L r k * (-Real.log (sfun L k)) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← sum_r_rho, Finset.sum_mul]
      _ ≤ ∑ k, ∑ r, rho L r k * (-Real.log (L.scaleMass r) + (r.val + 1) * Real.log 2) :=
          Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun r _ => term_bound L r k
      _ = ∑ r, L.scaleMass r * (-Real.log (L.scaleMass r) + (r.val + 1) * Real.log 2) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [← Finset.sum_mul, sum_k_rho]
      _ = _ := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun r _ => by ring
  have hmean : ∑ r : Fin (L.length + 1), L.scaleMass r * ((r.val : ℝ) + 1) = L.scaleMean + 1 := by
    have e : ∑ r : Fin (L.length + 1), L.scaleMass r * ((r.val : ℝ) + 1) =
        ∑ r : Fin (L.length + 1), L.scaleMass r * (r.val : ℝ) + ∑ r, L.scaleMass r := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun r _ => by ring
    rw [e, sum_scaleMass]
    rfl
  rw [hmean] at h2
  unfold LayerData.supportEntropy
  rw [entropy_eq, entropy_eq]
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_add' _ _ _ hl.ne', div_add' _ _ _ hl.ne', div_le_div_iff_of_pos_right hl]
  linarith

end CZ_LAY

open CaiZhuInfo.Matrix in
theorem solution {G : Type} [Group G] (L : LayerData G) :
    L.supportEntropy ≤ FuchsVdGraaf.entropy L.scaleMass + L.scaleMean + 1 :=
  CZ_LAY.scale_entropy L
