-- Prove2me | solution 1 for MuonLastIterate110.Stochastic.lemma_c_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:39:04.944576+00:00
-- url     : https://prove2.me/submissions/3227dbe4-d967-4c68-ba77-ebe97d4c4b6b

import Mathlib
import Definitions.hex_af.hex_fd.Def_MuonLastIterate110_Stochastic_Muon

open Filter

namespace MuonLastIterate110.Stochastic.C4

lemma beta_facts (α₀ q : ℝ) (hα₀ : 0 < α₀) (hα₀' : α₀ ≤ 1) (hq : 0 < q) (β : ℕ → ℝ)
    (hβ : ∀ t : ℕ, 1 ≤ t → β t = 1 - α₀ * (t : ℝ) ^ (-q)) (j : ℕ) (hj : 1 ≤ j) :
    0 ≤ β j ∧ β j < 1 ∧ 0 < 1 - β j ∧ 1 - β j ≤ 1 := by
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
  have h1 : (j:ℝ) ^ (-q) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hj' (by linarith)
  have h2 : 0 < (j:ℝ) ^ (-q) := Real.rpow_pos_of_pos (by linarith) _
  rw [hβ j hj]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

lemma memProd_le (α₀ q : ℝ) (hα₀ : 0 < α₀) (hα₀' : α₀ ≤ 1) (hq : 0 < q) (β : ℕ → ℝ)
    (hβ : ∀ t : ℕ, 1 ≤ t → β t = 1 - α₀ * (t : ℝ) ^ (-q)) (s t : ℕ) (hs : 1 ≤ s) (ht : 1 ≤ t) :
    0 ≤ memProd β s t ∧ memProd β s t ≤ Real.exp (-(α₀ * (t:ℝ) ^ (-q))) ^ (t + 1 - s) := by
  unfold memProd
  constructor
  · apply Finset.prod_nonneg; intro j hj; rw [Finset.mem_Icc] at hj
    exact (beta_facts α₀ q hα₀ hα₀' hq β hβ j (by omega)).1
  · rw [← Nat.card_Icc s t, ← Finset.prod_const]
    apply Finset.prod_le_prod
    · intro j hj; rw [Finset.mem_Icc] at hj
      exact (beta_facts α₀ q hα₀ hα₀' hq β hβ j (by omega)).1
    · intro j hj; rw [Finset.mem_Icc] at hj
      have hj1 : 1 ≤ j := by omega
      rw [hβ j hj1]
      have hjr : (1:ℝ) ≤ j := by exact_mod_cast hj1
      have hjt : (j:ℝ) ≤ t := by exact_mod_cast hj.2
      have h3 : (t:ℝ) ^ (-q) ≤ (j:ℝ) ^ (-q) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) hjt (by linarith)
      have := Real.add_one_le_exp (-(α₀ * (t:ℝ) ^ (-q)))
      nlinarith

lemma geom_Icc (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) (t : ℕ) :
    ∑ s ∈ Finset.Icc 1 t, r ^ (t - s) ≤ 1 / (1 - r) := by
  have h1r : 0 < 1 - r := by linarith
  induction t with
  | zero => rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity
  | succ t ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have : ∑ s ∈ Finset.Icc 1 t, r ^ (t + 1 - s) = r * ∑ s ∈ Finset.Icc 1 t, r ^ (t - s) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro s hs; rw [Finset.mem_Icc] at hs
      rw [← pow_succ']; congr 1; omega
    rw [this, Nat.sub_self, pow_zero]
    have h2 : r * ∑ s ∈ Finset.Icc 1 t, r ^ (t - s) ≤ r * (1 / (1 - r)) :=
      mul_le_mul_of_nonneg_left ih hr0
    have e : r * (1 / (1 - r)) + 1 = 1 / (1 - r) := by field_simp; ring
    linarith

lemma inv_one_sub_exp_le (x : ℝ) (hx : 0 < x) : 1 / (1 - Real.exp (-x)) ≤ 1 + 1 / x := by
  have h1 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
  have h2 := Real.add_one_le_exp x
  have hpos : 0 < Real.exp (-x) := Real.exp_pos _
  have h3 : Real.exp (-x) ≤ 1 / (1 + x) := by rw [le_div_iff₀ (by linarith)]; nlinarith
  have h4 : x / (1 + x) ≤ 1 - Real.exp (-x) := by
    have : 1 / (1 + x) = 1 - x / (1 + x) := by field_simp; ring
    linarith
  have h5 : 0 < x / (1 + x) := by positivity
  calc 1 / (1 - Real.exp (-x)) ≤ 1 / (x / (1 + x)) := one_div_le_one_div_of_le h5 h4
    _ = 1 + 1 / x := by field_simp; ring

lemma eventually_rpow_exp_le (A c b : ℝ) (hc : 0 < c) (hb : 0 < b) :
    ∀ᶠ t : ℕ in atTop, (t:ℝ) ^ A * Real.exp (-c * (t:ℝ) ^ b) ≤ 1 := by
  have h1 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (A / b) c hc
  have h2 : Tendsto (fun t : ℕ => ((t:ℝ) ^ b)) atTop atTop :=
    (tendsto_rpow_atTop hb).comp tendsto_natCast_atTop_atTop
  have h3 := (h1.comp h2).eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))
  filter_upwards [h3] with t ht
  simp only [Function.comp] at ht
  have : ((t:ℝ) ^ b) ^ (A / b) = (t:ℝ) ^ A := by
    rw [← Real.rpow_mul (Nat.cast_nonneg _)]; congr 1; field_simp
  rw [this] at ht; linarith

lemma rpow_one_sub (t q : ℝ) (ht : 0 < t) : t ^ (1 - q) = t * t ^ (-q) := by
  rw [show 1 - q = 1 + (-q) by ring, Real.rpow_add ht, Real.rpow_one]

lemma exp_pow_eq (x : ℝ) (k : ℕ) : Real.exp (-x) ^ k = Real.exp (-(x * k)) := by
  rw [← Real.exp_nat_mul]; congr 1; ring

end MuonLastIterate110.Stochastic.C4

open MuonLastIterate110.Stochastic MuonLastIterate110.Stochastic.C4 in
theorem solution (α₀ q η₀ p : ℝ) (hα₀ : 0 < α₀) (hα₀' : α₀ ≤ 1) (hq : 0 < q) (hq' : q < 1)
    (hη₀ : 0 < η₀) (hp : 0 < p) (β η : ℕ → ℝ)
    (hβ : ∀ t : ℕ, 1 ≤ t → β t = 1 - α₀ * (t : ℝ) ^ (-q))
    (hη : ∀ t : ℕ, 1 ≤ t → η t = η₀ * (t : ℝ) ^ (-p)) :
    (∃ c : ℝ, 0 < c ∧ ∃ K : ℝ, ∀ᶠ t : ℕ in atTop,
        memProd β 1 t ≤ K * Real.exp (-c * (t : ℝ) ^ (1 - q))) ∧
    (∃ K : ℝ, ∀ᶠ t : ℕ in atTop,
        ∑ s ∈ Finset.Icc 2 t, memProd β s t * η (s - 1) ≤ K * (t : ℝ) ^ (q - p)) ∧
    (∃ K : ℝ, ∀ᶠ t : ℕ in atTop,
        ∑ s ∈ Finset.Icc 1 t, (1 - β s) ^ 2 * memProd β (s + 1) t ^ 2 ≤ K * (t : ℝ) ^ (-q)) := by
  -- common facts for t ≥ 1
  have hx : ∀ t : ℕ, 1 ≤ t → 0 < α₀ * (t:ℝ) ^ (-q) ∧ α₀ * (t:ℝ) ^ (-q) ≤ 1 := by
    intro t ht
    have h := beta_facts α₀ q hα₀ hα₀' hq β hβ t ht
    rw [hβ t ht] at h; constructor <;> linarith [h.2.2.1, h.2.2.2]
  refine ⟨⟨α₀, hα₀, 1, ?_⟩, ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop 1] with t ht
    have h := (memProd_le α₀ q hα₀ hα₀' hq β hβ 1 t le_rfl ht).2
    rw [exp_pow_eq] at h
    have htr : (0:ℝ) < t := by exact_mod_cast ht
    rw [one_mul, rpow_one_sub _ _ htr]
    convert h using 2
    push_cast; ring
  · -- (C.14)
    set C4c : ℝ := (1/4 : ℝ) ^ (-p) with hC4c
    refine ⟨η₀ + η₀ * C4c * (1 + 1 / α₀), ?_⟩
    filter_upwards [eventually_ge_atTop 1,
      eventually_rpow_exp_le (1 + p - q) (α₀ / 2) (1 - q) (by linarith) (by linarith)] with t ht hE
    have htr : (1:ℝ) ≤ t := by exact_mod_cast ht
    have ht0 : (0:ℝ) < t := by linarith
    obtain ⟨hx0, hx1⟩ := hx t ht
    set x := α₀ * (t:ℝ) ^ (-q) with hxdef
    set r := Real.exp (-x) with hr
    set E := Real.exp (-(α₀ / 2) * (t:ℝ) ^ (1 - q)) with hEdef
    have hr0 : 0 ≤ r := (Real.exp_pos _).le
    have hr1 : r < 1 := by rw [hr]; exact Real.exp_lt_one_iff.mpr (by linarith)
    have hC4pos : 0 < C4c := Real.rpow_pos_of_pos (by norm_num) _
    have htp : 0 < (t:ℝ) ^ (-p) := Real.rpow_pos_of_pos ht0 _
    -- pointwise bound
    have hpt : ∀ s ∈ Finset.Icc 2 t,
        memProd β s t * η (s - 1) ≤ η₀ * E + η₀ * C4c * (t:ℝ) ^ (-p) * r ^ (t - s) := by
      intro s hs
      rw [Finset.mem_Icc] at hs
      obtain ⟨hR0, hR⟩ := memProd_le α₀ q hα₀ hα₀' hq β hβ s t (by omega) ht
      have hR' : memProd β s t ≤ r ^ (t - s) := by
        refine hR.trans ?_
        exact pow_le_pow_of_le_one hr0 hr1.le (by omega)
      have hs1 : 1 ≤ s - 1 := by omega
      have hcast : ((s - 1 : ℕ) : ℝ) = (s:ℝ) - 1 := by push_cast [Nat.cast_sub (by omega : 1 ≤ s)]; ring
      have hsr : (1:ℝ) ≤ ((s - 1 : ℕ) : ℝ) := by exact_mod_cast hs1
      rw [hη _ hs1]
      have hηle : (((s - 1 : ℕ) : ℝ)) ^ (-p) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hsr (by linarith)
      have hηpos : 0 < (((s - 1 : ℕ) : ℝ)) ^ (-p) := Real.rpow_pos_of_pos (by linarith) _
      have hrpow : 0 ≤ r ^ (t - s) := pow_nonneg hr0 _
      have hE0 : 0 ≤ E := (Real.exp_pos _).le
      by_cases h2 : 2 * s ≤ t
      · have hrE : r ^ (t - s) ≤ E := by
          rw [hr, exp_pow_eq, hEdef]
          apply Real.exp_le_exp.mpr
          have hc : ((t - s : ℕ) : ℝ) = (t:ℝ) - s := by push_cast [Nat.cast_sub (by omega : s ≤ t)]; ring
          have h2r : 2 * (s:ℝ) ≤ t := by exact_mod_cast h2
          rw [hc, rpow_one_sub _ _ ht0]
          have : x * ((t:ℝ) - s) ≥ x * (t / 2) := mul_le_mul_of_nonneg_left (by linarith) hx0.le
          rw [hxdef] at this
          nlinarith
        have : memProd β s t * (η₀ * ((s - 1 : ℕ) : ℝ) ^ (-p)) ≤ E * η₀ := by
          apply mul_le_mul (hR'.trans hrE) _ (by positivity) hE0
          nlinarith
        have : 0 ≤ η₀ * C4c * (t:ℝ) ^ (-p) * r ^ (t - s) := by positivity
        nlinarith
      · push Not at h2
        have h4 : (t:ℝ) * (1/4) ≤ ((s - 1 : ℕ) : ℝ) := by
          rw [hcast]
          have : (t:ℝ) + 1 ≤ 2 * s := by exact_mod_cast h2
          have : (2:ℝ) ≤ s := by exact_mod_cast hs.1
          linarith
        have hpow : (((s - 1 : ℕ) : ℝ)) ^ (-p) ≤ (t:ℝ) ^ (-p) * C4c := by
          rw [hC4c, ← Real.mul_rpow ht0.le (by norm_num)]
          exact Real.rpow_le_rpow_of_nonpos (by positivity) h4 (by linarith)
        have : memProd β s t * (η₀ * ((s - 1 : ℕ) : ℝ) ^ (-p))
            ≤ r ^ (t - s) * (η₀ * ((t:ℝ) ^ (-p) * C4c)) := by
          apply mul_le_mul hR' _ (by positivity) hrpow
          exact mul_le_mul_of_nonneg_left hpow hη₀.le
        have : 0 ≤ η₀ * E := by positivity
        nlinarith
    have hsum := Finset.sum_le_sum hpt
    rw [Finset.sum_add_distrib, Finset.sum_const, ← Finset.mul_sum, Nat.card_Icc,
      nsmul_eq_mul] at hsum
    have hgeom : ∑ s ∈ Finset.Icc 2 t, r ^ (t - s) ≤ 1 + 1 / x := by
      refine le_trans ?_ ((geom_Icc r hr0 hr1 t).trans ?_)
      · apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro s hs; rw [Finset.mem_Icc] at hs ⊢; omega
        · intro _ _ _; exact pow_nonneg hr0 _
      · exact inv_one_sub_exp_le x hx0
    have hcard : ((t + 1 - 2 : ℕ) : ℝ) ≤ t := by
      have : t + 1 - 2 ≤ t := by omega
      exact_mod_cast this
    -- bound pieces
    have hE' : (t:ℝ) * E ≤ (t:ℝ) ^ (q - p) := by
      have e1 : (t:ℝ) = (t:ℝ) ^ (1 + p - q) * (t:ℝ) ^ (q - p) := by
        rw [← Real.rpow_add ht0]; norm_num
      have hpos : 0 < (t:ℝ) ^ (q - p) := Real.rpow_pos_of_pos ht0 _
      calc (t:ℝ) * E = ((t:ℝ) ^ (1 + p - q) * E) * (t:ℝ) ^ (q - p) := by
            conv_lhs => rw [e1]
            ring
        _ ≤ 1 * (t:ℝ) ^ (q - p) := mul_le_mul_of_nonneg_right hE hpos.le
        _ = _ := one_mul _
    have hp1 : (t:ℝ) ^ (-p) ≤ (t:ℝ) ^ (q - p) :=
      Real.rpow_le_rpow_of_exponent_le htr (by linarith)
    have hp2 : (t:ℝ) ^ (-p) * (1 / x) = (t:ℝ) ^ (q - p) / α₀ := by
      rw [hxdef, show -p = (q - p) + (-q) by ring, Real.rpow_add ht0]
      have : 0 < (t:ℝ) ^ (-q) := Real.rpow_pos_of_pos ht0 _
      field_simp
    have hE0 : 0 ≤ E := (Real.exp_pos _).le
    have hsum2 : ∑ s ∈ Finset.Icc 2 t, memProd β s t * η (s - 1)
        ≤ η₀ * ((t:ℝ) * E) + η₀ * C4c * ((t:ℝ) ^ (-p) + (t:ℝ) ^ (-p) * (1 / x)) := by
      refine hsum.trans ?_
      have a1 : ((t + 1 - 2 : ℕ) : ℝ) * (η₀ * E) ≤ η₀ * ((t:ℝ) * E) := by
        calc ((t + 1 - 2 : ℕ) : ℝ) * (η₀ * E) ≤ (t:ℝ) * (η₀ * E) :=
              mul_le_mul_of_nonneg_right hcard (by positivity)
          _ = η₀ * ((t:ℝ) * E) := by ring
      have a2 : η₀ * C4c * (t:ℝ) ^ (-p) * ∑ s ∈ Finset.Icc 2 t, r ^ (t - s)
          ≤ η₀ * C4c * (t:ℝ) ^ (-p) * (1 + 1 / x) :=
        mul_le_mul_of_nonneg_left hgeom (by positivity)
      have : η₀ * C4c * (t:ℝ) ^ (-p) * (1 + 1 / x)
          = η₀ * C4c * ((t:ℝ) ^ (-p) + (t:ℝ) ^ (-p) * (1 / x)) := by ring
      linarith
    rw [hp2] at hsum2
    refine hsum2.trans ?_
    have hpos : 0 < (t:ℝ) ^ (q - p) := Real.rpow_pos_of_pos ht0 _
    have : η₀ * C4c * ((t:ℝ) ^ (-p) + (t:ℝ) ^ (q - p) / α₀)
        ≤ η₀ * C4c * ((t:ℝ) ^ (q - p) + (t:ℝ) ^ (q - p) / α₀) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
    have e2 : (η₀ + η₀ * C4c * (1 + 1 / α₀)) * (t:ℝ) ^ (q - p)
        = η₀ * (t:ℝ) ^ (q - p) + η₀ * C4c * ((t:ℝ) ^ (q - p) + (t:ℝ) ^ (q - p) / α₀) := by
      field_simp
    rw [e2]
    have : η₀ * ((t:ℝ) * E) ≤ η₀ * (t:ℝ) ^ (q - p) := mul_le_mul_of_nonneg_left hE' hη₀.le
    linarith
  · -- (C.15)
    set C2 : ℝ := (1/2 : ℝ) ^ (-q) with hC2
    refine ⟨1 + 2 * C2 ^ 2 * α₀, ?_⟩
    filter_upwards [eventually_ge_atTop 1,
      eventually_rpow_exp_le (1 + q) α₀ (1 - q) hα₀ (by linarith)] with t ht hE
    have htr : (1:ℝ) ≤ t := by exact_mod_cast ht
    have ht0 : (0:ℝ) < t := by linarith
    obtain ⟨hx0, hx1⟩ := hx t ht
    set x := α₀ * (t:ℝ) ^ (-q) with hxdef
    set r := Real.exp (-x) with hr
    have hr0 : 0 ≤ r := (Real.exp_pos _).le
    have hr1 : r < 1 := by rw [hr]; exact Real.exp_lt_one_iff.mpr (by linarith)
    have hC2pos : 0 < C2 := Real.rpow_pos_of_pos (by norm_num) _
    have hpt : ∀ s ∈ Finset.Icc 1 t,
        (1 - β s) ^ 2 * memProd β (s + 1) t ^ 2 ≤ r ^ t + C2 ^ 2 * x ^ 2 * r ^ (t - s) := by
      intro s hs
      rw [Finset.mem_Icc] at hs
      obtain ⟨hR0, hR⟩ := memProd_le α₀ q hα₀ hα₀' hq β hβ (s + 1) t (by omega) ht
      rw [show t + 1 - (s + 1) = t - s by omega] at hR
      obtain ⟨-, -, ha0, ha1⟩ := beta_facts α₀ q hα₀ hα₀' hq β hβ s hs.1
      have hrpow : 0 ≤ r ^ (t - s) := pow_nonneg hr0 _
      have hrpow1 : r ^ (t - s) ≤ 1 := pow_le_one₀ hr0 hr1.le
      have hRsq : memProd β (s + 1) t ^ 2 ≤ (r ^ (t - s)) ^ 2 := pow_le_pow_left₀ hR0 hR 2
      have hrt : 0 ≤ r ^ t := pow_nonneg hr0 _
      have hlast : 0 ≤ C2 ^ 2 * x ^ 2 * r ^ (t - s) := by positivity
      by_cases h2 : 2 * s ≤ t
      · have : (r ^ (t - s)) ^ 2 ≤ r ^ t := by
          rw [← pow_mul]; exact pow_le_pow_of_le_one hr0 hr1.le (by omega)
        have hsq : (1 - β s) ^ 2 ≤ 1 := by nlinarith
        have : (1 - β s) ^ 2 * memProd β (s + 1) t ^ 2 ≤ 1 * r ^ t := by
          apply mul_le_mul hsq (hRsq.trans this) (by positivity) (by norm_num)
        linarith
      · push Not at h2
        have hsr : (t:ℝ) * (1/2) ≤ s := by
          have : (t:ℝ) + 1 ≤ 2 * s := by exact_mod_cast h2
          linarith
        have hspow : (s:ℝ) ^ (-q) ≤ (t:ℝ) ^ (-q) * C2 := by
          rw [hC2, ← Real.mul_rpow ht0.le (by norm_num)]
          exact Real.rpow_le_rpow_of_nonpos (by positivity) hsr (by linarith)
        have ha : 1 - β s ≤ C2 * x := by
          have e : 1 - β s = α₀ * (s:ℝ) ^ (-q) := by rw [hβ s hs.1]; ring
          have := mul_le_mul_of_nonneg_left hspow hα₀.le
          rw [e, hxdef]; linarith
        have hsq : (1 - β s) ^ 2 ≤ (C2 * x) ^ 2 := pow_le_pow_left₀ ha0.le ha 2
        have : (r ^ (t - s)) ^ 2 ≤ r ^ (t - s) := by nlinarith
        have : (1 - β s) ^ 2 * memProd β (s + 1) t ^ 2 ≤ (C2 * x) ^ 2 * r ^ (t - s) :=
          mul_le_mul hsq (hRsq.trans this) (by positivity) (by positivity)
        have e2 : (C2 * x) ^ 2 * r ^ (t - s) = C2 ^ 2 * x ^ 2 * r ^ (t - s) := by ring
        linarith
    have hsum := Finset.sum_le_sum hpt
    rw [Finset.sum_add_distrib, Finset.sum_const, ← Finset.mul_sum, Nat.card_Icc,
      nsmul_eq_mul] at hsum
    have hgeom := (geom_Icc r hr0 hr1 t).trans (inv_one_sub_exp_le x hx0)
    have hrt : r ^ t = Real.exp (-α₀ * (t:ℝ) ^ (1 - q)) := by
      rw [hr, exp_pow_eq, rpow_one_sub _ _ ht0, hxdef]; congr 1; ring
    have hE' : (t:ℝ) * r ^ t ≤ (t:ℝ) ^ (-q) := by
      rw [hrt]
      have e1 : (t:ℝ) = (t:ℝ) ^ (1 + q) * (t:ℝ) ^ (-q) := by
        rw [← Real.rpow_add ht0]; norm_num
      have hpos : 0 < (t:ℝ) ^ (-q) := Real.rpow_pos_of_pos ht0 _
      generalize Real.exp (-α₀ * (t:ℝ) ^ (1 - q)) = Ex at hE ⊢
      calc (t:ℝ) * Ex
          = ((t:ℝ) ^ (1 + q) * Ex) * (t:ℝ) ^ (-q) := by
            nth_rewrite 1 [e1]
            ring
        _ ≤ 1 * (t:ℝ) ^ (-q) := mul_le_mul_of_nonneg_right hE hpos.le
        _ = _ := one_mul _
    have hcard : ((t + 1 - 1 : ℕ) : ℝ) = t := by simp
    rw [hcard] at hsum
    have h3 : C2 ^ 2 * x ^ 2 * ∑ s ∈ Finset.Icc 1 t, r ^ (t - s) ≤ C2 ^ 2 * x ^ 2 * (1 + 1 / x) :=
      mul_le_mul_of_nonneg_left hgeom (by positivity)
    have h4 : C2 ^ 2 * x ^ 2 * (1 + 1 / x) = C2 ^ 2 * (x ^ 2 + x) := by field_simp
    have h5 : C2 ^ 2 * (x ^ 2 + x) ≤ 2 * C2 ^ 2 * x := by
      have hxx : x ^ 2 ≤ x := by rw [pow_two]; exact mul_le_of_le_one_left hx0.le hx1
      have := mul_le_mul_of_nonneg_left (show x ^ 2 + x ≤ 2 * x by linarith) (sq_nonneg C2)
      linarith
    have h6 : 2 * C2 ^ 2 * x = 2 * C2 ^ 2 * α₀ * (t:ℝ) ^ (-q) := by rw [hxdef]; ring
    have h7 : (1 + 2 * C2 ^ 2 * α₀) * (t:ℝ) ^ (-q)
        = (t:ℝ) ^ (-q) + 2 * C2 ^ 2 * α₀ * (t:ℝ) ^ (-q) := by ring
    rw [h7]
    linarith
