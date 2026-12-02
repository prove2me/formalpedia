-- Prove2me | solution 1 for SkipListConc.lemma_4_6
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T05:11:10.09006+00:00
-- url     : https://prove2.me/submissions/75252df9-0889-4f3f-b147-5216f7810646

import Mathlib
import Definitions.hex_b1.hex_c8.Def_SennottDP_ResidualLife_Distributions
import Definitions.hex_73.hex_d5.Def_SkipListConc_IsPromotionNoise
import Definitions.hex_2b.hex_1a.Def_SkipListConc_dVert
import Definitions.hex_86.hex_a4.Def_SkipListConc_dMor
import Definitions.hex_9e.hex_3a.Def_SkipListConc_hitTime
import Theorems.hex_8a.hex_57.Thm_SkipListConc_lemma_2_5
import Theorems.hex_f9.hex_55.Thm_SkipListConc_lemma_2_6
import Theorems.hex_18.hex_bc.Thm_SkipListConc_lemma_2_7
import Theorems.hex_78.hex_4f.Thm_SkipListConc_lemma_4_5

section
open MeasureTheory ProbabilityTheory

namespace SkipListConc.Dev.L46

lemma nat_bound (f L m' : ℕ) (hm : m' ≤ L) (T : ℕ → ℕ) :
    ∑ ℓ ∈ Finset.Icc 1 L, min f (T ℓ) ≤ ∑ ℓ ∈ Finset.Icc 1 m', T ℓ + f * (L - m') := by
  have e : ∀ n, Finset.Icc 1 n = Finset.Ioc 0 n := fun n => by ext; simp; omega
  rw [e, e, ← Finset.sum_Ioc_consecutive _ (Nat.zero_le m') hm]
  refine add_le_add (Finset.sum_le_sum fun ℓ _ => min_le_right _ _) ?_
  calc ∑ ℓ ∈ Finset.Ioc m' L, min f (T ℓ) ≤ ∑ ℓ ∈ Finset.Ioc m' L, f :=
        Finset.sum_le_sum fun ℓ _ => min_le_left _ _
    _ = f * (L - m') := by rw [Finset.sum_const, Nat.card_Ioc, smul_eq_mul, mul_comm]

lemma tri_sum (g : ℕ → ℕ) (n : ℕ) :
    ∑ ℓ ∈ Finset.Icc 1 n, ∑ r ∈ Finset.Icc 1 ℓ, g r = ∑ r ∈ Finset.Icc 1 n, (n + 1 - r) * g r := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    have : ∑ r ∈ Finset.Icc 1 n, (n + 1 + 1 - r) * g r =
        ∑ r ∈ Finset.Icc 1 n, (n + 1 - r) * g r + ∑ r ∈ Finset.Icc 1 n, g r := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r hr => ?_
      have := (Finset.mem_Icc.1 hr).2
      have : n + 1 + 1 - r = (n + 1 - r) + 1 := by omega
      rw [this]; ring
    simp only [Finset.sum_Icc_succ_top (show 1 ≤ n + 1 by omega)]
    rw [this]
    simp
    ring

lemma geomTrials_sum (q : ℝ) (hq0 : 0 < q) (hq1 : q ≤ 1) :
    ∑' k : ℕ, ENNReal.ofReal (q * (1 - q) ^ k) = 1 := by
  have hs : Summable (fun k : ℕ => q * (1 - q) ^ k) :=
    (summable_geometric_of_lt_one (by linarith) (by linarith)).mul_left q
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by
    have : 0 ≤ 1 - q := by linarith
    positivity) hs, tsum_mul_left,
    tsum_geometric_of_lt_one (by linarith) (by linarith)]
  have : q * (1 - (1 - q))⁻¹ = 1 := by rw [sub_sub_cancel]; exact mul_inv_cancel₀ hq0.ne'
  rw [this]; simp

lemma ae_ne_top {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (q : ℝ) (hq0 : 0 < q) (hq1 : q ≤ 1) (G : Ω → ℕ∞) (hG : Measurable G)
    (hlaw : ∀ m : ℕ, 1 ≤ m → P {ω | G ω = m} = SennottDP.ResidualLife.geomTrials q m) :
    ∀ᵐ ω ∂P, G ω ≠ ⊤ := by
  have hmeasE : ∀ m : ℕ, MeasurableSet {ω | G ω = ((m + 1 : ℕ) : ℕ∞)} :=
    fun m => hG (measurableSet_singleton _)
  have hdisj : Pairwise (Function.onFun Disjoint fun m : ℕ => {ω | G ω = ((m + 1 : ℕ) : ℕ∞)}) := by
    intro a b hab
    simp only [Function.onFun]
    rw [Set.disjoint_left]
    intro ω h1 h2
    simp only [Set.mem_setOf_eq] at h1 h2
    rw [h1] at h2
    have := Nat.cast_injective h2
    omega
  have h1 : P (⋃ m : ℕ, {ω | G ω = ((m + 1 : ℕ) : ℕ∞)}) = 1 := by
    rw [measure_iUnion hdisj hmeasE]
    have : ∀ m : ℕ, P {ω | G ω = ((m + 1 : ℕ) : ℕ∞)} = ENNReal.ofReal (q * (1 - q) ^ m) := by
      intro m
      rw [hlaw (m + 1) (by omega)]
      simp [SennottDP.ResidualLife.geomTrials]
    simp_rw [this]
    exact geomTrials_sum q hq0 hq1
  have hsub : {ω | G ω = ⊤} ⊆ (⋃ m : ℕ, {ω | G ω = ((m + 1 : ℕ) : ℕ∞)})ᶜ := by
    intro ω hω
    simp only [Set.mem_setOf_eq] at hω
    simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_setOf_eq, hω, not_exists]
    intro i
    exact ENat.top_ne_coe _
  have hmU : MeasurableSet (⋃ m : ℕ, {ω | G ω = ((m + 1 : ℕ) : ℕ∞)}) := MeasurableSet.iUnion hmeasE
  have : P {ω | G ω = ⊤} = 0 := by
    refine le_antisymm ?_ bot_le
    calc P {ω | G ω = ⊤} ≤ P (⋃ m : ℕ, {ω | G ω = ((m + 1 : ℕ) : ℕ∞)})ᶜ := measure_mono hsub
      _ = 0 := by rw [prob_compl_eq_one_sub hmU, h1]; simp
  rw [ae_iff]
  simpa using this


lemma g_hasSum (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    HasSum (fun k : ℕ => (k : ℝ) * p ^ (k - 1)) (1 / (1 - p) ^ 2) := by
  have h1 := hasSum_coe_mul_geometric_of_norm_lt_one (𝕜 := ℝ) (r := p)
    (by rw [Real.norm_eq_abs, abs_of_pos hp0]; exact hp1)
  have h2 := hasSum_geometric_of_lt_one hp0.le hp1
  have h3 := h1.add h2
  have h4 : p / (1 - p) ^ 2 + (1 - p)⁻¹ = 1 / (1 - p) ^ 2 := by
    have : (1 - p) ≠ 0 := by linarith
    field_simp
    ring
  rw [h4] at h3
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul, sub_zero]
  have e : (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * p ^ (n + 1 - 1)) =
      fun b : ℕ => (b : ℝ) * p ^ b + p ^ b := by
    funext n
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    ring
  rw [e]
  exact h3

lemma g_le (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ) :
    (k : ℝ) * p ^ (k - 1) ≤ 1 / (1 - p) ^ 2 :=
  le_hasSum (g_hasSum p hp0 hp1) k (fun j _ => by positivity)

lemma g_sum_le (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (k : ℝ) * p ^ (k - 1) ≤ 1 / (1 - p) ^ 2 :=
  sum_le_hasSum _ (fun j _ => by positivity) (g_hasSum p hp0 hp1)


lemma nat_chain (f L m' D : ℕ) (g : ℕ → ℕ) (hm : m' ≤ L)
    (h : (D : ℕ∞) ≤ 2 * ∑ ℓ ∈ Finset.Icc 1 L, min (f : ℕ∞) (∑ r ∈ Finset.Icc 1 ℓ, (g r : ℕ∞))) :
    D ≤ 2 * (∑ r ∈ Finset.Icc 1 m', (m' + 1 - r) * g r + f * (L - m')) := by
  have hmono : Monotone (Nat.cast : ℕ → ℕ∞) := Nat.mono_cast
  have h1 : (2 : ℕ∞) * ∑ ℓ ∈ Finset.Icc 1 L, min (f : ℕ∞) (∑ r ∈ Finset.Icc 1 ℓ, (g r : ℕ∞)) =
      ((2 * ∑ ℓ ∈ Finset.Icc 1 L, min f (∑ r ∈ Finset.Icc 1 ℓ, g r) : ℕ) : ℕ∞) := by
    rw [Nat.cast_mul, Nat.cast_sum]
    congr 1
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [hmono.map_min, Nat.cast_sum]
  rw [h1, Nat.cast_le] at h
  refine h.trans ?_
  refine Nat.mul_le_mul_left _ ?_
  have := nat_bound f L m' hm (fun ℓ => ∑ r ∈ Finset.Icc 1 ℓ, g r)
  rw [tri_sum] at this
  exact this


lemma reflect_sum (h : ℕ → ℝ) (n : ℕ) :
    ∑ r ∈ Finset.Icc 1 n, h (n + 1 - r) = ∑ k ∈ Finset.Icc 1 n, h k := by
  refine Finset.sum_nbij' (fun r => n + 1 - r) (fun k => n + 1 - k) ?_ ?_ ?_ ?_ ?_
  · intro r hr; simp only [Finset.mem_Icc] at hr ⊢; omega
  · intro r hr; simp only [Finset.mem_Icc] at hr ⊢; omega
  · intro r hr; simp only [Finset.mem_Icc] at hr; omega
  · intro r hr; simp only [Finset.mem_Icc] at hr; omega
  · intro r hr; rfl

lemma one_le_fpow (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (f m' : ℕ) (hf : 1 ≤ f)
    (hm' : m' ≤ ⌊Real.logb (1 / p) (f : ℝ)⌋₊) : 1 ≤ (f : ℝ) * p ^ m' := by
  set m := ⌊Real.logb (1 / p) (f : ℝ)⌋₊ with hm
  have hb : 1 < 1 / p := by rw [lt_div_iff₀ hp0]; linarith
  have hf0 : (0 : ℝ) < f := by exact_mod_cast hf
  have hlog : 0 ≤ Real.logb (1 / p) (f : ℝ) :=
    Real.logb_nonneg hb (by exact_mod_cast hf)
  have h1 : (m : ℝ) ≤ Real.logb (1 / p) (f : ℝ) := Nat.floor_le hlog
  have h2 : (1 / p) ^ (m : ℝ) ≤ (f : ℝ) := (Real.le_logb_iff_rpow_le hb hf0).1 h1
  rw [Real.rpow_natCast, one_div, inv_pow] at h2
  have hpm : 0 < p ^ m := pow_pos hp0 m
  have h3 : 1 ≤ (f : ℝ) * p ^ m := by
    rw [inv_le_iff_one_le_mul₀ hpm] at h2
    linarith
  calc (1 : ℝ) ≤ f * p ^ m := h3
    _ ≤ f * p ^ m' :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp0.le hp1.le hm') hf0.le

lemma const_bounds (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (f m' : ℕ) (hf : 1 ≤ f)
    (hm' : m' ≤ ⌊Real.logb (1 / p) (f : ℝ)⌋₊) :
    (∀ r ∈ Finset.Icc 1 m', 0 ≤ 2 * ((1 - p) ^ 2 / 4) * ((m' + 1 - r : ℕ) : ℝ) / f ∧
      2 * ((1 - p) ^ 2 / 4) * ((m' + 1 - r : ℕ) : ℝ) / f ≤ p ^ r / 2) ∧
    ∑ r ∈ Finset.Icc 1 m',
      2 * (2 * ((1 - p) ^ 2 / 4) * ((m' + 1 - r : ℕ) : ℝ) / f) / p ^ r ≤ 1 := by
  have hF := one_le_fpow p hp0 hp1 f m' hf hm'
  have hf0 : (0 : ℝ) < f := by exact_mod_cast hf
  have h1p : 0 < (1 - p) ^ 2 := by have : 0 < 1 - p := by linarith
                                   positivity
  -- key: f * p^r * p^(k-1) = f * p^m'
  have key : ∀ r ∈ Finset.Icc 1 m', (f : ℝ) * p ^ r * p ^ (m' + 1 - r - 1) = f * p ^ m' := by
    intro r hr
    have := Finset.mem_Icc.1 hr
    rw [mul_assoc, ← pow_add]
    congr 2; omega
  have term : ∀ r ∈ Finset.Icc 1 m',
      2 * (2 * ((1 - p) ^ 2 / 4) * ((m' + 1 - r : ℕ) : ℝ) / f) / p ^ r ≤
        (1 - p) ^ 2 * (((m' + 1 - r : ℕ) : ℝ) * p ^ (m' + 1 - r - 1)) := by
    intro r hr
    have hpr : 0 < p ^ r := pow_pos hp0 r
    have hpk : 0 < p ^ (m' + 1 - r - 1) := pow_pos hp0 _
    have hk := key r hr
    have e : 2 * (2 * ((1 - p) ^ 2 / 4) * ((m' + 1 - r : ℕ) : ℝ) / f) / p ^ r =
        (1 - p) ^ 2 * ((m' + 1 - r : ℕ) : ℝ) / (f * p ^ r) := by
      field_simp
      ring
    rw [e, div_le_iff₀ (by positivity)]
    have : (1 - p) ^ 2 * (((m' + 1 - r : ℕ) : ℝ) * p ^ (m' + 1 - r - 1)) * (f * p ^ r) =
        (1 - p) ^ 2 * ((m' + 1 - r : ℕ) : ℝ) * (f * p ^ r * p ^ (m' + 1 - r - 1)) := by ring
    rw [this, hk]
    have hk0 : (0 : ℝ) ≤ (1 - p) ^ 2 * ((m' + 1 - r : ℕ) : ℝ) := by positivity
    nlinarith
  refine ⟨fun r hr => ⟨by positivity, ?_⟩, ?_⟩
  · have hpr : 0 < p ^ r := pow_pos hp0 r
    have hpk : 0 < p ^ (m' + 1 - r - 1) := pow_pos hp0 _
    have hk := key r hr
    have hg := g_le p hp0 hp1 (m' + 1 - r)
    -- 4θ k p^(k-1) ≤ 1 ≤ f p^r p^(k-1)
    have h4 : (1 - p) ^ 2 * (((m' + 1 - r : ℕ) : ℝ) * p ^ (m' + 1 - r - 1)) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hg h1p.le
      rw [mul_one_div_cancel h1p.ne'] at this
      exact this
    rw [div_le_div_iff₀ hf0 two_pos]
    have h5 : (1 - p) ^ 2 * ((m' + 1 - r : ℕ) : ℝ) * p ^ (m' + 1 - r - 1) ≤
        (p ^ r * f) * p ^ (m' + 1 - r - 1) := by
      calc _ = (1 - p) ^ 2 * (((m' + 1 - r : ℕ) : ℝ) * p ^ (m' + 1 - r - 1)) := by ring
        _ ≤ 1 := h4
        _ ≤ f * p ^ m' := hF
        _ = _ := by rw [← hk]; ring
    have h6 := le_of_mul_le_mul_right h5 hpk
    nlinarith
  · calc _ ≤ ∑ r ∈ Finset.Icc 1 m', (1 - p) ^ 2 * (((m' + 1 - r : ℕ) : ℝ) * p ^ (m' + 1 - r - 1)) :=
          Finset.sum_le_sum term
      _ = (1 - p) ^ 2 * ∑ k ∈ Finset.Icc 1 m', (k : ℝ) * p ^ (k - 1) := by
          rw [← Finset.mul_sum]
          congr 1
          exact reflect_sum (fun k => (k : ℝ) * p ^ (k - 1)) m'
      _ ≤ (1 - p) ^ 2 * (1 / (1 - p) ^ 2) :=
          mul_le_mul_of_nonneg_left (g_sum_le p hp0 hp1 m') h1p.le
      _ = 1 := by rw [mul_one_div_cancel h1p.ne']


lemma prod_indep {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (G : ℕ → Ω → ℕ∞) (hGm : ∀ r, 1 ≤ r → Measurable (G r))
    (hGi : iIndepFun (fun r : {r : ℕ // 1 ≤ r} => G r) P)
    (Y : ℕ → ℕ∞ → ENNReal) (hY : ∀ r, Measurable (Y r)) (n : ℕ) :
    ∫⁻ ω, ∏ r ∈ Finset.Icc 1 n, Y r (G r ω) ∂P = ∏ r ∈ Finset.Icc 1 n, ∫⁻ ω, Y r (G r ω) ∂P := by
  have hX : iIndepFun (fun r : {r : ℕ // 1 ≤ r} => (Y r) ∘ (G r)) P :=
    hGi.comp (fun r : {r : ℕ // 1 ≤ r} => Y r) (fun r => hY r)
  have := lintegral_prod_eq_prod_lintegral_of_indepFun
    ((Finset.Icc 1 n).subtype (fun r => 1 ≤ r)) (fun (r : {r : ℕ // 1 ≤ r}) => (Y r) ∘ (G r)) hX
    (fun r => (hY r).comp (hGm r r.2))
  have hfil : (Finset.Icc 1 n).filter (fun r => 1 ≤ r) = Finset.Icc 1 n :=
    Finset.filter_true_of_mem (fun r hr => (Finset.mem_Icc.1 hr).1)
  have e1 : ∀ ω, ∏ x ∈ (Finset.Icc 1 n).subtype (fun r => 1 ≤ r), ((Y x) ∘ (G x)) ω =
      ∏ r ∈ Finset.Icc 1 n, Y r (G r ω) := by
    intro ω
    simp only [Function.comp_apply]
    rw [Finset.prod_subtype_eq_prod_filter (fun r => Y r (G r ω)), hfil]
  have e2 : ∏ x ∈ (Finset.Icc 1 n).subtype (fun r => 1 ≤ r), ∫⁻ ω, ((Y x) ∘ (G x)) ω ∂P =
      ∏ r ∈ Finset.Icc 1 n, ∫⁻ ω, Y r (G r ω) ∂P := by
    simp only [Function.comp_apply]
    rw [Finset.prod_subtype_eq_prod_filter (fun r => ∫⁻ ω, Y r (G r ω) ∂P), hfil]
  simp only [e1, e2] at this
  exact this


lemma toNat_law {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (q : ℝ) (G : Ω → ℕ∞)
    (hlaw : ∀ m : ℕ, 1 ≤ m → P {ω | G ω = m} = SennottDP.ResidualLife.geomTrials q m) :
    ∀ m : ℕ, 1 ≤ m → P {ω | (G ω).toNat = m} = SennottDP.ResidualLife.geomTrials q m := by
  intro m hm
  have : {ω | (G ω).toNat = m} = {ω | G ω = m} := by
    ext ω
    simp only [Set.mem_setOf_eq]
    exact ENat.toNat_eq_iff (by omega)
  rw [this]; exact hlaw m hm

lemma core (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (G : ℕ → Ω → ℕ∞) (hGm : ∀ r, 1 ≤ r → Measurable (G r))
    (hGlaw : ∀ r, 1 ≤ r → ∀ m : ℕ, 1 ≤ m →
      P {ω | G r ω = m} = SennottDP.ResidualLife.geomTrials (p ^ r) m)
    (hGi : iIndepFun (fun r : {r : ℕ // 1 ≤ r} => G r) P)
    (f L : ℕ) (hf : 1 ≤ f) (D : Ω → ℕ)
    (hD : ∀ ω, (D ω : ℕ∞) ≤
      2 * ∑ ℓ ∈ Finset.Icc 1 L, min (f : ℕ∞) (∑ r ∈ Finset.Icc 1 ℓ, G r ω)) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp ((1 - p) ^ 2 / 4 * (D ω : ℝ) / f)) ∂P ≤
      ENNReal.ofReal (Real.exp (2 * (1 + max ((L : ℝ) - Real.logb (1 / p) (f : ℝ)) 0))) := by
  set θ : ℝ := (1 - p) ^ 2 / 4 with hθ
  have h1p : 0 < 1 - p := by linarith
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ ≤ 1 / 4 := by rw [hθ]; nlinarith
  have hf0 : (0 : ℝ) < f := by exact_mod_cast hf
  set m : ℕ := ⌊Real.logb (1 / p) (f : ℝ)⌋₊ with hm
  set m' : ℕ := min L m with hm'
  have hm'L : m' ≤ L := min_le_left _ _
  have hm'm : m' ≤ m := min_le_right _ _
  obtain ⟨hca, hcb⟩ := const_bounds p hp0 hp1 f m' hf hm'm
  set c : ℕ → ℝ := fun r => 2 * θ * ((m' + 1 - r : ℕ) : ℝ) / f with hc
  have hq : ∀ r, 0 < p ^ r ∧ p ^ r ≤ 1 :=
    fun r => ⟨pow_pos hp0 r, pow_le_one₀ hp0.le hp1.le⟩
  -- finiteness
  have hae : ∀ᵐ ω ∂P, ∀ r, 1 ≤ r → G r ω ≠ ⊤ := by
    rw [ae_all_iff]
    intro r
    by_cases hr : 1 ≤ r
    · exact (ae_ne_top P (p ^ r) (hq r).1 (hq r).2 (G r) (hGm r hr) (hGlaw r hr)).mono
        (fun ω h _ => h)
    · exact Filter.Eventually.of_forall (fun ω h => absurd h hr)
  -- pointwise bound
  have hpt : ∀ᵐ ω ∂P, ENNReal.ofReal (Real.exp (θ * (D ω : ℝ) / f)) ≤
      ENNReal.ofReal (Real.exp (2 * θ * ((L - m' : ℕ) : ℝ))) *
        ∏ r ∈ Finset.Icc 1 m', ENNReal.ofReal (Real.exp (c r * (((G r ω).toNat : ℕ) : ℝ))) := by
    filter_upwards [hae] with ω hω
    have hGω : ∀ r, 1 ≤ r → G r ω = (((G r ω).toNat : ℕ) : ℕ∞) :=
      fun r hr => (ENat.coe_toNat (hω r hr)).symm
    have hnat := nat_chain f L m' (D ω) (fun r => (G r ω).toNat) hm'L (by
      refine (hD ω).trans (le_of_eq ?_)
      congr 1
      refine Finset.sum_congr rfl fun ℓ hℓ => ?_
      congr 1
      refine Finset.sum_congr rfl fun r hr => ?_
      exact hGω r (Finset.mem_Icc.1 hr).1)
    have hreal : (D ω : ℝ) ≤ 2 * (∑ r ∈ Finset.Icc 1 m', ((m' + 1 - r : ℕ) : ℝ) *
        (((G r ω).toNat : ℕ) : ℝ) + f * ((L - m' : ℕ) : ℝ)) := by exact_mod_cast hnat
    have hexp : θ * (D ω : ℝ) / f ≤ 2 * θ * ((L - m' : ℕ) : ℝ) +
        ∑ r ∈ Finset.Icc 1 m', c r * (((G r ω).toNat : ℕ) : ℝ) := by
      rw [div_le_iff₀ hf0]
      have : (2 * θ * ((L - m' : ℕ) : ℝ) + ∑ r ∈ Finset.Icc 1 m', c r * (((G r ω).toNat : ℕ) : ℝ)) * f =
          θ * (2 * (∑ r ∈ Finset.Icc 1 m', ((m' + 1 - r : ℕ) : ℝ) *
        (((G r ω).toNat : ℕ) : ℝ) + f * ((L - m' : ℕ) : ℝ))) := by
        have hs : (∑ r ∈ Finset.Icc 1 m', c r * (((G r ω).toNat : ℕ) : ℝ)) * f =
            2 * θ * ∑ r ∈ Finset.Icc 1 m', ((m' + 1 - r : ℕ) : ℝ) * (((G r ω).toNat : ℕ) : ℝ) := by
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          simp only [hc]
          field_simp
        linear_combination hs
      rw [this]
      exact mul_le_mul_of_nonneg_left hreal hθ0.le
    refine (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 hexp)).trans (le_of_eq ?_)
    rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le, Real.exp_sum,
      ENNReal.ofReal_prod_of_nonneg (fun r _ => (Real.exp_pos _).le)]
  -- moments
  have hmeasY : ∀ r, Measurable (fun g : ℕ∞ => ENNReal.ofReal (Real.exp (c r * ((g.toNat : ℕ) : ℝ)))) :=
    fun r => measurable_of_countable _
  have hmom : ∀ r ∈ Finset.Icc 1 m', ∫⁻ ω, ENNReal.ofReal (Real.exp (c r * (((G r ω).toNat : ℕ) : ℝ))) ∂P ≤
      ENNReal.ofReal (Real.exp (2 * c r / p ^ r)) := by
    intro r hr
    have hr1 : 1 ≤ r := (Finset.mem_Icc.1 hr).1
    obtain ⟨h0, h1⟩ := hca r hr
    exact lemma_2_7 P (p ^ r) (hq r).1 (hq r).2 (fun ω => (G r ω).toNat)
      ((measurable_of_countable (fun g : ℕ∞ => g.toNat)).comp (hGm r hr1))
      (toNat_law P (p ^ r) (G r) (hGlaw r hr1)) (c r) h0 h1
  calc ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * (D ω : ℝ) / f)) ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (2 * θ * ((L - m' : ℕ) : ℝ))) *
        ∏ r ∈ Finset.Icc 1 m', ENNReal.ofReal (Real.exp (c r * (((G r ω).toNat : ℕ) : ℝ))) ∂P :=
        lintegral_mono_ae hpt
    _ = ENNReal.ofReal (Real.exp (2 * θ * ((L - m' : ℕ) : ℝ))) *
        ∏ r ∈ Finset.Icc 1 m', ∫⁻ ω, ENNReal.ofReal (Real.exp (c r * (((G r ω).toNat : ℕ) : ℝ))) ∂P := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1
        exact prod_indep P G hGm hGi (fun r g => ENNReal.ofReal (Real.exp (c r * ((g.toNat : ℕ) : ℝ))))
          hmeasY m'
    _ ≤ ENNReal.ofReal (Real.exp (2 * θ * ((L - m' : ℕ) : ℝ))) *
        ∏ r ∈ Finset.Icc 1 m', ENNReal.ofReal (Real.exp (2 * c r / p ^ r)) :=
        mul_le_mul_right (Finset.prod_le_prod' hmom) _
    _ = ENNReal.ofReal (Real.exp (2 * θ * ((L - m' : ℕ) : ℝ) +
        ∑ r ∈ Finset.Icc 1 m', 2 * c r / p ^ r)) := by
        rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le, Real.exp_sum,
          ENNReal.ofReal_prod_of_nonneg (fun r _ => (Real.exp_pos _).le)]
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        apply Real.exp_le_exp.2
        have ht : 0 ≤ max ((L : ℝ) - Real.logb (1 / p) (f : ℝ)) 0 := le_max_right _ _
        have hcb' : ∑ r ∈ Finset.Icc 1 m', 2 * c r / p ^ r ≤ 1 := hcb
        have hb : ((L - m' : ℕ) : ℝ) ≤ max ((L : ℝ) - Real.logb (1 / p) (f : ℝ)) 0 + 1 := by
          by_cases hLm : L ≤ m
          · have : L - m' = 0 := by rw [hm']; omega
            rw [this, Nat.cast_zero]; linarith
          · have hmL : m' = m := by rw [hm']; omega
            rw [hmL, Nat.cast_sub (by omega)]
            have := Nat.lt_floor_add_one (Real.logb (1 / p) (f : ℝ))
            have h2 := le_max_left ((L : ℝ) - Real.logb (1 / p) (f : ℝ)) 0
            rw [← hm] at this
            linarith
        nlinarith

lemma dVert_le_dMor (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) {K : ℕ} {α Ω : Type*}
    (ξ : α × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ) (x : α) (f L : ℕ) (ω : Ω) :
    dVert p ξ x f L ω ≤ dMor p ξ x f L ω := by
  unfold dVert dMor
  refine Finset.sum_le_sum fun j _ => ?_
  apply Nat.sub_le_sub_left
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [height, morris]
  · exact lemma_2_5 p hp0 hp1 ξ x ω j hj

end SkipListConc.Dev.L46

namespace SkipListConc

open SkipListConc.Dev.L46 in
theorem chk_lemma_4_6 (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ θ C : ℝ, 0 < θ ∧ 0 < C ∧
      ∀ (K : ℕ), 1 ≤ K → ∀ {α Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
        (μJ : Measure (ℕ → Fin K)) (ξ : α × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ),
        IsPromotionNoise p K μJ P ξ → ∀ (x : α) (f L : ℕ), 1 ≤ f → 1 ≤ L →
          ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * (dVert p ξ x f L ω : ℝ) / f)) ∂P ≤
            ENNReal.ofReal
              (Real.exp (C * (1 + max ((L : ℝ) - Real.logb (1 / p) (f : ℝ)) 0))) := by
  have h1p : 0 < 1 - p := by linarith
  refine ⟨(1 - p) ^ 2 / 4, 2, by positivity, by norm_num, ?_⟩
  intro K hK α Ω _ P μJ ξ hξ x f L hf hL
  haveI := hξ.isProbabilityMeasure
  obtain ⟨G, hG1, hG2, hG3⟩ := lemma_2_6 p hp0 hp1 K hK P μJ ξ hξ x
  refine core p hp0 hp1 P G (fun r hr => (hG1 r hr).1) (fun r hr m hm => (hG1 r hr).2 m hm) hG2
    f L hf (fun ω => dVert p ξ x f L ω) ?_
  intro ω
  refine le_trans ?_ (lemma_4_5 p hp0 hp1 ξ x G hG3 f L hf hL ω)
  exact_mod_cast dVert_le_dMor p hp0 hp1 ξ x f L ω

end SkipListConc
end

theorem solution : type_of% @SkipListConc.chk_lemma_4_6 := @SkipListConc.chk_lemma_4_6
