-- Prove2me | solution 1 for OracleDistill.lemma_22
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:04:36.563252+00:00
-- url     : https://prove2.me/submissions/ad98c84a-365c-4a13-a47f-88285c739ad3

import Mathlib
import Definitions.hex_84.hex_4d.Def_OracleDistill_Entropy

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

open OracleDistill
attribute [local instance] Classical.propDecidable

namespace L22

open Real

/-- The real binary relative entropy `D(l‖q)` in bits. -/
noncomputable def dq (q l : ℝ) : ℝ := l * logb 2 (l / q) + (1 - l) * logb 2 ((1 - l) / (1 - q))

lemma klB_eq (l p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) : klB l p = ((dq p l : ℝ) : EReal) := by
  unfold klB klTerm dq
  have hp0' : p ≠ 0 := hp0.ne'
  have hp1' : 1 - p ≠ 0 := by linarith
  by_cases h0 : l = 0
  · subst h0; simp [hp1']
  · by_cases h1 : 1 - l = 0
    · rw [if_neg h0, if_neg hp0', if_pos h1, h1]
      simp
    · rw [if_neg h0, if_neg hp0', if_neg h1, if_neg hp1']
      rfl

/-- `D(l‖q) ln 2 = l ln l + (1-l) ln(1-l) − l ln q − (1-l) ln(1-q)` on `[0,1]`. -/
lemma dq_eq (q l : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    dq q l = (l * log l + (1 - l) * log (1 - l) - l * log q - (1 - l) * log (1 - q)) / log 2 := by
  unfold dq logb
  by_cases h0 : l = 0
  · subst h0; simp
  by_cases h1 : 1 - l = 0
  · rw [h1]; simp
    have : l = 1 := by linarith
    subst this; simp
  rw [log_div h0 hq0.ne', log_div h1 (by linarith)]
  ring

lemma dq_self (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) : dq q q = 0 := by
  unfold dq
  rw [div_self hq0.ne', div_self (by linarith : (1 - q) ≠ 0)]
  simp

lemma dq_nonneg (q l : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    0 ≤ dq q l := by
  rw [dq_eq q l hq0 hq1]
  apply div_nonneg _ (log_nonneg (by norm_num))
  -- `l log(q/l) + (1-l) log((1-q)/(1-l)) ≤ 0`
  have h1 : l * log l - l * log q ≥ l - q := by
    rcases eq_or_lt_of_le hl0 with h | h
    · subst h; simp; linarith
    · have := log_le_sub_one_of_pos (div_pos hq0 h)
      rw [log_div hq0.ne' h.ne'] at this
      have := mul_le_mul_of_nonneg_left this h.le
      have e : l * (q / l - 1) = q - l := by field_simp
      nlinarith
  have h2 : (1 - l) * log (1 - l) - (1 - l) * log (1 - q) ≥ (1 - l) - (1 - q) := by
    rcases eq_or_lt_of_le (by linarith : (0 : ℝ) ≤ 1 - l) with h | h
    · rw [← h]; simp; linarith
    · have := log_le_sub_one_of_pos (div_pos (by linarith : (0 : ℝ) < 1 - q) h)
      rw [log_div (by linarith) h.ne'] at this
      have := mul_le_mul_of_nonneg_left this h.le
      have e : (1 - l) * ((1 - q) / (1 - l) - 1) = (1 - q) - (1 - l) := by field_simp
      nlinarith
  nlinarith

/-- Convexity of `D(·‖q)` on `[0,1]`. -/
lemma dq_convex (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    ConvexOn ℝ (Set.Icc 0 1) (dq q) := by
  refine ⟨convex_Icc 0 1, ?_⟩
  intro x hx y hy a b ha hb hab
  have hc := Real.convexOn_mul_log.2
  have h1 := hc (Set.mem_Ici.mpr hx.1) (Set.mem_Ici.mpr hy.1) ha hb hab
  have h2 := hc (Set.mem_Ici.mpr (by linarith [hx.2] : (0 : ℝ) ≤ 1 - x))
    (Set.mem_Ici.mpr (by linarith [hy.2] : (0 : ℝ) ≤ 1 - y)) ha hb hab
  simp only [smul_eq_mul] at h1 h2 ⊢
  have e : a * (1 - x) + b * (1 - y) = 1 - (a * x + b * y) := by
    have : b = 1 - a := by linarith
    subst this; ring
  rw [e] at h2
  rw [dq_eq q _ hq0 hq1, dq_eq q _ hq0 hq1, dq_eq q _ hq0 hq1]
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  rw [mul_div_assoc', mul_div_assoc', ← add_div, div_le_div_iff_of_pos_right hl2]
  have : b = 1 - a := by linarith
  subst this
  nlinarith

/-- `D(·‖q)` is nondecreasing on `[q, 1]`. -/
lemma dq_mono_right (q l l' : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (hql : q ≤ l) (hll : l ≤ l')
    (hl1 : l' ≤ 1) : dq q l ≤ dq q l' := by
  rcases eq_or_lt_of_le (hql.trans hll) with h | h
  · have : l = l' := by linarith
    rw [this]
  · set θ := (l' - l) / (l' - q) with hθ
    have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (by linarith)
    have hθ1 : θ ≤ 1 := by rw [hθ, div_le_one (by linarith)]; linarith
    have hl : l = θ * q + (1 - θ) * l' := by rw [hθ]; field_simp; ring
    have hconv := (dq_convex q hq0 hq1).2 (⟨hq0.le, hq1.le⟩ : q ∈ Set.Icc (0 : ℝ) 1)
      (⟨by linarith, hl1⟩ : l' ∈ Set.Icc (0 : ℝ) 1) hθ0 (by linarith : (0 : ℝ) ≤ 1 - θ)
      (by ring)
    simp only [smul_eq_mul] at hconv
    rw [← hl, dq_self q hq0 hq1] at hconv
    have := dq_nonneg q l' hq0 hq1 (by linarith) hl1
    nlinarith

/-- `D(·‖q)` is nonincreasing on `[0, q]`. -/
lemma dq_mono_left (q l l' : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (hl0 : 0 ≤ l) (hll : l ≤ l')
    (hlq : l' ≤ q) : dq q l' ≤ dq q l := by
  rcases eq_or_lt_of_le (hll.trans hlq) with h | h
  · have : l = l' := by linarith
    rw [this]
  · set θ := (l' - l) / (q - l) with hθ
    have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (by linarith)
    have hθ1 : θ ≤ 1 := by rw [hθ, div_le_one (by linarith)]; linarith
    have hl : l' = θ * q + (1 - θ) * l := by rw [hθ]; field_simp; ring
    have hconv := (dq_convex q hq0 hq1).2 (⟨hq0.le, hq1.le⟩ : q ∈ Set.Icc (0 : ℝ) 1)
      (⟨hl0, by linarith⟩ : l ∈ Set.Icc (0 : ℝ) 1) hθ0 (by linarith : (0 : ℝ) ≤ 1 - θ)
      (by ring)
    simp only [smul_eq_mul] at hconv
    rw [← hl, dq_self q hq0 hq1] at hconv
    have := dq_nonneg q l hq0 hq1 hl0 (by linarith)
    nlinarith

section
variable (p : ℝ)

/-- `g(l) = D(l‖p) − H̄(l)`. -/
noncomputable def g (l : ℝ) : ℝ := dq p l - Hbar l

/-- The minimizer `λ* = √p/(√p + √(1−p))`. -/
noncomputable def ls : ℝ := Real.sqrt p / (Real.sqrt p + Real.sqrt (1 - p))

/-- `s = √p + √(1−p)`. -/
noncomputable def sp : ℝ := Real.sqrt p + Real.sqrt (1 - p)

end

lemma sp_pos {p : ℝ} (hp0 : 0 < p) : 0 < sp p := by
  unfold sp; have := Real.sqrt_pos.mpr hp0; positivity

lemma ls_props {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    0 < ls p ∧ ls p ≤ 1 / 2 ∧ 1 - ls p = Real.sqrt (1 - p) / sp p := by
  have h1 := Real.sqrt_pos.mpr hp0
  have h2 : 0 < Real.sqrt (1 - p) := Real.sqrt_pos.mpr (by linarith)
  have hs := sp_pos hp0
  refine ⟨div_pos h1 hs, ?_, ?_⟩
  · unfold ls
    rw [div_le_iff₀ (by positivity)]
    have : Real.sqrt p ≤ Real.sqrt (1 - p) := Real.sqrt_le_sqrt (by linarith)
    linarith
  · have hs' : 0 < Real.sqrt p + Real.sqrt (1 - p) := by positivity
    unfold ls sp
    field_simp
    ring

lemma g_low {p l : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) (hl0 : 0 ≤ l) (hl1 : l ≤ 1 / 2) :
    g p l = 2 * dq (ls p) l - 2 * logb 2 (sp p) := by
  obtain ⟨hls0, hls1, hls2⟩ := ls_props hp0 hp1
  have hs := sp_pos hp0
  have h1 := Real.sqrt_pos.mpr hp0
  have h2 : 0 < Real.sqrt (1 - p) := Real.sqrt_pos.mpr (by linarith)
  unfold g Hbar H2
  rw [min_eq_left hl1, dq_eq p l hp0 (by linarith), dq_eq (ls p) l hls0 (by linarith)]
  unfold logb Real.binEntropy
  rw [Real.log_inv, Real.log_inv]
  have hlogp : log p = 2 * log (ls p) + 2 * log (sp p) := by
    have : ls p * sp p = Real.sqrt p := by
      have hs' : 0 < Real.sqrt p + Real.sqrt (1 - p) := by positivity
      unfold ls sp; field_simp
    rw [← mul_add, ← Real.log_mul hls0.ne' hs.ne', this, Real.log_sqrt hp0.le]
    ring
  have hlogq : log (1 - p) = 2 * log (1 - ls p) + 2 * log (sp p) := by
    have : (1 - ls p) * sp p = Real.sqrt (1 - p) := by rw [hls2]; field_simp
    rw [← mul_add, ← Real.log_mul (by linarith) hs.ne', this, Real.log_sqrt (by linarith)]
    ring
  rw [hlogp, hlogq]
  field_simp
  ring

lemma g_high {p l : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) (hl : 1 / 2 ≤ l) :
    g p l = dq p l - 1 := by
  unfold g Hbar H2
  rw [min_eq_right hl]
  have : Real.binEntropy (1 / 2) = Real.log 2 := by
    rw [one_div]; exact Real.binEntropy_two_inv
  rw [this, div_self (Real.log_pos (by norm_num)).ne']

lemma g_ls {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    g p (ls p) = -Real.logb 2 (1 + 2 * Real.sqrt (p * (1 - p))) := by
  obtain ⟨hls0, hls1, hls2⟩ := ls_props hp0 hp1
  rw [g_low hp0 hp1 hls0.le hls1, dq_self _ hls0 (by linarith), mul_zero, zero_sub]
  have hs := sp_pos hp0
  have e : sp p ^ 2 = 1 + 2 * Real.sqrt (p * (1 - p)) := by
    unfold sp
    rw [add_sq, Real.sq_sqrt hp0.le, Real.sq_sqrt (by linarith), Real.sqrt_mul hp0.le]
    ring
  rw [← e, Real.logb_pow]
  push_cast
  ring

/-- `g` is nonincreasing on `[0, λ*]`. -/
lemma g_dec {p l l' : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) (hl0 : 0 ≤ l) (hll : l ≤ l')
    (hl' : l' ≤ ls p) : g p l' ≤ g p l := by
  obtain ⟨hls0, hls1, hls2⟩ := ls_props hp0 hp1
  rw [g_low hp0 hp1 hl0 (by linarith), g_low hp0 hp1 (by linarith) (by linarith)]
  have := dq_mono_left (ls p) l l' hls0 (by linarith) hl0 hll hl'
  linarith

/-- `g` is nondecreasing on `[λ*, 1]`. -/
lemma g_inc {p l l' : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) (hl : ls p ≤ l) (hll : l ≤ l')
    (hl' : l' ≤ 1) : g p l ≤ g p l' := by
  obtain ⟨hls0, hls1, hls2⟩ := ls_props hp0 hp1
  have lowpart : ∀ a b : ℝ, ls p ≤ a → a ≤ b → b ≤ 1 / 2 → g p a ≤ g p b := by
    intro a b ha hab hb
    rw [g_low hp0 hp1 (by linarith) (by linarith), g_low hp0 hp1 (by linarith) hb]
    have := dq_mono_right (ls p) a b hls0 (by linarith) ha hab (by linarith)
    linarith
  have highpart : ∀ a b : ℝ, 1 / 2 ≤ a → a ≤ b → b ≤ 1 → g p a ≤ g p b := by
    intro a b ha hab hb
    rw [g_high hp0 hp1 ha, g_high hp0 hp1 (by linarith)]
    have := dq_mono_right p a b hp0 (by linarith) (by linarith) hab hb
    linarith
  by_cases h1 : l' ≤ 1 / 2
  · exact lowpart l l' hl hll h1
  · by_cases h2 : 1 / 2 ≤ l
    · exact highpart l l' h2 hll hl'
    · push_neg at h1 h2
      exact (lowpart l (1 / 2) hl h2.le le_rfl).trans (highpart (1 / 2) l' le_rfl h1.le hl')

lemma cond_iff {p l : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    p ≤ l ^ 2 / (l ^ 2 + (1 - l) ^ 2) ↔ ls p ≤ l := by
  have hs := sp_pos hp0
  have h1 := Real.sqrt_pos.mpr hp0
  have h2 : 0 < Real.sqrt (1 - p) := Real.sqrt_pos.mpr (by linarith)
  have hden : 0 < l ^ 2 + (1 - l) ^ 2 := by nlinarith
  rw [le_div_iff₀ hden]
  unfold ls
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < Real.sqrt p + Real.sqrt (1 - p))]
  -- `√p (1-l) ≤ l √(1-p)` iff squares
  have key : Real.sqrt p * (1 - l) ≤ l * Real.sqrt (1 - p) ↔
      p * (1 - l) ^ 2 ≤ l ^ 2 * (1 - p) := by
    have ha : 0 ≤ Real.sqrt p * (1 - l) := mul_nonneg h1.le (by linarith)
    have hb : 0 ≤ l * Real.sqrt (1 - p) := mul_nonneg hl0 h2.le
    rw [← pow_le_pow_iff_left₀ ha hb two_ne_zero, mul_pow, mul_pow, Real.sq_sqrt hp0.le,
      Real.sq_sqrt (by linarith)]
  constructor
  · intro h
    have : p * (1 - l) ^ 2 ≤ l ^ 2 * (1 - p) := by nlinarith
    have := key.mpr this
    nlinarith
  · intro h
    have : Real.sqrt p * (1 - l) ≤ l * Real.sqrt (1 - p) := by nlinarith
    have := key.mp this
    nlinarith

lemma cond_iff2 {p l : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    l ^ 2 / (l ^ 2 + (1 - l) ^ 2) ≤ p ↔ l ≤ ls p := by
  have h1 := Real.sqrt_pos.mpr hp0
  have h2 : 0 < Real.sqrt (1 - p) := Real.sqrt_pos.mpr (by linarith)
  have hden : 0 < l ^ 2 + (1 - l) ^ 2 := by nlinarith
  rw [div_le_iff₀ hden]
  unfold ls
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < Real.sqrt p + Real.sqrt (1 - p))]
  have key : l * Real.sqrt (1 - p) ≤ Real.sqrt p * (1 - l) ↔
      l ^ 2 * (1 - p) ≤ p * (1 - l) ^ 2 := by
    have ha : 0 ≤ Real.sqrt p * (1 - l) := mul_nonneg h1.le (by linarith)
    have hb : 0 ≤ l * Real.sqrt (1 - p) := mul_nonneg hl0 h2.le
    rw [← pow_le_pow_iff_left₀ hb ha two_ne_zero, mul_pow, mul_pow, Real.sq_sqrt hp0.le,
      Real.sq_sqrt (by linarith)]
  constructor
  · intro h
    have : l ^ 2 * (1 - p) ≤ p * (1 - l) ^ 2 := by nlinarith
    have := key.mpr this
    nlinarith
  · intro h
    have : l * Real.sqrt (1 - p) ≤ Real.sqrt p * (1 - l) := by nlinarith
    have := key.mp this
    nlinarith

end L22

/-- **Lemma 22** (Minimizer and minimum of `D(·‖p) − H̄(·)` over an interval; arXiv:2609.31596v1,
Lemma 22, p. 61). Let `0 < p ≤ 1/2` and `0 ≤ λ₁ ≤ λ₂ ≤ 1`. The function `D(λ‖p) − H̄(λ)` attains its
minimum over `[λ₁, λ₂]` at `λ_min = min{max{λ*, λ₁}, λ₂}`, `λ* = √p/(√p + √(1−p))` (C59), and the
minimum equals `D(λ₁‖p) − H̄(λ₁)` if `p ≤ λ₁²/(λ₁² + (1−λ₁)²)`, `D(λ₂‖p) − H̄(λ₂)` if
`p ≥ λ₂²/(λ₂² + (1−λ₂)²)`, and `−log₂(1 + 2√(p(1−p)))` otherwise (C60). -/
theorem solution (p l₁ l₂ : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) (h0 : 0 ≤ l₁) (h12 : l₁ ≤ l₂)
    (h1 : l₂ ≤ 1) :
    let G : ℝ → EReal := fun l => klB l p - ((Hbar l : ℝ) : EReal)
    let ls : ℝ := Real.sqrt p / (Real.sqrt p + Real.sqrt (1 - p))
    let lmin : ℝ := min (max ls l₁) l₂
    (lmin ∈ Set.Icc l₁ l₂ ∧ ∀ l ∈ Set.Icc l₁ l₂, G lmin ≤ G l) ∧
      (⨅ l ∈ Set.Icc l₁ l₂, G l) =
        (if p ≤ l₁ ^ 2 / (l₁ ^ 2 + (1 - l₁) ^ 2) then G l₁
        else if l₂ ^ 2 / (l₂ ^ 2 + (1 - l₂) ^ 2) ≤ p then G l₂
        else ((-Real.logb 2 (1 + 2 * Real.sqrt (p * (1 - p))) : ℝ) : EReal)) := by
  intro G ls' lmin
  have hG : ∀ l, G l = ((L22.g p l : ℝ) : EReal) := by
    intro l
    show klB l p - _ = _
    rw [L22.klB_eq l p hp0 (by linarith)]
    unfold L22.g
    rw [EReal.coe_sub]
  have hlmin : lmin = min (max (L22.ls p) l₁) l₂ := rfl
  obtain ⟨hls0, hls1, -⟩ := L22.ls_props hp0 hp1
  have hmem : lmin ∈ Set.Icc l₁ l₂ := by
    rw [hlmin]; exact ⟨le_min (le_max_right _ _) h12, min_le_right _ _⟩
  have hminR : ∀ l ∈ Set.Icc l₁ l₂, L22.g p lmin ≤ L22.g p l := by
    intro l hl
    by_cases hA : L22.ls p ≤ l₁
    · have : lmin = l₁ := by rw [hlmin, max_eq_right hA, min_eq_left h12]
      rw [this]; exact L22.g_inc hp0 hp1 hA hl.1 (hl.2.trans h1)
    · push_neg at hA
      by_cases hB : l₂ ≤ L22.ls p
      · have : lmin = l₂ := by rw [hlmin, max_eq_left hA.le, min_eq_right hB]
        rw [this]; exact L22.g_dec hp0 hp1 (h0.trans hl.1) hl.2 hB
      · push_neg at hB
        have : lmin = L22.ls p := by rw [hlmin, max_eq_left hA.le, min_eq_left hB.le]
        rw [this]
        by_cases hl' : l ≤ L22.ls p
        · exact L22.g_dec hp0 hp1 (h0.trans hl.1) hl' le_rfl
        · push_neg at hl'
          exact L22.g_inc hp0 hp1 le_rfl hl'.le (hl.2.trans h1)
  refine ⟨⟨hmem, fun l hl => ?_⟩, ?_⟩
  · rw [hG, hG]; exact EReal.coe_le_coe_iff.mpr (hminR l hl)
  · have hinf : (⨅ l ∈ Set.Icc l₁ l₂, G l) = G lmin := by
      apply le_antisymm
      · exact iInf₂_le lmin hmem
      · exact le_iInf₂ (fun l hl => by rw [hG, hG]; exact EReal.coe_le_coe_iff.mpr (hminR l hl))
    rw [hinf]
    have hc1 := L22.cond_iff hp0 hp1 h0 (h12.trans h1)
    have hc2 := L22.cond_iff2 hp0 hp1 (h0.trans h12) h1
    split_ifs with H1 H2
    · have hA := hc1.mp H1
      have : lmin = l₁ := by rw [hlmin, max_eq_right hA, min_eq_left h12]
      rw [this]
    · have hA : l₁ < L22.ls p := lt_of_not_ge (fun h => H1 (hc1.mpr h))
      have hB := hc2.mp H2
      have : lmin = l₂ := by rw [hlmin, max_eq_left hA.le, min_eq_right hB]
      rw [this]
    · have hA : l₁ < L22.ls p := lt_of_not_ge (fun h => H1 (hc1.mpr h))
      have hB : L22.ls p < l₂ := lt_of_not_ge (fun h => H2 (hc2.mpr h))
      have : lmin = L22.ls p := by rw [hlmin, max_eq_left hA.le, min_eq_left hB.le]
      rw [this, hG, L22.g_ls hp0 hp1]

