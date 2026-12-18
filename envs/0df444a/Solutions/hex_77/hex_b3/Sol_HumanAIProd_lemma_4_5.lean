-- Prove2me | solution 1 for HumanAIProd.lemma_4_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:40:24.11511+00:00
-- url     : https://prove2.me/submissions/60b822de-0bd2-472b-a0cf-f99b3f2fadc2

import Definitions.hex_b5.hex_e4.Def_HumanAIProd_Model
import Definitions.hex_f4.hex_d7.Def_HumanAIProd_Literacy

namespace HumanAIProd

open Set Filter

/-- The set of maximizers over `[0, ∞)`. -/
def maxSet (f : ℝ → ℝ) : Set ℝ := {e : ℝ | 0 ≤ e ∧ ∀ e' : ℝ, 0 ≤ e' → f e' ≤ f e}

theorem hap_lm_spec {f : ℝ → ℝ} (hc : Continuous f) {R : ℝ}
    (hR : ∀ x, R ≤ x → f x < f 0) :
    largestMaximizer f ∈ maxSet f ∧ ∀ m ∈ maxSet f, m ≤ largestMaximizer f := by
  set K := Icc (0:ℝ) (max R 0) with hK
  have hKc : IsCompact K := isCompact_Icc
  have hKne : K.Nonempty := ⟨0, le_refl _, le_max_right _ _⟩
  obtain ⟨x0, hx0K, hx0⟩ := hKc.exists_isMaxOn hKne hc.continuousOn
  have h0K : (0:ℝ) ∈ K := ⟨le_refl _, le_max_right _ _⟩
  have hx0M : x0 ∈ maxSet f := by
    refine ⟨hx0K.1, fun e' he' => ?_⟩
    by_cases h : e' ≤ max R 0
    · exact hx0 ⟨he', h⟩
    · have : R ≤ e' := by linarith [le_max_left R 0]
      exact le_trans (le_of_lt (hR e' this)) (hx0 h0K)
  have hMsub : maxSet f ⊆ K := by
    intro m hm
    refine ⟨hm.1, ?_⟩
    by_contra h
    push Not at h
    have := hR m (by linarith [le_max_left R 0])
    linarith [hm.2 0 (le_refl _)]
  have hbdd : BddAbove (maxSet f) := ⟨max R 0, fun m hm => (hMsub hm).2⟩
  have hMeq : maxSet f = Ici 0 ∩ f ⁻¹' (Ici (f x0)) := by
    ext e; constructor
    · intro he; exact ⟨he.1, he.2 x0 hx0M.1⟩
    · rintro ⟨he0, he1⟩
      exact ⟨he0, fun e' he' => le_trans (hx0M.2 e' he') he1⟩
  have hclosed : IsClosed (maxSet f) := by
    rw [hMeq]; exact isClosed_Ici.inter (isClosed_Ici.preimage hc)
  have hmem : sSup (maxSet f) ∈ maxSet f := hclosed.csSup_mem ⟨x0, hx0M⟩ hbdd
  exact ⟨hmem, fun m hm => le_csSup hbdd hm⟩

/-- If `M` is exactly characterized: `e0 ∈ maxSet f` and every maximizer is `≤ e0`, then
`largestMaximizer f = e0`. -/
theorem hap_lm_eq {f : ℝ → ℝ} {e0 : ℝ} (he0 : e0 ∈ maxSet f)
    (hle : ∀ m ∈ maxSet f, m ≤ e0) : largestMaximizer f = e0 := by
  have hbdd : BddAbove (maxSet f) := ⟨e0, hle⟩
  apply le_antisymm
  · exact csSup_le ⟨e0, he0⟩ hle
  · exact le_csSup hbdd he0

theorem hap_xstar_spec {p : ℝ → ℝ} {γ : ℝ} (hp : IsProductionFn p γ) :
    xstar p γ ∈ maxSet (fun x => p x - γ * x) ∧
      ∀ m ∈ maxSet (fun x => p x - γ * x), m ≤ xstar p γ := by
  obtain ⟨c, hcγ, hev⟩ := hp.growth
  obtain ⟨R0, hR0⟩ := eventually_atTop.1 hev
  apply hap_lm_spec (hp.diff.continuous.sub (continuous_const.mul continuous_id)) (R := max R0 1)
  intro x hx
  have hx1 : 1 ≤ x := le_trans (le_max_right _ _) hx
  have := hR0 x (le_trans (le_max_left _ _) hx)
  have h0 := hp.nonneg 0 (le_refl _)
  show p x - γ * x < p 0 - γ * 0
  nlinarith

theorem hap_xstar_nonneg {p : ℝ → ℝ} {γ : ℝ} (hp : IsProductionFn p γ) : 0 ≤ xstar p γ :=
  (hap_xstar_spec hp).1.1

/-- A concave function on `[0, ∞)` that is maximized at `x0 ≥ 0` is nonincreasing on `[x0, ∞)`;
strict version: if `x0 < y < z` and `g z < g x0` then `g z < g y`. -/
theorem hap_concave_strict {g : ℝ → ℝ} (hg : ConcaveOn ℝ (Ici 0) g) {x0 y z : ℝ}
    (hx0 : 0 ≤ x0) (hxy : x0 < y) (hyz : y < z) (hz : g z < g x0) : g z < g y := by
  have hz0 : 0 ≤ z := by linarith
  set t := (z - y) / (z - x0) with ht
  have hzx : 0 < z - x0 := by linarith
  have ht0 : 0 < t := div_pos (by linarith) hzx
  have ht1 : t < 1 := by rw [div_lt_one hzx]; linarith
  have htm : t * (z - x0) = z - y := by rw [ht]; field_simp
  have hyeq : t * x0 + (1 - t) * z = y := by linear_combination -htm
  have := hg.2 (show x0 ∈ Ici (0:ℝ) from hx0) (show z ∈ Ici (0:ℝ) from hz0) ht0.le
    (show (0:ℝ) ≤ 1 - t by linarith) (show t + (1 - t) = 1 by ring)
  simp only [smul_eq_mul] at this
  rw [hyeq] at this
  nlinarith

end HumanAIProd

namespace HumanAIProd

open Set Filter

/-- Shifting a concave function and subtracting a linear term keeps it concave. -/
theorem hap_concave_shift {p : ℝ → ℝ} (hp : ConcaveOn ℝ (Ici 0) p) (H c : ℝ) (hH : 0 ≤ H) :
    ConcaveOn ℝ (Ici 0) (fun e => p (e + H) - c * e) := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
  have hx' : x + H ∈ Ici (0:ℝ) := by simp only [mem_Ici] at hx ⊢; linarith
  have hy' : y + H ∈ Ici (0:ℝ) := by simp only [mem_Ici] at hy ⊢; linarith
  have h1 := hp.2 hx' hy' ha hb hab
  simp only [smul_eq_mul] at h1 ⊢
  have he : a * (x + H) + b * (y + H) = a * x + b * y + H := by
    rw [← sub_eq_zero]; linear_combination H * hab
  rw [he] at h1
  nlinarith

/-- Proposition 2.3, effort part, for a fixed offset `H = h(s, a) ≥ 0`. -/
theorem hap_effort_basic {p : ℝ → ℝ} {γ : ℝ} (hp : IsProductionFn p γ) {H : ℝ} (hH : 0 ≤ H) :
    largestMaximizer (fun e => p (e + H) - γ * e) = max (xstar p γ - H) 0 := by
  obtain ⟨hxM, hxle⟩ := hap_xstar_spec hp
  set xs := xstar p γ with hxs
  have hgc : ConcaveOn ℝ (Ici 0) (fun x => p x - γ * x) := by
    simpa using hap_concave_shift hp.concave 0 γ (le_refl 0)
  rcases le_or_gt H xs with hle | hlt
  · rw [max_eq_left (by linarith)]
    apply hap_lm_eq
    · refine ⟨by linarith, fun e' he' => ?_⟩
      have := hxM.2 (e' + H) (by linarith)
      simp only [sub_add_cancel]
      linarith
    · intro m hm
      have hmM : m + H ∈ maxSet (fun x => p x - γ * x) := by
        refine ⟨by linarith [hm.1], fun x hx => ?_⟩
        simp only
        rcases le_or_gt H x with hHx | hxH
        · have := hm.2 (x - H) (by linarith)
          simp only [sub_add_cancel] at this
          linarith
        · have h1 := hxM.2 x hx
          have h2 := hm.2 (xs - H) (by linarith)
          simp only [sub_add_cancel] at h2 h1
          linarith
      linarith [hxle _ hmM]
  · rw [max_eq_right (by linarith)]
    apply hap_lm_eq
    · refine ⟨le_refl 0, fun e' he' => ?_⟩
      simp only [zero_add, mul_zero, sub_zero]
      rcases eq_or_lt_of_le he' with h0 | hpos
      · subst h0; simp
      · have hz : (fun x => p x - γ * x) (e' + H) ≤ (fun x => p x - γ * x) xs :=
          hxM.2 _ (by linarith)
        rcases eq_or_lt_of_le hz with heq | hlt2
        · -- `e' + H` is a maximizer larger than `xs`: impossible
          have hmM : e' + H ∈ maxSet (fun x => p x - γ * x) :=
            ⟨by linarith, fun x hx => by rw [heq]; exact hxM.2 x hx⟩
          linarith [hxle _ hmM]
        · have := hap_concave_strict hgc hxM.1 hlt (show H < e' + H by linarith) hlt2
          linarith
    · intro m hm
      by_contra hpos
      push Not at hpos
      have hz : (fun x => p x - γ * x) (m + H) ≤ (fun x => p x - γ * x) xs :=
        hxM.2 _ (by linarith)
      rcases eq_or_lt_of_le hz with heq | hlt2
      · have hmM : m + H ∈ maxSet (fun x => p x - γ * x) :=
          ⟨by linarith, fun x hx => by rw [heq]; exact hxM.2 x hx⟩
        linarith [hxle _ hmM]
      · have := hap_concave_strict hgc hxM.1 hlt (show H < m + H by linarith) hlt2
        have h0 := hm.2 0 (le_refl 0)
        simp only [zero_add, mul_zero, sub_zero] at this h0
        linarith

end HumanAIProd

namespace HumanAIProd

open Set

theorem hap_lm_of_strictAnti {f : ℝ → ℝ} (hf : StrictAntiOn f (Ici 0)) :
    largestMaximizer f = 0 := by
  apply hap_lm_eq
  · refine ⟨le_refl 0, fun e' he' => hf.antitoneOn (show (0:ℝ) ∈ Ici (0:ℝ) from mem_Ici.2 (le_refl (0:ℝ))) he' he'⟩
  · intro m hm
    by_contra h
    push Not at h
    have := hf (show (0:ℝ) ∈ Ici (0:ℝ) from mem_Ici.2 (le_refl (0:ℝ))) (show m ∈ Ici (0:ℝ) from hm.1) h
    linarith [hm.2 0 (le_refl 0)]

theorem hap_maxSet_ge {f : ℝ → ℝ} {y : ℝ} (hy : 0 ≤ y) (hf : StrictMonoOn f (Icc 0 y))
    {m : ℝ} (hm : m ∈ maxSet f) : y ≤ m := by
  by_contra h
  push Not at h
  have := hf ⟨hm.1, h.le⟩ ⟨hy, le_refl y⟩ h
  linarith [hm.2 y hy]

end HumanAIProd

namespace HumanAIProd

open Set Finset

theorem hap_lm_nonneg (f : ℝ → ℝ) : 0 ≤ largestMaximizer f :=
  Real.sSup_nonneg (fun _ hx => hx.1)

theorem hap_skill_mono {N : ℕ} {s : ℕ → ℝ} (hS : IsSkillSet N s) {i j : ℕ} (hi : 1 ≤ i)
    (hij : i ≤ j) (hj : j ≤ N) : s i ≤ s j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_refl _
  | succ n hin ih =>
    exact le_trans (ih (by omega)) (le_of_lt (hS.2.2 n (by omega) (by omega)))

theorem hap_skill_strict {N : ℕ} {s : ℕ → ℝ} (hS : IsSkillSet N s) {i j : ℕ} (hi : 1 ≤ i)
    (hij : i < j) (hj : j ≤ N) : s i < s j :=
  lt_of_lt_of_le (hS.2.2 i hi (by omega)) (hap_skill_mono hS (by omega) hij hj)

theorem hap_skill_nonneg {N : ℕ} {s : ℕ → ℝ} (hS : IsSkillSet N s) {i : ℕ} (hi : 1 ≤ i)
    (hiN : i ≤ N) : 0 ≤ s i :=
  le_trans hS.2.1 (hap_skill_mono hS (le_refl 1) hi hiN)

/-- The denominator of the stationary distribution. -/
noncomputable def statDen (N : ℕ) (r : ℕ → ℝ) (μ : ℝ) : ℝ :=
  ∑ j ∈ Icc 1 N, ∏ i ∈ Ico 1 j, r i / μ

theorem stationary_eq (N : ℕ) (r : ℕ → ℝ) (μ : ℝ) (k : ℕ) :
    stationary N r μ k = (∏ i ∈ Ico 1 k, r i / μ) / statDen N r μ := rfl

theorem statDen_ge_one {N : ℕ} (hN : 1 ≤ N) {r : ℕ → ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hr : ∀ i, 0 ≤ r i) : 1 ≤ statDen N r μ := by
  unfold statDen
  rw [Finset.Icc_eq_cons_Ioc hN, Finset.sum_cons]
  simp only [Finset.Ico_self, Finset.prod_empty]
  have : 0 ≤ ∑ j ∈ Ioc 1 N, ∏ i ∈ Ico 1 j, r i / μ :=
    Finset.sum_nonneg (fun j _ => Finset.prod_nonneg (fun i _ => div_nonneg (hr i) hμ.le))
  linarith

theorem stationary_nonneg {N : ℕ} (hN : 1 ≤ N) {r : ℕ → ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hr : ∀ i, 0 ≤ r i) (k : ℕ) : 0 ≤ stationary N r μ k := by
  rw [stationary_eq]
  exact div_nonneg (Finset.prod_nonneg (fun i _ => div_nonneg (hr i) hμ.le))
    (le_trans zero_le_one (statDen_ge_one hN hμ hr))

theorem stationary_le_prod {N : ℕ} (hN : 1 ≤ N) {r : ℕ → ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hr : ∀ i, 0 ≤ r i) (k : ℕ) : stationary N r μ k ≤ ∏ i ∈ Ico 1 k, r i / μ := by
  rw [stationary_eq]
  exact div_le_self (Finset.prod_nonneg (fun i _ => div_nonneg (hr i) hμ.le))
    (statDen_ge_one hN hμ hr)

end HumanAIProd

namespace HumanAIProd

open Set Filter Topology

/-- If `u(e) ≤ u(e₀)` on `[0, e₀]` and `u(e) < u(e₀)` for `e > e₀`, the largest maximizer is `e₀`. -/
theorem hap_lm_eq_of {u : ℝ → ℝ} {e0 : ℝ} (he0 : 0 ≤ e0) (hle : ∀ e, 0 ≤ e → e ≤ e0 → u e ≤ u e0)
    (hlt : ∀ e, e0 < e → u e < u e0) : largestMaximizer u = e0 := by
  apply hap_lm_eq
  · refine ⟨he0, fun e he => ?_⟩
    rcases le_or_gt e e0 with h | h
    · exact hle e he h
    · exact (hlt e h).le
  · intro m hm
    by_contra h; push Not at h
    have := hlt m h
    linarith [hm.2 e0 he0]

section minlin

variable {β : ℝ}

theorem minlin_le_one (β x : ℝ) : min 1 (β * x) ≤ 1 := min_le_left _ _

theorem minlin_le_lin (β x : ℝ) : min 1 (β * x) ≤ β * x := min_le_right _ _

theorem minlin_eq_one (hβ : 0 < β) {x : ℝ} (hx : 1 / β ≤ x) : min 1 (β * x) = 1 := by
  apply min_eq_left
  rw [div_le_iff₀ hβ] at hx; linarith

theorem minlin_eq_lin (hβ : 0 < β) {x : ℝ} (hx : x ≤ 1 / β) : min 1 (β * x) = β * x := by
  apply min_eq_right
  rw [le_div_iff₀ hβ] at hx; linarith

theorem minlin_lip (hβ : 0 < β) {x y : ℝ} (hxy : x ≤ y) :
    min 1 (β * y) - min 1 (β * x) ≤ β * (y - x) := by
  rcases le_total 1 (β * x) with h | h
  · rw [min_eq_left h, min_eq_left (by nlinarith)]; nlinarith
  · rw [min_eq_right h]
    have := min_le_right 1 (β * y)
    linarith

end minlin

/-- Lemma 4.5, effort part: for `p(x) = min(1, βx)` and `h(s, a) = s + a`. -/
theorem lit_effort {β γ : ℝ} (hγ : 0 < γ) (hβ : γ < β) {s abar q : ℝ} (hs : 0 ≤ s)
    (ha : 0 ≤ abar) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    effort (fun x => min 1 (β * x)) (fun s a => s + a) γ s abar q =
      if q ≤ (β - γ) / β then max (1 / β - s) 0 else max (1 / β - s - abar) 0 := by
  have hβ0 : 0 < β := by linarith
  have hT : β * (1 / β) = 1 := by field_simp
  unfold effort
  split_ifs with hq
  · have hqβ : γ ≤ (1 - q) * β := by
      rw [le_div_iff₀ hβ0] at hq; linarith
    apply hap_lm_eq_of (le_max_right _ _)
    · intro e he hee0
      -- only when `e₀ = 1/β − s > 0`
      rcases le_total (1 / β - s) 0 with h0 | h0
      · rw [max_eq_right h0] at hee0 ⊢
        have : e = 0 := le_antisymm hee0 he
        rw [this]
      · rw [max_eq_left h0] at hee0 ⊢
        simp only
        rw [minlin_eq_one hβ0 (show 1 / β ≤ 1 / β - s + (s + abar) by linarith),
          minlin_eq_one hβ0 (show 1 / β ≤ 1 / β - s + (s + 0) by linarith)]
        have h1 := minlin_le_one β (e + (s + abar))
        have h2 := minlin_le_lin β (e + (s + 0))
        have ht : 0 ≤ 1 / β - s - e := by linarith
        have h3 : (1 - q) * min 1 (β * (e + (s + 0))) ≤ (1 - q) * (β * (e + (s + 0))) :=
          mul_le_mul_of_nonneg_left h2 (by linarith)
        have h4 : q * min 1 (β * (e + (s + abar))) ≤ q * 1 := mul_le_mul_of_nonneg_left h1 hq0
        nlinarith [mul_nonneg ht (sub_nonneg.2 hqβ)]
    · intro e he
      have hsT : 1 / β ≤ e + (s + 0) := by
        have := le_max_left (1 / β - s) 0; linarith
      simp only
      rw [minlin_eq_one hβ0 hsT, minlin_eq_one hβ0 (by linarith : 1 / β ≤ e + (s + abar))]
      have hm0 : 0 ≤ max (1 / β - s) 0 := le_max_right _ _
      rw [minlin_eq_one hβ0 (show 1 / β ≤ max (1 / β - s) 0 + (s + 0) by
          have := le_max_left (1 / β - s) 0; linarith),
        minlin_eq_one hβ0 (show 1 / β ≤ max (1 / β - s) 0 + (s + abar) by
          have := le_max_left (1 / β - s) 0; linarith)]
      nlinarith
  · push Not at hq
    have hqβ : (1 - q) * β < γ := by
      rw [div_lt_iff₀ hβ0] at hq; linarith
    set e0 := max (1 / β - s - abar) 0 with he0
    have he00 : 0 ≤ e0 := le_max_right _ _
    have hTa : 1 / β ≤ e0 + (s + abar) := by have := le_max_left (1 / β - s - abar) 0; linarith
    apply hap_lm_eq_of he00
    · intro e he hee0
      rcases le_total (1 / β - s - abar) 0 with h0 | h0
      · have he0z : e0 = 0 := by rw [he0]; exact max_eq_right h0
        rw [he0z] at hee0
        have : e = 0 := le_antisymm hee0 he
        rw [this, he0z]
      · have he0e : e0 = 1 / β - s - abar := max_eq_left h0
        simp only
        rw [minlin_eq_lin hβ0 (show e + (s + abar) ≤ 1 / β by linarith),
          minlin_eq_lin hβ0 (show e + (s + 0) ≤ 1 / β by linarith),
          minlin_eq_lin hβ0 (show e0 + (s + abar) ≤ 1 / β by linarith),
          minlin_eq_lin hβ0 (show e0 + (s + 0) ≤ 1 / β by linarith)]
        have : 0 ≤ e0 - e := by linarith
        nlinarith [mul_nonneg this (sub_nonneg.2 hβ.le)]
    · intro e he
      simp only
      have h1 : min 1 (β * (e + (s + abar))) ≤ min 1 (β * (e0 + (s + abar))) := by
        rw [minlin_eq_one hβ0 hTa]; exact minlin_le_one β _
      have h2 := minlin_lip hβ0 (show e0 + (s + 0) ≤ e + (s + 0) by linarith)
      have h3 : q * min 1 (β * (e + (s + abar))) ≤ q * min 1 (β * (e0 + (s + abar))) :=
        mul_le_mul_of_nonneg_left h1 hq0
      have h4 : (1 - q) * (min 1 (β * (e + (s + 0))) - min 1 (β * (e0 + (s + 0)))) ≤
          (1 - q) * (β * (e + (s + 0) - (e0 + (s + 0)))) :=
        mul_le_mul_of_nonneg_left h2 (by linarith)
      have h5 : 0 < e - e0 := by linarith
      nlinarith [mul_pos h5 (sub_pos.2 hqβ)]

end HumanAIProd

open HumanAIProd

theorem solution (β γ : ℝ) (hγ : 0 < γ) (hβ : γ < β) (s abar q : ℝ) (hs : 0 ≤ s)
    (ha : 0 ≤ abar) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (q ≤ (β - γ) / β →
        effort (fun x => min 1 (β * x)) (fun s a => s + a) γ s abar q = max (1 / β - s) 0 ∧
          pstar (fun x => min 1 (β * x)) (fun s a => s + a) γ s abar q = 1) ∧
      ((β - γ) / β < q →
        effort (fun x => min 1 (β * x)) (fun s a => s + a) γ s abar q =
            max (1 / β - s - abar) 0 ∧
          pstar (fun x => min 1 (β * x)) (fun s a => s + a) γ s abar q =
            q + (1 - q) * max (min 1 (β * s)) (1 - β * abar)) := by
  have hβ0 : 0 < β := by linarith
  have hE := lit_effort hγ hβ hs ha hq0 hq1
  constructor
  · intro hq
    rw [if_pos hq] at hE
    refine ⟨hE, ?_⟩
    unfold pstar; rw [hE]; dsimp only
    have h1 := le_max_left (1 / β - s) 0
    rw [minlin_eq_one hβ0 (by linarith : 1 / β ≤ max (1 / β - s) 0 + (s + abar)),
      minlin_eq_one hβ0 (by linarith : 1 / β ≤ max (1 / β - s) 0 + (s + 0))]
    ring
  · intro hq
    rw [if_neg (not_le.2 hq)] at hE
    refine ⟨hE, ?_⟩
    unfold pstar; rw [hE]; dsimp only
    have h1 := le_max_left (1 / β - s - abar) 0
    rw [minlin_eq_one hβ0 (by linarith : 1 / β ≤ max (1 / β - s - abar) 0 + (s + abar))]
    congr 1
    · ring
    congr 1
    have hT : β * (1 / β) = 1 := by field_simp
    rcases le_total (1 / β - s - abar) 0 with h0 | h0
    · rw [max_eq_right h0, zero_add, add_zero]
      symm; apply max_eq_left
      rcases le_total 1 (β * s) with h2 | h2
      · rw [min_eq_left h2]; nlinarith
      · rw [min_eq_right h2]; nlinarith
    · rw [max_eq_left h0]
      have : 1 / β - s - abar + (s + 0) = 1 / β - abar := by ring
      rw [this, minlin_eq_lin hβ0 (by linarith : 1 / β - abar ≤ 1 / β)]
      have e1 : β * (1 / β - abar) = 1 - β * abar := by rw [mul_sub, hT]
      rw [e1]
      symm; apply max_eq_right
      have : β * s ≤ 1 - β * abar := by nlinarith
      exact le_trans (min_le_right _ _) this
