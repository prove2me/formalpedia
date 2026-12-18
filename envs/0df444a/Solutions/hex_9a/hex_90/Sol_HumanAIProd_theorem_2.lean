-- Prove2me | solution 1 for HumanAIProd.theorem_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:33:15.068986+00:00
-- url     : https://prove2.me/submissions/14239ed3-b334-481c-8b36-532b38fa81eb

import Definitions.hex_b5.hex_e4.Def_HumanAIProd_Model
import Definitions.hex_b2.hex_33.Def_HumanAIProd_Unreliable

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

open Set Filter Topology MDPFinance.FinancialMarkets

/-- A function antitone on `[a, ∞)` and differentiable at `a` has a nonpositive derivative at `a`. -/
theorem hap_hasDerivAt_nonpos_of_antitoneOn {f : ℝ → ℝ} {a f' : ℝ} (hf : AntitoneOn f (Ici a))
    (hd : HasDerivAt f f' a) : f' ≤ 0 := by
  have h := hd.hasDerivWithinAt (s := Ioi a)
  rw [hasDerivWithinAt_iff_tendsto_slope] at h
  have hs : Ioi a \ {a} = Ioi a := by
    ext y; simp only [Set.mem_sdiff, mem_Ioi, mem_singleton_iff]
    constructor
    · exact fun h => h.1
    · exact fun h => ⟨h, ne_of_gt h⟩
  rw [hs] at h
  apply le_of_tendsto h
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [slope_def_field]
  apply div_nonpos_of_nonpos_of_nonneg
  · have := hf (mem_Ici.2 (le_refl a)) (mem_Ici.2 (le_of_lt hy)) (le_of_lt hy)
    linarith
  · exact le_of_lt (sub_pos.2 hy)

variable {p : ℝ → ℝ} {γ : ℝ}

theorem hap_deriv_nonneg (hp : IsProductionFn p γ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ deriv p x := by
  have h1 := hp.concave.slope_le_deriv (mem_Ici.2 hx) (mem_Ici.2 (by linarith : 0 ≤ x + 1))
    (by linarith : x < x + 1) (hp.diff x)
  have h2 : 0 ≤ slope p x (x + 1) := by
    rw [slope_def_field]
    apply div_nonneg _ (by linarith)
    have := hp.mono (mem_Ici.2 hx) (mem_Ici.2 (by linarith : 0 ≤ x + 1)) (by linarith)
    linarith
  linarith

theorem hap_deriv_antitone (hp : IsProductionFn p γ) : AntitoneOn (deriv p) (Ici 0) :=
  hp.concave.antitoneOn_deriv (fun x _ => hp.diff x)

theorem hap_deriv2_nonpos (hp : IsProductionFn p γ) {x : ℝ} (hx : 0 ≤ x) :
    deriv (deriv p) x ≤ 0 :=
  hap_hasDerivAt_nonpos_of_antitoneOn
    ((hap_deriv_antitone hp).mono (Ici_subset_Ici.2 hx)) (hp.diff2 x).hasDerivAt

theorem hap_strictAnti_deriv (hp : IsProductionFn p γ) (hsc : StrictConcaveOn ℝ (Ici 0) p) :
    StrictAntiOn (deriv p) (Ici 0) :=
  hsc.strictAntiOn_deriv (fun x _ => hp.diff x)

theorem hap_deriv_pos (hp : IsProductionFn p γ) (hsc : StrictConcaveOn ℝ (Ici 0) p) {x : ℝ}
    (hx : 0 ≤ x) : 0 < deriv p x := by
  have := hap_strictAnti_deriv hp hsc (mem_Ici.2 hx) (mem_Ici.2 (by linarith : 0 ≤ x + 1))
    (by linarith : x < x + 1)
  linarith [hap_deriv_nonneg hp (by linarith : 0 ≤ x + 1)]

theorem hap_strictMonoOn_p (hp : IsProductionFn p γ) (hsc : StrictConcaveOn ℝ (Ici 0) p) :
    StrictMonoOn p (Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici 0) hp.diff.continuous.continuousOn
  intro x hx
  rw [interior_Ici] at hx
  exact hap_deriv_pos hp hsc (le_of_lt hx)

/-- The unreliable-AI objective `u(e) = q p(e + H) + (1 − q) p(e + H₀) − γe`. -/
noncomputable def uObj (p : ℝ → ℝ) (γ q H H0 : ℝ) (e : ℝ) : ℝ :=
  q * p (e + H) + (1 - q) * p (e + H0) - γ * e

theorem uObj_hasDerivAt (hp : IsProductionFn p γ) (q H H0 e : ℝ) :
    HasDerivAt (uObj p γ q H H0) (q * deriv p (e + H) + (1 - q) * deriv p (e + H0) - γ) e := by
  have h1 := ((hp.diff (e + H)).hasDerivAt.comp e ((hasDerivAt_id' e).add_const H)).const_mul q
  have h2 := ((hp.diff (e + H0)).hasDerivAt.comp e ((hasDerivAt_id' e).add_const H0)).const_mul (1 - q)
  have h3 := (h1.fun_add h2).fun_sub ((hasDerivAt_id' e).const_mul γ)
  simp only [mul_one] at h3
  exact h3

theorem uObj_continuous (hp : IsProductionFn p γ) (q H H0 : ℝ) : Continuous (uObj p γ q H H0) :=
  continuous_iff_continuousAt.2 fun e => (uObj_hasDerivAt hp q H H0 e).continuousAt

theorem uObj_spec (hp : IsProductionFn p γ) {q H H0 : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hH : 0 ≤ H) (hH0 : 0 ≤ H0) :
    largestMaximizer (uObj p γ q H H0) ∈ maxSet (uObj p γ q H H0) ∧
      ∀ m ∈ maxSet (uObj p γ q H H0), m ≤ largestMaximizer (uObj p γ q H H0) := by
  obtain ⟨c, hcγ, hev⟩ := hp.growth
  obtain ⟨R0, hR0⟩ := eventually_atTop.1 hev
  set K := q * H + (1 - q) * H0 with hK
  have hK0 : 0 ≤ K := by
    have : 0 ≤ 1 - q := by linarith
    positivity
  apply hap_lm_spec (uObj_continuous hp q H H0) (R := max R0 (|c| * K / (γ - c) + 1))
  intro e he
  have he1 : R0 ≤ e := le_trans (le_max_left _ _) he
  have he2 : |c| * K / (γ - c) + 1 ≤ e := le_trans (le_max_right _ _) he
  have hgc : 0 < γ - c := by linarith
  have h1 := hR0 (e + H) (by linarith)
  have h2 := hR0 (e + H0) (by linarith)
  have h0 : 0 ≤ uObj p γ q H H0 0 := by
    unfold uObj
    have := hp.nonneg H (by simpa using hH)
    have := hp.nonneg H0 (by simpa using hH0)
    simp only [zero_add, mul_zero, sub_zero]
    have : 0 ≤ 1 - q := by linarith
    positivity
  have hb : uObj p γ q H H0 e ≤ (c - γ) * e + c * K := by
    unfold uObj
    have : q * p (e + H) ≤ q * (c * (e + H)) := mul_le_mul_of_nonneg_left h1 hq0
    have : (1 - q) * p (e + H0) ≤ (1 - q) * (c * (e + H0)) :=
      mul_le_mul_of_nonneg_left h2 (by linarith)
    rw [hK]; nlinarith
  have hcK : c * K ≤ |c| * K := mul_le_mul_of_nonneg_right (le_abs_self c) hK0
  have : |c| * K < (γ - c) * e := by
    have h3 : (γ - c) * (|c| * K / (γ - c) + 1) ≤ (γ - c) * e :=
      mul_le_mul_of_nonneg_left he2 hgc.le
    have h4 : (γ - c) * (|c| * K / (γ - c) + 1) = |c| * K + (γ - c) := by
      field_simp
    linarith
  linarith

/-- Zero effort when the marginal benefit at `e = 0` is at most `γ`. -/
theorem uObj_zero (hp : IsProductionFn p γ) (hsc : StrictConcaveOn ℝ (Ici 0) p) {q H H0 : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hH : 0 ≤ H) (hH0 : 0 ≤ H0)
    (hM : q * deriv p H + (1 - q) * deriv p H0 ≤ γ) : largestMaximizer (uObj p γ q H H0) = 0 := by
  apply hap_lm_of_strictAnti
  apply strictAntiOn_of_deriv_neg (convex_Ici 0) (uObj_continuous hp q H H0).continuousOn
  intro e he
  rw [interior_Ici] at he
  rw [(uObj_hasDerivAt hp q H H0 e).deriv]
  have he' : 0 < e := he
  have h1 := hap_strictAnti_deriv hp hsc (mem_Ici.2 hH) (mem_Ici.2 (by linarith : 0 ≤ e + H))
    (by linarith : H < e + H)
  have h2 := hap_strictAnti_deriv hp hsc (mem_Ici.2 hH0) (mem_Ici.2 (by linarith : 0 ≤ e + H0))
    (by linarith : H0 < e + H0)
  have : q * deriv p (e + H) < q * deriv p H := mul_lt_mul_of_pos_left h1 hq0
  have : (1 - q) * deriv p (e + H0) < (1 - q) * deriv p H0 := mul_lt_mul_of_pos_left h2 (by linarith)
  linarith

/-- First-order condition when the marginal benefit at `e = 0` is at least `γ`. -/
theorem uObj_foc (hp : IsProductionFn p γ) (hsc : StrictConcaveOn ℝ (Ici 0) p) {q H H0 : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hH : 0 ≤ H) (hH0 : 0 ≤ H0)
    (hM : γ ≤ q * deriv p H + (1 - q) * deriv p H0) :
    q * deriv p (largestMaximizer (uObj p γ q H H0) + H) +
      (1 - q) * deriv p (largestMaximizer (uObj p γ q H H0) + H0) = γ := by
  rcases eq_or_lt_of_le hM with heq | hlt
  · rw [uObj_zero hp hsc hq0 hq1 hH hH0 heq.ge, zero_add, zero_add]; exact heq.symm
  obtain ⟨hmem, _⟩ := uObj_spec hp hq0.le hq1.le hH hH0
  set e := largestMaximizer (uObj p γ q H H0) with he
  -- `e > 0`
  have hcont : Continuous (fun x => q * deriv p (x + H) + (1 - q) * deriv p (x + H0) - γ) := by
    have := hp.diff2.continuous
    fun_prop
  have hev : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < q * deriv p (x + H) + (1 - q) * deriv p (x + H0) - γ := by
    apply eventually_nhdsWithin_of_eventually_nhds
    have := hcont.continuousAt (x := 0)
    exact this.eventually (lt_mem_nhds (by simp only [zero_add]; linarith))
  have hepos : 0 < e := by
    by_contra hle
    push Not at hle
    have he0 : e = 0 := le_antisymm hle hmem.1
    obtain ⟨u, hu0, hu⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
    have hu0' : 0 < u := hu0
    have hinc : StrictMonoOn (uObj p γ q H H0) (Icc 0 (u / 2)) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc 0 (u / 2)) (uObj_continuous hp q H H0).continuousOn
      intro x hx
      rw [interior_Icc] at hx
      rw [(uObj_hasDerivAt hp q H H0 x).deriv]
      exact hu ⟨hx.1, by linarith [hx.2]⟩
    have h1 := hinc ⟨le_refl 0, by linarith⟩ ⟨by linarith, le_refl _⟩ (by linarith : (0:ℝ) < u / 2)
    have h2 := hmem.2 (u / 2) (by linarith)
    rw [he0] at h2
    linarith
  have hmax : IsLocalMax (uObj p γ q H H0) e := by
    apply IsLocalMaxOn.isLocalMax (s := Ici 0) _ (Ici_mem_nhds hepos)
    have hmo : IsMaxOn (uObj p γ q H H0) (Ici 0) e := fun x hx => hmem.2 x hx
    exact hmo.localize
  have := hmax.hasDerivAt_eq_zero (uObj_hasDerivAt hp q H H0 e)
  linarith

/-- The pair lemma: two AI levels with `H₁ < H₂` whose optimal efforts satisfy the first-order
condition. Under IARA productivity falls; under DARA it rises. -/
theorem hap_pair (hp : IsProductionFn p γ) (hsc : StrictConcaveOn ℝ (Ici 0) p) {q H0 H1 H2 e1 e2 : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hH0 : 0 ≤ H0) (h01 : H0 ≤ H1) (h12 : H1 < H2)
    (he1 : 0 ≤ e1) (he2 : 0 ≤ e2)
    (foc1 : q * deriv p (e1 + H1) + (1 - q) * deriv p (e1 + H0) = γ)
    (foc2 : q * deriv p (e2 + H2) + (1 - q) * deriv p (e2 + H0) = γ) :
    (IsIARA p → q * p (e2 + H2) + (1 - q) * p (e2 + H0) < q * p (e1 + H1) + (1 - q) * p (e1 + H0)) ∧
    (IsDARA p → q * p (e1 + H1) + (1 - q) * p (e1 + H0) < q * p (e2 + H2) + (1 - q) * p (e2 + H0)) := by
  have hanti := hap_strictAnti_deriv hp hsc
  have hq1' : 0 < 1 - q := by linarith
  set x1 := e1 + H1; set x2 := e2 + H2; set y1 := e1 + H0; set y2 := e2 + H0
  have hy1 : 0 ≤ y1 := by positivity
  have hy2 : 0 ≤ y2 := by positivity
  have hx1 : 0 ≤ x1 := by simp only [x1]; linarith
  have hx2 : 0 ≤ x2 := by simp only [x2]; linarith
  -- `e₂ < e₁`
  have he : e2 < e1 := by
    by_contra hle
    push Not at hle
    have hxx : x1 < x2 := by simp only [x1, x2]; linarith
    have hyy : y1 ≤ y2 := by simp only [y1, y2]; linarith
    have a1 := hanti (mem_Ici.2 hx1) (mem_Ici.2 hx2) hxx
    have a2 := hanti.antitoneOn (mem_Ici.2 hy1) (mem_Ici.2 hy2) hyy
    have : q * deriv p x2 < q * deriv p x1 := mul_lt_mul_of_pos_left a1 hq0
    have : (1 - q) * deriv p y2 ≤ (1 - q) * deriv p y1 := mul_le_mul_of_nonneg_left a2 hq1'.le
    linarith
  have hyy : y2 < y1 := by simp only [y1, y2]; linarith
  have a2 := hanti (mem_Ici.2 hy2) (mem_Ici.2 hy1) hyy
  have hxx : x1 < x2 := by
    by_contra hle
    push Not at hle
    have a1 := hanti.antitoneOn (mem_Ici.2 hx2) (mem_Ici.2 hx1) hle
    have : q * deriv p x1 ≤ q * deriv p x2 := mul_le_mul_of_nonneg_left a1 hq0.le
    have : (1 - q) * deriv p y1 < (1 - q) * deriv p y2 := mul_lt_mul_of_pos_left a2 hq1'
    linarith
  have hyx : y1 ≤ x1 := by simp only [y1, x1]; linarith
  -- Cauchy mean value theorem on `[x₁, x₂]` and `[y₂, y₁]`
  have hd : ∀ z, HasDerivAt p (deriv p z) z := fun z => (hp.diff z).hasDerivAt
  have hd2 : ∀ z, HasDerivAt (deriv p) (deriv (deriv p) z) z := fun z => (hp.diff2 z).hasDerivAt
  obtain ⟨c, hc, hcE⟩ := exists_ratio_hasDerivAt_eq_ratio_slope p (deriv p) hxx
    hp.diff.continuous.continuousOn (fun z _ => hd z) (deriv p) (deriv (deriv p))
    hp.diff2.continuous.continuousOn (fun z _ => hd2 z)
  obtain ⟨d, hdm, hdE⟩ := exists_ratio_hasDerivAt_eq_ratio_slope p (deriv p) hyy
    hp.diff.continuous.continuousOn (fun z _ => hd z) (deriv p) (deriv (deriv p))
    hp.diff2.continuous.continuousOn (fun z _ => hd2 z)
  have hc0 : 0 ≤ c := by linarith [hc.1]
  have hd0 : 0 ≤ d := by linarith [hdm.1]
  have hdc : d < c := by linarith [hdm.2, hc.1]
  set K := q * (deriv p x2 - deriv p x1) with hK
  have hKneg : K < 0 := by
    have := hanti (mem_Ici.2 hx1) (mem_Ici.2 hx2) hxx
    rw [hK]; nlinarith
  have hK2 : K = (1 - q) * (deriv p y1 - deriv p y2) := by rw [hK]; linarith
  set a := deriv p c; set b := deriv (deriv p) c; set a' := deriv p d; set b' := deriv (deriv p) d
  have ha : 0 < a := hap_deriv_pos hp hsc hc0
  have ha' : 0 < a' := hap_deriv_pos hp hsc hd0
  have hb : b ≤ 0 := hap_deriv2_nonpos hp hc0
  have hb' : b' ≤ 0 := hap_deriv2_nonpos hp hd0
  set u := q * (p x2 - p x1)
  set v := (1 - q) * (p y1 - p y2)
  have hu : u * b = K * a := by
    simp only [u, hK]; linear_combination (-q) * hcE
  have hv : v * b' = K * a' := by
    simp only [v]; rw [hK2]; linear_combination (-(1 - q)) * hdE
  have hbne : b ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hu
    have : K * a < 0 := mul_neg_of_neg_of_pos hKneg ha
    linarith
  have hbne' : b' ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hv
    have : K * a' < 0 := mul_neg_of_neg_of_pos hKneg ha'
    linarith
  have hbn : b < 0 := lt_of_le_of_ne hb hbne
  have hbn' : b' < 0 := lt_of_le_of_ne hb' hbne'
  have hkey : (u - v) * (b * b') = K * (a * b' - a' * b) := by
    linear_combination b' * hu - b * hv
  have hbb : 0 < b * b' := mul_pos_of_neg_of_neg hbn hbn'
  have hF : q * p x2 + (1 - q) * p y2 - (q * p x1 + (1 - q) * p y1) = u - v := by
    simp only [u, v]; ring
  constructor
  · intro hI
    have hA := hI (mem_Ici.2 hd0) (mem_Ici.2 hc0) hdc
    unfold arrowPrattCoefficient at hA
    -- `-b'/a' < -b/a`
    rw [div_lt_div_iff₀ ha' ha] at hA
    have hpos : 0 < a * b' - a' * b := by linarith
    have : K * (a * b' - a' * b) < 0 := mul_neg_of_neg_of_pos hKneg hpos
    have huv : u - v < 0 := by
      by_contra hc'; push Not at hc'
      have := mul_nonneg hc' hbb.le
      linarith
    linarith
  · intro hD
    have hA := hD (mem_Ici.2 hd0) (mem_Ici.2 hc0) hdc
    unfold arrowPrattCoefficient at hA
    rw [div_lt_div_iff₀ ha ha'] at hA
    have hneg : a * b' - a' * b < 0 := by linarith
    have : 0 < K * (a * b' - a' * b) := mul_pos_of_neg_of_neg hKneg hneg
    have huv : 0 < u - v := by
      by_contra hc'; push Not at hc'
      have := mul_nonpos_of_nonpos_of_nonneg hc' hbb.le
      linarith
    linarith

end HumanAIProd

open HumanAIProd Set MDPFinance.FinancialMarkets

theorem solution (p : ℝ → ℝ) (h : ℝ → ℝ → ℝ) (γ s q : ℝ) (hγ : 0 < γ)
    (hp : IsProductionFn p γ) (hh : IsInteraction h) (hs : 0 ≤ s) (hhs : h s 0 < xstar p γ)
    (hq0 : 0 < q) (hq1 : q < 1) :
    (StrictConcaveOn ℝ (Ici 0) p → IsIARA p →
        (∃ τ : ℝ, 0 < τ ∧ StrictAntiOn (fun abar => pstar p h γ s abar q) (Icc 0 τ) ∧
            StrictMonoOn (fun abar => pstar p h γ s abar q) (Ici τ)) ∨
          StrictAntiOn (fun abar => pstar p h γ s abar q) (Ici 0)) ∧
      (StrictConcaveOn ℝ (Ici 0) p → IsDARA p →
        StrictMonoOn (fun abar => pstar p h γ s abar q) (Ici 0)) := by
  have hH0 : 0 ≤ h s 0 := hh.nonneg s 0 hs (le_refl 0)
  have hHnn : ∀ a, 0 ≤ a → 0 ≤ h s a := fun a ha => hh.nonneg s a hs ha
  have hHmono := hh.mono_a s hs
  have hH0le : ∀ a, 0 ≤ a → h s 0 ≤ h s a := fun a ha =>
    hHmono.monotoneOn (mem_Ici.2 (le_refl 0)) (mem_Ici.2 ha) ha
  have hq1' : 0 < 1 - q := by linarith
  have hFdef : ∀ a, pstar p h γ s a q = q * p (largestMaximizer (uObj p γ q (h s a) (h s 0)) + h s a)
      + (1 - q) * p (largestMaximizer (uObj p γ q (h s a) (h s 0)) + h s 0) := fun a => rfl
  -- common facts under strict concavity
  have common : StrictConcaveOn ℝ (Ici 0) p →
      let M := fun a => q * deriv p (h s a) + (1 - q) * deriv p (h s 0)
      Continuous M ∧ StrictAntiOn M (Ici 0) ∧ γ < M 0 ∧
      (∀ a, 0 ≤ a → M a ≤ γ → pstar p h γ s a q = q * p (h s a) + (1 - q) * p (h s 0)) ∧
      (∀ a, 0 ≤ a → γ ≤ M a →
        q * deriv p (largestMaximizer (uObj p γ q (h s a) (h s 0)) + h s a) +
          (1 - q) * deriv p (largestMaximizer (uObj p γ q (h s a) (h s 0)) + h s 0) = γ) ∧
      StrictMonoOn (fun a => q * p (h s a) + (1 - q) * p (h s 0)) (Ici 0) := by
    intro hsc M
    have hanti := hap_strictAnti_deriv hp hsc
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · have := hp.diff2.continuous
      have := (hh.diff_a s).continuous
      simp only [M]; fun_prop
    · intro a ha b hb hab
      simp only [M]
      have := hanti (mem_Ici.2 (hHnn a ha)) (mem_Ici.2 (hHnn b hb)) (hHmono ha hb hab)
      nlinarith
    · -- `p'(x⋆) = γ` and `p'(h(s,0)) > p'(x⋆)`
      obtain ⟨hxM, _⟩ := hap_xstar_spec hp
      have hxpos : 0 < xstar p γ := lt_of_le_of_lt hH0 hhs
      have hmax : IsLocalMax (fun x => p x - γ * x) (xstar p γ) := by
        apply IsLocalMaxOn.isLocalMax (s := Ici 0) _ (Ici_mem_nhds hxpos)
        have hmo : IsMaxOn (fun x => p x - γ * x) (Ici 0) (xstar p γ) := fun x hx => hxM.2 x hx
        exact hmo.localize
      have hder : HasDerivAt (fun x => p x - γ * x) (deriv p (xstar p γ) - γ) (xstar p γ) := by
        have := (hp.diff (xstar p γ)).hasDerivAt.fun_sub ((hasDerivAt_id' (xstar p γ)).const_mul γ)
        simpa using this
      have h1 := hmax.hasDerivAt_eq_zero hder
      have h2 := hanti (mem_Ici.2 hH0) (mem_Ici.2 hxpos.le) hhs
      simp only [M]
      nlinarith
    · intro a ha hM
      rw [hFdef, uObj_zero hp hsc hq0 hq1 (hHnn a ha) hH0 hM, zero_add, zero_add]
    · intro a ha hM
      exact uObj_foc hp hsc hq0 hq1 (hHnn a ha) hH0 hM
    · intro a ha b hb hab
      have := hap_strictMonoOn_p hp hsc (mem_Ici.2 (hHnn a ha)) (mem_Ici.2 (hHnn b hb))
        (hHmono ha hb hab)
      simp only
      nlinarith
  -- the pair lemma applied to the optimal efforts
  have pair : StrictConcaveOn ℝ (Ici 0) p → ∀ a1 a2, 0 ≤ a1 → a1 < a2 →
      γ ≤ q * deriv p (h s a1) + (1 - q) * deriv p (h s 0) →
      γ ≤ q * deriv p (h s a2) + (1 - q) * deriv p (h s 0) →
      (IsIARA p → pstar p h γ s a2 q < pstar p h γ s a1 q) ∧
      (IsDARA p → pstar p h γ s a1 q < pstar p h γ s a2 q) := by
    intro hsc a1 a2 ha1 ha12 hM1 hM2
    obtain ⟨_, _, _, _, hfoc, _⟩ := common hsc
    have ha2 : 0 ≤ a2 := by linarith
    rw [hFdef, hFdef]
    exact hap_pair hp hsc hq0 hq1 hH0 (hH0le a1 ha1) (hHmono ha1 ha2 ha12) (hap_lm_nonneg _)
      (hap_lm_nonneg _) (hfoc a1 ha1 hM1) (hfoc a2 ha2 hM2)
  constructor
  · intro hsc hI
    obtain ⟨hMc, hManti, hM0, hzero, _, hzmono⟩ := common hsc
    simp only at hMc hManti hM0 hzero hzmono
    by_cases hex : ∃ a0, 0 ≤ a0 ∧ q * deriv p (h s a0) + (1 - q) * deriv p (h s 0) ≤ γ
    · obtain ⟨a0, ha0, hMa0⟩ := hex
      have hivt := intermediate_value_Icc' ha0 (hMc.continuousOn (s := Icc 0 a0))
      obtain ⟨τ, hτ, hτM⟩ := hivt ⟨hMa0, hM0.le⟩
      simp only at hτM
      have hτ0 : 0 < τ := by
        rcases eq_or_lt_of_le hτ.1 with h0 | h0
        · rw [← h0] at hτM; linarith
        · exact h0
      left
      refine ⟨τ, hτ0, ?_, ?_⟩
      · intro a1 ha1 a2 ha2 ha12
        have hM1 : γ ≤ q * deriv p (h s a1) + (1 - q) * deriv p (h s 0) := by
          rw [← hτM]; exact hManti.antitoneOn (mem_Ici.2 ha1.1) (mem_Ici.2 hτ.1) ha1.2
        have hM2 : γ ≤ q * deriv p (h s a2) + (1 - q) * deriv p (h s 0) := by
          rw [← hτM]; exact hManti.antitoneOn (mem_Ici.2 ha2.1) (mem_Ici.2 hτ.1) ha2.2
        exact (pair hsc a1 a2 ha1.1 ha12 hM1 hM2).1 hI
      · intro a1 ha1 a2 ha2 ha12
        have ha1' : 0 ≤ a1 := le_trans hτ.1 ha1
        have ha2' : 0 ≤ a2 := le_trans hτ.1 ha2
        have hM1 : q * deriv p (h s a1) + (1 - q) * deriv p (h s 0) ≤ γ := by
          rw [← hτM]; exact hManti.antitoneOn (mem_Ici.2 hτ.1) (mem_Ici.2 ha1') ha1
        have hM2 : q * deriv p (h s a2) + (1 - q) * deriv p (h s 0) ≤ γ := by
          rw [← hτM]; exact hManti.antitoneOn (mem_Ici.2 hτ.1) (mem_Ici.2 ha2') ha2
        simp only
        rw [hzero a1 ha1' hM1, hzero a2 ha2' hM2]
        exact hzmono (mem_Ici.2 ha1') (mem_Ici.2 ha2') ha12
    · right
      push Not at hex
      intro a1 ha1 a2 ha2 ha12
      exact (pair hsc a1 a2 ha1 ha12 (hex a1 ha1).le (hex a2 ha2).le).1 hI
  · intro hsc hD
    obtain ⟨hMc, hManti, hM0, hzero, _, hzmono⟩ := common hsc
    simp only at hMc hManti hM0 hzero hzmono
    intro a1 ha1 a2 ha2 ha12
    have ha1' : 0 ≤ a1 := ha1
    have ha2' : 0 ≤ a2 := ha2
    simp only
    by_cases hM2 : γ ≤ q * deriv p (h s a2) + (1 - q) * deriv p (h s 0)
    · have hM1 : γ ≤ q * deriv p (h s a1) + (1 - q) * deriv p (h s 0) :=
        le_trans hM2 (hManti.antitoneOn ha1 ha2 ha12.le)
      exact (pair hsc a1 a2 ha1' ha12 hM1 hM2).2 hD
    · push Not at hM2
      by_cases hM1 : q * deriv p (h s a1) + (1 - q) * deriv p (h s 0) ≤ γ
      · rw [hzero a1 ha1' hM1, hzero a2 ha2' hM2.le]
        exact hzmono ha1 ha2 ha12
      · push Not at hM1
        have hivt := intermediate_value_Icc' ha12.le (hMc.continuousOn (s := Icc a1 a2))
        obtain ⟨τ, hτ, hτM⟩ := hivt ⟨hM2.le, hM1.le⟩
        simp only at hτM
        have hτ1 : a1 < τ := by
          rcases eq_or_lt_of_le hτ.1 with h0 | h0
          · rw [← h0] at hτM; linarith
          · exact h0
        have hτ0 : 0 ≤ τ := by linarith
        have step1 := (pair hsc a1 τ ha1' hτ1 hM1.le hτM.ge).2 hD
        have step2 : pstar p h γ s τ q ≤ pstar p h γ s a2 q := by
          rw [hzero τ hτ0 hτM.le, hzero a2 ha2' hM2.le]
          exact hzmono.monotoneOn (mem_Ici.2 hτ0) ha2 hτ.2
        linarith
