-- Prove2me | solution 1 for HumanAIProd.proposition_3_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:25:12.213469+00:00
-- url     : https://prove2.me/submissions/bd508735-6cec-44b4-962c-1f4140968d25

import Definitions.hex_b5.hex_e4.Def_HumanAIProd_Model
import Theorems.hex_b8.hex_cf.Thm_HumanAIProd_proposition_2_3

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

open Set Filter Real

/-- Smooth soft minimum with width `w`: `x − w log(1 + e^{(x−L)/w}) + w log(1 + e^{−L/w})`,
slope `1/(1 + e^{(x−L)/w})`. -/
noncomputable def softPw (w L : ℝ) (x : ℝ) : ℝ :=
  x - w * Real.log (1 + Real.exp ((x - L) / w)) + w * Real.log (1 + Real.exp (-L / w))

noncomputable def softDw (w L : ℝ) (x : ℝ) : ℝ := 1 / (1 + Real.exp ((x - L) / w))

theorem softPw_hasDerivAt {w : ℝ} (hw : 0 < w) (L x : ℝ) :
    HasDerivAt (softPw w L) (softDw w L x) x := by
  have h1 : HasDerivAt (fun x => 1 + Real.exp ((x - L) / w)) (Real.exp ((x - L) / w) * (1 / w)) x := by
    have := (((hasDerivAt_id' x).sub_const L).div_const w).exp
    simpa using this.const_add 1
  have hpos : (0:ℝ) < 1 + Real.exp ((x - L) / w) := by positivity
  have h2 := (h1.log hpos.ne').const_mul w
  have h3 := ((hasDerivAt_id' x).fun_sub h2).add_const (w * Real.log (1 + Real.exp (-L / w)))
  have he : 1 / (1 + Real.exp ((x - L) / w)) =
      1 - w * (Real.exp ((x - L) / w) * (1 / w) / (1 + Real.exp ((x - L) / w))) := by
    field_simp; ring
  unfold softPw softDw
  rw [he]
  exact h3

theorem softPw_deriv {w : ℝ} (hw : 0 < w) (L : ℝ) : deriv (softPw w L) = softDw w L :=
  funext fun x => (softPw_hasDerivAt hw L x).deriv

theorem softDw_pos (w L x : ℝ) : 0 < softDw w L x := by unfold softDw; positivity

theorem softDw_lt_one (w L x : ℝ) : softDw w L x < 1 := by
  unfold softDw
  rw [div_lt_one (by positivity)]
  linarith [Real.exp_pos ((x - L) / w)]

theorem softDw_strictAnti {w : ℝ} (hw : 0 < w) (L : ℝ) : StrictAnti (softDw w L) := by
  intro x y hxy
  unfold softDw
  apply one_div_lt_one_div_of_lt (by positivity)
  have : (x - L) / w < (y - L) / w := div_lt_div_of_pos_right (by linarith) hw
  linarith [Real.exp_lt_exp.2 this]

theorem softDw_L (w L : ℝ) : softDw w L L = 1 / 2 := by
  unfold softDw; rw [sub_self, zero_div, Real.exp_zero]; norm_num

theorem softDw_differentiable (w L : ℝ) : Differentiable ℝ (softDw w L) := by
  unfold softDw
  intro x
  apply DifferentiableAt.div (differentiableAt_const _) (by fun_prop)
  positivity

theorem softPw_zero (w L : ℝ) : softPw w L 0 = 0 := by
  unfold softPw; simp [zero_sub, neg_div]

theorem softPw_differentiable {w : ℝ} (hw : 0 < w) (L : ℝ) : Differentiable ℝ (softPw w L) :=
  fun x => (softPw_hasDerivAt hw L x).differentiableAt

theorem softPw_strictMono {w : ℝ} (hw : 0 < w) (L : ℝ) : StrictMono (softPw w L) :=
  strictMono_of_deriv_pos (fun x => by rw [softPw_deriv hw]; exact softDw_pos w L x)

theorem softPw_le_const {w : ℝ} (hw : 0 < w) (L x : ℝ) :
    softPw w L x ≤ L + w * Real.log (1 + Real.exp (-L / w)) := by
  unfold softPw
  have : (x - L) / w ≤ Real.log (1 + Real.exp ((x - L) / w)) := by
    have := Real.log_le_log (Real.exp_pos ((x - L) / w))
      (show Real.exp ((x - L) / w) ≤ 1 + Real.exp ((x - L) / w) by linarith)
    rwa [Real.log_exp] at this
  have h2 : w * ((x - L) / w) = x - L := by field_simp
  nlinarith

/-- `softPw w L x ≤ x` for `x ≥ 0`. -/
theorem softPw_le_self {w : ℝ} (hw : 0 < w) (L : ℝ) {x : ℝ} (hx : 0 ≤ x) : softPw w L x ≤ x := by
  have hm : MonotoneOn (fun x => x - softPw w L x) (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (continuous_id.sub (softPw_differentiable hw L).continuous).continuousOn
    · exact (differentiable_id.sub (softPw_differentiable hw L)).differentiableOn
    · intro y _
      have := (hasDerivAt_id' y).fun_sub (softPw_hasDerivAt hw L y)
      rw [this.deriv]; linarith [softDw_lt_one w L y]
  have := hm (mem_Ici.2 (le_refl (0:ℝ))) (mem_Ici.2 hx) hx
  simp only [softPw_zero, sub_zero] at this
  linarith

/-- A lower bound by a slope `d`: if `d ≤ softDw w L y` for `y ∈ [0, x]`, then `d x ≤ softPw w L x`. -/
theorem softPw_ge_slope {w : ℝ} (hw : 0 < w) (L : ℝ) {x d : ℝ} (hx : 0 ≤ x)
    (hd : ∀ y, 0 ≤ y → y ≤ x → d ≤ softDw w L y) : d * x ≤ softPw w L x := by
  have hm : MonotoneOn (fun y => softPw w L y - d * y) (Icc 0 x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
    · exact ((softPw_differentiable hw L).continuous.sub (continuous_const.mul continuous_id)).continuousOn
    · exact ((softPw_differentiable hw L).sub (differentiable_const _ |>.mul differentiable_id)).differentiableOn
    · intro y hy
      rw [interior_Icc] at hy
      have := (softPw_hasDerivAt hw L y).fun_sub ((hasDerivAt_id' y).const_mul d)
      rw [this.deriv]; linarith [hd y hy.1.le hy.2.le]
  have := hm ⟨le_refl 0, hx⟩ ⟨hx, le_refl x⟩ hx
  simp only [softPw_zero, mul_zero, sub_zero] at this
  linarith

theorem softPw_isProductionFn {w : ℝ} (hw : 0 < w) (L γ : ℝ) (hL : 0 ≤ L) (hγ : 0 < γ) :
    IsProductionFn (softPw w L) γ where
  nonneg x hx := by
    have := (softPw_strictMono hw L).monotone hx
    rwa [softPw_zero] at this
  mono := (softPw_strictMono hw L).monotone.monotoneOn _
  concave := by
    apply AntitoneOn.concaveOn_of_deriv (convex_Ici 0)
      (softPw_differentiable hw L).continuous.continuousOn
      (softPw_differentiable hw L).differentiableOn
    rw [softPw_deriv hw]
    exact (softDw_strictAnti hw L).antitone.antitoneOn _
  diff := softPw_differentiable hw L
  diff2 := by rw [softPw_deriv hw]; exact softDw_differentiable w L
  growth := by
    refine ⟨γ / 2, by linarith, ?_⟩
    rw [eventually_atTop]
    refine ⟨2 * (L + w) / γ, fun x hx => ?_⟩
    have h1 := softPw_le_const hw L x
    have h2 := log_one_add_le' (Real.exp_pos (-L / w)).le
    have h3 : Real.exp (-L / w) ≤ 1 := by
      rw [Real.exp_le_one_iff]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) hw.le
    have h4 : 2 * (L + w) ≤ γ * x := by
      rw [div_le_iff₀ hγ] at hx; linarith
    have h5 : w * Real.log (1 + Real.exp (-L / w)) ≤ w * 1 :=
      mul_le_mul_of_nonneg_left (le_trans h2 h3) hw.le
    linarith
where
  log_one_add_le' {t : ℝ} (ht : 0 ≤ t) : Real.log (1 + t) ≤ t := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + t by linarith)
    linarith

/-- With `γ = 1/2`, the critical level of `softPw w L` is exactly `L`. -/
theorem softPw_xstar {w : ℝ} (hw : 0 < w) {L : ℝ} (hL : 0 ≤ L) : xstar (softPw w L) (1 / 2) = L := by
  have hP := softPw_isProductionFn hw L (1/2) hL (by norm_num)
  have hc : Continuous (fun x => softPw w L x - 1 / 2 * x) :=
    (softPw_differentiable hw L).continuous.sub (continuous_const.mul continuous_id)
  have hd : ∀ y, deriv (fun x => softPw w L x - 1 / 2 * x) y = softDw w L y - 1 / 2 := by
    intro y
    have := (softPw_hasDerivAt hw L y).fun_sub ((hasDerivAt_id' y).const_mul (1/2))
    rw [this.deriv, mul_one]
  have hinc : StrictMonoOn (fun x => softPw w L x - 1 / 2 * x) (Icc 0 L) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 L) hc.continuousOn
    intro y hy; rw [interior_Icc] at hy
    rw [hd, sub_pos, ← softDw_L w L]; exact softDw_strictAnti hw L hy.2
  have hdec : StrictAntiOn (fun x => softPw w L x - 1 / 2 * x) (Ici L) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici L) hc.continuousOn
    intro y hy; rw [interior_Ici] at hy
    rw [hd, sub_neg, ← softDw_L w L]; exact softDw_strictAnti hw L hy
  obtain ⟨hxM, hxle⟩ := hap_xstar_spec hP
  have hLM : L ∈ maxSet (fun x => softPw w L x - 1 / 2 * x) := by
    refine ⟨hL, fun x hx => ?_⟩
    rcases le_total x L with h | h
    · exact hinc.monotoneOn ⟨hx, h⟩ ⟨hL, le_refl L⟩ h
    · exact hdec.antitoneOn (mem_Ici.2 (le_refl L)) (mem_Ici.2 h) h
  apply le_antisymm
  · by_contra hlt
    push Not at hlt
    have := hdec (mem_Ici.2 (le_refl L)) (mem_Ici.2 hlt.le) hlt
    linarith [hxM.2 L hL]
  · exact hxle L hLM

end HumanAIProd

open HumanAIProd Set Finset Real

theorem solution (ε : ℝ) (hε : 0 < ε) (N : ℕ) (hN : 2 ≤ N) (s : ℕ → ℝ)
    (hS : IsSkillSet N s) (hs1 : s 1 = 0) :
    ∃ (p : ℝ → ℝ) (γ : ℝ) (lam : ℝ → ℝ) (μ : ℝ),
      0 < γ ∧ IsProductionFn p γ ∧ IsTransition lam ∧ 0 < μ ∧
      ∃ al ah : ℝ, 0 ≤ al ∧ al < ah ∧
        0 < prodSS p (fun s a => s + a) γ lam μ N s al ∧
        prodSS p (fun s a => s + a) γ lam μ N s ah ≤
          ε * prodSS p (fun s a => s + a) γ lam μ N s al := by
  -- skills
  have hN1 : 1 ≤ N := by omega
  have hs2 : 0 < s 2 := by rw [← hs1]; exact hS.2.2 1 (le_refl 1) (by omega)
  have hs2N : s 2 ≤ s N := hap_skill_mono hS (by norm_num) hN (le_refl N)
  have hsnn : ∀ k, 1 ≤ k → k ≤ N → 0 ≤ s k := fun k hk hkN => hap_skill_nonneg hS hk hkN
  have hsle : ∀ k, 1 ≤ k → k ≤ N → s k ≤ s N := fun k hk hkN => hap_skill_mono hS hk hkN (le_refl N)
  have hs2le : ∀ k, 2 ≤ k → k ≤ N → s 2 ≤ s k := fun k hk hkN => hap_skill_mono hS (by norm_num) hk hkN
  -- parameters
  set ε' : ℝ := min ε 1 with hε'
  have hε'0 : 0 < ε' := lt_min hε one_pos
  have hε'1 : ε' ≤ 1 := min_le_right _ _
  have hε'ε : ε' ≤ ε := min_le_left _ _
  have hNpos : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1r : (1:ℝ) ≤ N := by exact_mod_cast hN1
  set L : ℝ := ε' * s 2 / (8 * N) with hL
  have hL0 : 0 < L := by positivity
  have hLs2 : L ≤ s 2 := by
    rw [hL, div_le_iff₀ (by positivity)]; nlinarith
  set w : ℝ := s N + 1 with hw
  have hsN0 : 0 ≤ s N := hsnn N hN1 (le_refl N)
  have hw0 : 0 < w := by linarith
  set ρ : ℝ := ε' * s 2 / (8 * N ^ 2 * (s N + s 2)) with hρ
  have hsum0 : 0 < s N + s 2 := by linarith
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ ≤ 1 := by
    rw [hρ, div_le_one (by positivity)]
    have : (1:ℝ) ≤ N ^ 2 := by nlinarith
    nlinarith
  set lam : ℝ → ℝ := fun e => ρ + 2 / L * e with hlam
  set p : ℝ → ℝ := softPw w L with hp
  have hP : IsProductionFn p (1/2) := softPw_isProductionFn hw0 L (1/2) hL0.le (by norm_num)
  have hxs : xstar p (1/2) = L := softPw_xstar hw0 hL0.le
  have hlamT : IsTransition lam := by
    refine ⟨fun e he => by simp only [hlam]; positivity, ?_, ?_, ?_⟩
    · intro x _ y _ hxy
      simp only [hlam]
      have : 0 < 2 / L := by positivity
      nlinarith
    · refine ⟨convex_Ici 0, fun x _ y _ a b _ _ hab => ?_⟩
      simp only [hlam, smul_eq_mul]
      rw [← sub_nonneg]
      have : a * (ρ + 2 / L * x) + b * (ρ + 2 / L * y) = ρ * (a + b) + 2 / L * (a * x + b * y) := by ring
      rw [this, hab]; simp
    · simp only [hlam]; fun_prop
  have hint : IsInteraction (fun s a => s + a) := by
    refine ⟨fun s a hs ha => by positivity, fun a _ => ?_, fun s _ => ?_, fun a => by fun_prop,
      fun s => by fun_prop⟩
    · intro x _ y _ hxy; simp only; linarith
    · intro x _ y _ hxy; simp only; linarith
  have h23 := fun k a (hk : 1 ≤ k) (hkN : k ≤ N) (ha : 0 ≤ a) =>
    proposition_2_3 p (fun s a => s + a) (1/2) (by norm_num) hP hint (s k) a (hsnn k hk hkN) ha
  -- generic facts
  have hrpos : ∀ (a : ℝ) i, 0 ≤ lam (effort1 p (fun s a => s + a) (1/2) (s i) a) := by
    intro a i
    have := hap_lm_nonneg (fun e => p (e + (fun s a => s + a) (s i) a) - 1 / 2 * e)
    simp only [hlam]
    unfold effort1
    positivity
  have hpnn : ∀ x, 0 ≤ x → 0 ≤ p x := hP.nonneg
  have hple : ∀ x, 0 ≤ x → p x ≤ x := fun x hx => softPw_le_self hw0 L hx
  -- high level `a_h = L`
  have hrh : ∀ i, 1 ≤ i → i ≤ N → lam (effort1 p (fun s a => s + a) (1/2) (s i) L) / 1 = ρ := by
    intro i hi hiN
    rw [(h23 i L hi hiN hL0.le).1, hxs]
    have : L - (s i + L) ≤ 0 := by linarith [hsnn i hi hiN]
    rw [max_eq_right this]; simp [hlam]
  have hPh : prodSS p (fun s a => s + a) (1/2) lam 1 N s L ≤ L + (N - 1) * (ρ * (s N + L)) := by
    unfold prodSS piSS
    rw [Finset.Icc_eq_cons_Ioc hN1, Finset.sum_cons]
    have h1 : stationary N (fun i => lam (effort1 p (fun s a => s + a) (1/2) (s i) L)) 1 1 *
        pstar1 p (fun s a => s + a) (1/2) (s 1) L ≤ L := by
      have hπ := stationary_le_prod hN1 one_pos (fun i => hrpos L i) 1
      simp only [Finset.Ico_self, Finset.prod_empty] at hπ
      have hπ0 := stationary_nonneg hN1 one_pos (fun i => hrpos L i) 1
      rw [(h23 1 L (le_refl 1) hN1 hL0.le).2, hxs, hs1, zero_add, max_self]
      have := hple L hL0.le
      have := hpnn L hL0.le
      nlinarith
    have h2 : ∑ k ∈ Ioc 1 N, stationary N (fun i => lam (effort1 p (fun s a => s + a) (1/2) (s i) L)) 1 k *
        pstar1 p (fun s a => s + a) (1/2) (s k) L ≤ ∑ k ∈ Ioc 1 N, ρ * (s N + L) := by
      apply Finset.sum_le_sum
      intro k hk
      rw [Finset.mem_Ioc] at hk
      have hπ := stationary_le_prod hN1 one_pos (fun i => hrpos L i) k
      have hprod : ∏ i ∈ Ico 1 k, lam (effort1 p (fun s a => s + a) (1/2) (s i) L) / 1 = ρ ^ (k - 1) := by
        rw [Finset.prod_congr rfl (fun i hi => hrh i (Finset.mem_Ico.1 hi).1
          (by have := (Finset.mem_Ico.1 hi).2; omega)), Finset.prod_const, Nat.card_Ico]
      rw [hprod] at hπ
      have hρk : ρ ^ (k - 1) ≤ ρ := by
        calc ρ ^ (k - 1) ≤ ρ ^ 1 := pow_le_pow_of_le_one hρ0.le hρ1 (by omega)
          _ = ρ := pow_one ρ
      have hπ0 := stationary_nonneg hN1 one_pos (fun i => hrpos L i) k
      rw [(h23 k L (by omega) hk.2 hL0.le).2, hxs]
      have hskL : 0 ≤ s k + L := by linarith [hsnn k (by omega) hk.2]
      have hm : max (p L) (p (s k + L)) ≤ s N + L := by
        apply max_le
        · linarith [hple L hL0.le, hsnn N hN1 (le_refl N)]
        · linarith [hple _ hskL, hsle k (by omega) hk.2]
      have hm0 : 0 ≤ max (p L) (p (s k + L)) := le_trans (hpnn L hL0.le) (le_max_left _ _)
      calc _ ≤ ρ * max (p L) (p (s k + L)) := mul_le_mul_of_nonneg_right (le_trans hπ hρk) hm0
        _ ≤ ρ * (s N + L) := mul_le_mul_of_nonneg_left hm hρ0.le
    rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul] at h2
    have : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by rw [Nat.cast_sub hN1]; simp
    rw [this] at h2
    linarith
  -- low level `a_ℓ = 0`
  have hr1 : lam (effort1 p (fun s a => s + a) (1/2) (s 1) 0) / 1 = ρ + 2 := by
    rw [(h23 1 0 (le_refl 1) hN1 (le_refl 0)).1, hxs, hs1]
    simp only [add_zero, sub_zero, hlam]
    rw [max_eq_left hL0.le]; field_simp
  have hrl : ∀ i, 2 ≤ i → i ≤ N → lam (effort1 p (fun s a => s + a) (1/2) (s i) 0) / 1 = ρ := by
    intro i hi hiN
    rw [(h23 i 0 (by omega) hiN (le_refl 0)).1, hxs]
    have : L - (s i + 0) ≤ 0 := by linarith [hs2le i hi hiN]
    rw [max_eq_right this]; simp [hlam]
  have hD : statDen N (fun i => lam (effort1 p (fun s a => s + a) (1/2) (s i) 0)) 1 ≤
      N * (ρ + 2) := by
    unfold statDen
    rw [Finset.Icc_eq_cons_Ioc hN1, Finset.sum_cons]
    simp only [Finset.Ico_self, Finset.prod_empty]
    have : ∑ j ∈ Ioc 1 N, ∏ i ∈ Ico 1 j, lam (effort1 p (fun s a => s + a) (1/2) (s i) 0) / 1 ≤
        ∑ j ∈ Ioc 1 N, (ρ + 2) := by
      apply Finset.sum_le_sum
      intro j hj
      rw [Finset.mem_Ioc] at hj
      rw [Finset.prod_eq_prod_Ico_succ_bot (by omega), hr1]
      have : ∏ i ∈ Ico (1 + 1) j, lam (effort1 p (fun s a => s + a) (1/2) (s i) 0) / 1 ≤ 1 := by
        apply Finset.prod_le_one (fun i _ => div_nonneg (hrpos 0 i) zero_le_one)
        intro i hi
        rw [Finset.mem_Ico] at hi
        rw [hrl i (by omega) (by omega)]; exact hρ1
      have h0 : 0 < ρ + 2 := by linarith
      nlinarith
    rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul] at this
    have hc : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by rw [Nat.cast_sub hN1]; simp
    rw [hc] at this
    nlinarith
  have hπ2 : 1 / N ≤ stationary N (fun i => lam (effort1 p (fun s a => s + a) (1/2) (s i) 0)) 1 2 := by
    rw [stationary_eq]
    have hp2 : ∏ i ∈ Ico 1 2, lam (effort1 p (fun s a => s + a) (1/2) (s i) 0) / 1 = ρ + 2 := by
      rw [show Finset.Ico 1 2 = {1} by rfl, Finset.prod_singleton, hr1]
    rw [hp2]
    have hD1 := statDen_ge_one hN1 one_pos (fun i => hrpos 0 i)
    rw [div_le_div_iff₀ hNpos (by linarith)]
    nlinarith
  have hp2 : s 2 / 4 ≤ pstar1 p (fun s a => s + a) (1/2) (s 2) 0 := by
    rw [(h23 2 0 (by norm_num) hN (le_refl 0)).2, add_zero]
    refine le_trans ?_ (le_max_right _ _)
    have := softPw_ge_slope hw0 L (d := 1/4) hs2.le (fun y hy0 hy => by
      unfold softDw
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      have h1 : (y - L) / w ≤ 1 := by
        rw [div_le_one hw0]; linarith
      have h2 := Real.exp_le_exp.2 h1
      have h3 := Real.exp_one_lt_d9
      linarith)
    linarith
  have hPl : s 2 / (4 * N) ≤ prodSS p (fun s a => s + a) (1/2) lam 1 N s 0 := by
    unfold prodSS piSS
    have hmem : 2 ∈ Finset.Icc 1 N := Finset.mem_Icc.2 ⟨by norm_num, hN⟩
    have hle := Finset.single_le_sum (f := fun k => stationary N (fun i => lam (effort1 p
      (fun s a => s + a) (1/2) (s i) 0)) 1 k * pstar1 p (fun s a => s + a) (1/2) (s k) 0)
      (fun k hk => by
        rw [Finset.mem_Icc] at hk
        apply mul_nonneg (stationary_nonneg hN1 one_pos (fun i => hrpos 0 i) k)
        rw [(h23 k 0 hk.1 hk.2 (le_refl 0)).2]
        exact le_trans (hpnn _ (hap_xstar_nonneg hP)) (le_max_left _ _)) hmem
    have : s 2 / (4 * N) ≤ stationary N (fun i => lam (effort1 p (fun s a => s + a) (1/2) (s i) 0)) 1 2 *
        pstar1 p (fun s a => s + a) (1/2) (s 2) 0 := by
      have e : s 2 / (4 * N) = 1 / N * (s 2 / 4) := by field_simp
      rw [e]
      exact mul_le_mul hπ2 hp2 (by positivity) (le_trans (by positivity) hπ2)
    linarith
  refine ⟨p, 1/2, lam, 1, by norm_num, hP, hlamT, one_pos, 0, L, le_refl 0, hL0, ?_, ?_⟩
  · exact lt_of_lt_of_le (by positivity) hPl
  · have hbound : L + (N - 1) * (ρ * (s N + L)) ≤ ε' * s 2 / (4 * N) := by
      have h1 : (N - 1) * (ρ * (s N + L)) ≤ N * (ρ * (s N + s 2)) := by
        have : 0 ≤ ρ * (s N + L) := by positivity
        have : ρ * (s N + L) ≤ ρ * (s N + s 2) := by nlinarith
        nlinarith
      have h2 : N * (ρ * (s N + s 2)) = ε' * s 2 / (8 * N) := by
        rw [hρ]; field_simp
      have h3 : L = ε' * s 2 / (8 * N) := hL
      have h4 : ε' * s 2 / (8 * N) + ε' * s 2 / (8 * N) = ε' * s 2 / (4 * N) := by
        field_simp; ring
      linarith
    have hfin : ε' * s 2 / (4 * N) ≤ ε * (s 2 / (4 * N)) := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_right hε'ε (by positivity)
    have := mul_le_mul_of_nonneg_left hPl hε.le
    linarith
