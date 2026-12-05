-- Prove2me | solution 1 for MarketplaceScalability.proposition_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T11:19:03.780246+00:00
-- url     : https://prove2.me/submissions/9df5e178-17fa-467a-8adc-23f67c8e180b

import Mathlib
import Definitions.hex_0c.hex_5a.Def_MarketplaceScalability_Model
import Definitions.hex_4d.hex_2d.Def_MarketplaceScalability_Params_piM
import Definitions.hex_63.hex_bb.Def_MarketplaceScalability_Params_piO
import Definitions.hex_91.hex_f0.Def_MarketplaceScalability_Params_pi
import Definitions.hex_cd.hex_54.Def_MarketplaceScalability_Params_IN
import Definitions.hex_f8.hex_e2.Def_MarketplaceScalability_Params_IS

open MarketplaceScalability

namespace MSCut

theorem sol_ms_foc_output (M : Model) {ct : ℝ} (hct : ct ∈ Set.Ioc 0 M.cbar) (Ft : ℝ) :
    M.q ct ∈ M.J ∧
    (1 - M.α) * M.D (M.q ct) = ct ∧
    IsMaxOn (M.sellerProfit ct Ft) M.J (M.q ct) ∧
    ∀ x ∈ M.J, IsMaxOn (M.sellerProfit ct Ft) M.J x → x = M.q ct := by
  obtain ⟨q0, hq0J, hq0⟩ := M.range_foc ct hct
  have hex : ∃ a ∈ M.J, (fun x => (1 - M.α) * M.D x) a = ct := ⟨q0, hq0J, hq0⟩
  have hqJ : M.q ct ∈ M.J := Function.invFunOn_mem hex
  have hfoc : (1 - M.α) * M.D (M.q ct) = ct := Function.invFunOn_eq hex
  set q := M.q ct with hqdef
  have hJ : M.J = Set.Ioo 0 M.qbar := rfl
  rw [hJ] at hqJ
  have ha : 0 < 1 - M.α := by linarith [M.alpha_lt_one]
  -- D is strictly decreasing on J
  have hDanti : StrictAntiOn M.D (Set.Ioo 0 M.qbar) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioo 0 M.qbar)
    · intro x hx
      exact (M.differentiableAt_D x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioo] at hx
      exact M.deriv_D_neg x hx
  set g := M.sellerProfit ct Ft with hg
  have hgd : ∀ x ∈ Set.Ioo 0 M.qbar, HasDerivAt g ((1 - M.α) * M.D x - ct) x := by
    intro x hx
    have h := ((((M.hasDerivAt_R x hx).const_mul (1 - M.α)).sub
      ((hasDerivAt_id x).const_mul ct)).sub_const Ft)
    have hfun : g = fun y => (1 - M.α) * M.R y - ct * id y - Ft := by
      funext y; simp [hg, Params.sellerProfit]
    rw [hfun]
    simpa using h
  have hgc : ContinuousOn g (Set.Ioo 0 M.qbar) := fun x hx =>
    (hgd x hx).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn g (Set.Ioc 0 q) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioc 0 q)
    · exact hgc.mono (fun x hx => ⟨hx.1, lt_of_le_of_lt hx.2 hqJ.2⟩)
    · intro x hx
      rw [interior_Ioc] at hx
      have hxJ : x ∈ Set.Ioo 0 M.qbar := ⟨hx.1, hx.2.trans hqJ.2⟩
      rw [(hgd x hxJ).deriv]
      have := hDanti hxJ hqJ hx.2
      nlinarith
  have hanti : StrictAntiOn g (Set.Ico q M.qbar) := by
    apply strictAntiOn_of_deriv_neg (convex_Ico q M.qbar)
    · exact hgc.mono (fun x hx => ⟨lt_of_lt_of_le hqJ.1 hx.1, hx.2⟩)
    · intro x hx
      rw [interior_Ico] at hx
      have hxJ : x ∈ Set.Ioo 0 M.qbar := ⟨hqJ.1.trans hx.1, hx.2⟩
      rw [(hgd x hxJ).deriv]
      have := hDanti hqJ hxJ hx.1
      nlinarith
  have hstrict : ∀ x ∈ Set.Ioo 0 M.qbar, x ≠ q → g x < g q := by
    intro x hx hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact hmono ⟨hx.1, h.le⟩ ⟨hqJ.1, le_rfl⟩ h
    · exact hanti ⟨le_rfl, hqJ.2⟩ ⟨h.le, hx.2⟩ h
  have hmax : IsMaxOn g M.J q := by
    intro x hx
    rw [hJ] at hx
    by_cases hxq : x = q
    · rw [hxq]; exact le_refl (g q)
    · exact (hstrict x hx hxq).le
  refine ⟨hJ ▸ hqJ, hfoc, hmax, ?_⟩
  intro x hx hxmax
  rw [hJ] at hx
  by_contra hne
  have h1 := hstrict x hx hne
  have h2 : g q ≤ g x := hxmax (hJ ▸ hqJ)
  linarith

/-- The payoff at any output is at most the payoff at the optimum, for `p ∈ (0, c̄]`. -/
theorem sol_ms_profit_le_payoff (M : Model) {p : ℝ} (hp : p ∈ Set.Ioc 0 M.cbar) (Ft : ℝ)
    {x : ℝ} (hx : x ∈ M.J) : M.sellerProfit p Ft x ≤ M.sellerPayoff p Ft :=
  (sol_ms_foc_output M hp Ft).2.2.1 hx

theorem sol_ms_payoff_strictAnti (M : Model) (Ft : ℝ) :
    StrictAntiOn (fun p => M.sellerPayoff p Ft) (Set.Ioc 0 M.cbar) := by
  intro p₁ h₁ p₂ h₂ h12
  have hqJ := (sol_ms_foc_output M h₂ Ft).1
  have hq0 : 0 < M.q p₂ := hqJ.1
  have hle := sol_ms_profit_le_payoff M h₁ Ft hqJ
  show M.sellerProfit p₂ Ft (M.q p₂) < M.sellerPayoff p₁ Ft
  have : M.sellerProfit p₂ Ft (M.q p₂) < M.sellerProfit p₁ Ft (M.q p₂) := by
    simp only [Params.sellerProfit]; nlinarith
  linarith

/-- Envelope bound: `0 ≤ φ(p₁) − φ(p₂) ≤ (p₂ − p₁) q̄` for `p₁ ≤ p₂` in `(0, c̄]`. -/
theorem sol_ms_payoff_lipschitz (M : Model) (Ft : ℝ) {p₁ p₂ : ℝ}
    (h₁ : p₁ ∈ Set.Ioc 0 M.cbar) (h₂ : p₂ ∈ Set.Ioc 0 M.cbar) :
    |M.sellerPayoff p₁ Ft - M.sellerPayoff p₂ Ft| ≤ M.qbar * |p₁ - p₂| := by
  have hq1 := (sol_ms_foc_output M h₁ Ft).1
  have hq2 := (sol_ms_foc_output M h₂ Ft).1
  have a := sol_ms_profit_le_payoff M h₁ Ft hq2
  have b := sol_ms_profit_le_payoff M h₂ Ft hq1
  have hq1' : M.q p₁ < M.qbar := hq1.2
  have hq2' : M.q p₂ < M.qbar := hq2.2
  have hq1'' : 0 < M.q p₁ := hq1.1
  have hq2'' : 0 < M.q p₂ := hq2.1
  simp only [Params.sellerPayoff, Params.sellerProfit] at a b ⊢
  rw [abs_le]
  rcases le_total p₁ p₂ with h | h
  · rw [abs_of_nonpos (by linarith)]
    constructor <;> nlinarith
  · rw [abs_of_nonneg (by linarith)]
    constructor <;> nlinarith

theorem cutoff (M : Model) :
    ∃ ps,
      (ps ∈ Set.Ioc 0 M.cbar ∧ M.sellerPayoff ps M.f = M.sellerPayoff M.cown M.F) ∧
      (∀ ps' ∈ Set.Ioc 0 M.cbar,
        M.sellerPayoff ps' M.f = M.sellerPayoff M.cown M.F → ps' = ps) ∧
      M.cown < ps ∧
      ps < M.cbar ∧
      ∀ p ∈ Set.Ioc 0 M.cbar,
        (M.sellerPayoff M.cown M.F ≤ M.sellerPayoff p M.f ↔ p ≤ ps) := by
  set φ := fun p => M.sellerPayoff p M.f with hφ
  set t := M.sellerPayoff M.cown M.F with ht
  have hcown : M.cown ∈ Set.Ioc 0 M.cbar :=
    ⟨M.cown_pos, by linarith [M.cown_lt_c, M.c_lt_cbar]⟩
  have hcbar : M.cbar ∈ Set.Ioc 0 M.cbar := ⟨hcown.1.trans_le hcown.2, le_rfl⟩
  have hA : StrictAntiOn φ (Set.Ioc 0 M.cbar) := sol_ms_payoff_strictAnti M M.f
  have hsub : Set.Icc M.cown M.cbar ⊆ Set.Ioc 0 M.cbar :=
    fun x hx => ⟨hcown.1.trans_le hx.1, hx.2⟩
  have hcont : ContinuousOn φ (Set.Icc M.cown M.cbar) := by
    rw [Metric.continuousOn_iff]
    intro x hx ε hε
    refine ⟨ε / (M.qbar + 1), div_pos hε (by linarith [M.qbar_pos]), ?_⟩
    intro y hy hxy
    rw [Real.dist_eq] at hxy ⊢
    have := sol_ms_payoff_lipschitz M M.f (hsub hy) (hsub hx)
    have h2 : M.qbar * |y - x| ≤ (M.qbar + 1) * |y - x| := by
      nlinarith [abs_nonneg (y - x)]
    have h3 : (M.qbar + 1) * |y - x| < ε := by
      rw [lt_div_iff₀ (by linarith [M.qbar_pos])] at hxy; linarith
    linarith
  have hlow : φ M.cbar < t := M.assumption1_right
  have hhigh : t < φ M.cown := by
    simp only [hφ, ht, Params.sellerPayoff, Params.sellerProfit]
    linarith [M.f_lt_F]
  obtain ⟨ps, hpsI, hpsv⟩ := intermediate_value_Icc' (hcown.2) hcont ⟨hlow.le, hhigh.le⟩
  have hpsC : ps ∈ Set.Ioc 0 M.cbar := hsub hpsI
  have hne1 : ps ≠ M.cown := by rintro rfl; exact absurd hpsv (ne_of_gt hhigh)
  have hne2 : ps ≠ M.cbar := by rintro rfl; exact absurd hpsv (ne_of_lt hlow)
  refine ⟨ps, ⟨hpsC, hpsv⟩, ?_, lt_of_le_of_ne hpsI.1 (Ne.symm hne1),
    lt_of_le_of_ne hpsI.2 hne2, ?_⟩
  · intro ps' hps' h
    exact hA.injOn hps' hpsC (h.trans hpsv.symm)
  · intro p hp
    have : t ≤ φ p ↔ p ≤ ps := by rw [← hpsv]; exact hA.le_iff_ge hpsC hp
    exact this

end MSCut

open MarketplaceScalability Filter Topology

namespace MSMargins

lemma one_sub_pos (M : Model) : 0 < 1 - M.α := by linarith [M.alpha_lt_one]

lemma D_anti (M : Model) : StrictAntiOn M.D M.J := by
  apply strictAntiOn_of_deriv_neg (convex_Ioo 0 M.qbar)
  · intro x hx
    exact (M.differentiableAt_D x hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioo] at hx
    exact M.deriv_D_neg x hx

/-- The image of `J` under `(1 - α) D` is a neighbourhood of each of its points. -/
lemma image_mem_nhds (M : Model) {x : ℝ} (hx : x ∈ M.J) :
    (fun y => (1 - M.α) * M.D y) '' M.J ∈ 𝓝 ((1 - M.α) * M.D x) := by
  set g := fun y => (1 - M.α) * M.D y with hg
  have hJ : M.J = Set.Ioo 0 M.qbar := rfl
  rw [hJ] at hx
  obtain ⟨a, ha0, hax⟩ := exists_between hx.1
  obtain ⟨b, hxb, hbq⟩ := exists_between hx.2
  have haJ : a ∈ M.J := ⟨ha0, hax.trans hx.2⟩
  have hbJ : b ∈ M.J := ⟨hx.1.trans hxb, hbq⟩
  have hxJ : x ∈ M.J := hx
  have hga : g x < g a := by
    have := D_anti M haJ hxJ hax
    simp only [hg]; nlinarith [one_sub_pos M]
  have hgb : g b < g x := by
    have := D_anti M hxJ hbJ hxb
    simp only [hg]; nlinarith [one_sub_pos M]
  have hcont : ContinuousOn g (Set.Icc a b) := by
    intro y hy
    have hyJ : y ∈ M.J := ⟨ha0.trans_le hy.1, hy.2.trans_lt hbq⟩
    exact ((M.differentiableAt_D y hyJ).continuousAt.const_mul _).continuousWithinAt
  have hsub : Set.Ioo (g b) (g a) ⊆ g '' M.J := by
    intro y hy
    obtain ⟨z, hz, hzy⟩ :=
      intermediate_value_Icc' (hax.trans hxb).le hcont (Set.Ioo_subset_Icc_self hy)
    exact ⟨z, ⟨ha0.trans_le hz.1, hz.2.trans_lt hbq⟩, hzy⟩
  exact Filter.mem_of_superset (Ioo_mem_nhds hgb hga) hsub

lemma q_spec (M : Model) {r : ℝ} (hr : r ∈ (fun y => (1 - M.α) * M.D y) '' M.J) :
    M.q r ∈ M.J ∧ (1 - M.α) * M.D (M.q r) = r := by
  obtain ⟨x, hxJ, hx⟩ := hr
  have hex : ∃ a ∈ M.J, (fun y => (1 - M.α) * M.D y) a = r := ⟨x, hxJ, hx⟩
  exact ⟨Function.invFunOn_mem hex, Function.invFunOn_eq hex⟩

/-- `q` is continuous at every point of the image. -/
lemma q_continuousAt (M : Model) {r : ℝ} (hr : r ∈ (fun y => (1 - M.α) * M.D y) '' M.J) :
    ContinuousAt M.q r := by
  set g := fun y => (1 - M.α) * M.D y with hg
  obtain ⟨hqJ, hqr⟩ := q_spec M hr
  have hJ : M.J = Set.Ioo 0 M.qbar := rfl
  have hnhds := image_mem_nhds M hqJ
  have hgq : g (M.q r) = r := hqr
  rw [hqr] at hnhds
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hqJ' : M.q r ∈ Set.Ioo 0 M.qbar := hqJ
  -- pick points a < q r < b inside J within ε
  set a := max (M.q r - ε / 2) (M.q r / 2) with ha
  set b := min (M.q r + ε / 2) ((M.q r + M.qbar) / 2) with hb
  have haJ : a ∈ M.J := by
    rw [hJ]; constructor
    · exact lt_of_lt_of_le (by linarith [hqJ'.1]) (le_max_right _ _)
    · exact max_lt (by linarith [hqJ'.2]) (by linarith [hqJ'.1, hqJ'.2])
  have hbJ : b ∈ M.J := by
    rw [hJ]; constructor
    · exact lt_min (by linarith [hqJ'.1]) (by linarith [hqJ'.1, hqJ'.2])
    · exact lt_of_le_of_lt (min_le_right _ _) (by linarith [hqJ'.2])
  have hax : a < M.q r := max_lt (by linarith) (by linarith [hqJ'.1])
  have hxb : M.q r < b := lt_min (by linarith) (by linarith [hqJ'.2])
  have hga : r < g a := by
    have := D_anti M haJ hqJ hax
    rw [← hgq]; simp only [hg]; nlinarith [one_sub_pos M]
  have hgb : g b < r := by
    have := D_anti M hqJ hbJ hxb
    rw [← hgq]; simp only [hg]; nlinarith [one_sub_pos M]
  obtain ⟨δ0, hδ0, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  refine ⟨min δ0 (min (g a - r) (r - g b)), lt_min hδ0 (lt_min (by linarith) (by linarith)), ?_⟩
  intro s hs
  have hs0 : dist s r < δ0 := lt_of_lt_of_le hs (min_le_left _ _)
  have hs1 : |s - r| < min (g a - r) (r - g b) :=
    lt_of_lt_of_le hs (min_le_right _ _)
  rw [abs_lt] at hs1
  have hs1a := lt_of_lt_of_le hs1.2 (min_le_left _ _)
  have hs1b : -(r - g b) < s - r := lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) hs1.1
  obtain ⟨hqsJ, hqs⟩ := q_spec M (hball hs0)
  have hgs : g (M.q s) = s := hqs
  have h1 : a < M.q s := by
    by_contra h
    push Not at h
    rcases h.lt_or_eq with h | h
    · have := D_anti M hqsJ haJ h
      have : g a < g (M.q s) := by simp only [hg]; nlinarith [one_sub_pos M]
      linarith
    · rw [h] at hgs; linarith
  have h2 : M.q s < b := by
    by_contra h
    push Not at h
    rcases h.lt_or_eq with h | h
    · have := D_anti M hbJ hqsJ h
      have : g (M.q s) < g b := by simp only [hg]; nlinarith [one_sub_pos M]
      linarith
    · rw [← h] at hgs; linarith
  rw [Real.dist_eq, abs_lt]
  constructor
  · have : M.q r - ε / 2 ≤ a := le_max_left _ _
    linarith
  · have : b ≤ M.q r + ε / 2 := min_le_left _ _
    linarith

lemma q_hasDerivAt (M : Model) {r : ℝ} (hr : r ∈ (fun y => (1 - M.α) * M.D y) '' M.J) :
    HasDerivAt M.q (1 / ((1 - M.α) * deriv M.D (M.q r))) r := by
  obtain ⟨hqJ, hqr⟩ := q_spec M hr
  have hf : HasDerivAt (fun y => (1 - M.α) * M.D y) ((1 - M.α) * deriv M.D (M.q r)) (M.q r) :=
    (M.differentiableAt_D _ hqJ).hasDerivAt.const_mul _
  have hne : (1 - M.α) * deriv M.D (M.q r) ≠ 0 :=
    mul_ne_zero (one_sub_pos M).ne' (M.deriv_D_neg _ hqJ).ne
  have hev : ∀ᶠ y in 𝓝 r, (fun y => (1 - M.α) * M.D y) (M.q y) = y := by
    obtain ⟨x, hxJ, hx⟩ := hr
    have := image_mem_nhds M hxJ
    rw [show (1 - M.α) * M.D x = r from hx] at this
    filter_upwards [this] with y hy using (q_spec M hy).2
  rw [one_div]
  exact HasDerivAt.of_local_left_inverse (q_continuousAt M hr) hf hne hev

lemma ratio (M : Model) {p : ℝ} (hp : p ∈ Set.Ioc 0 M.cbar) :
    HasDerivAt (fun r => deriv M.pi r / deriv M.q r)
      (1 + 1 / (1 - M.α) + (1 - M.α) * deriv (deriv M.D) (M.q p) * M.q p * deriv M.q p) p ∧
    0 < 1 + 1 / (1 - M.α) + (1 - M.α) * deriv (deriv M.D) (M.q p) * M.q p * deriv M.q p := by
  set S := (fun y => (1 - M.α) * M.D y) '' M.J with hS
  have hpS : p ∈ S := by
    obtain ⟨x, hxJ, hx⟩ := M.range_foc p hp
    exact ⟨x, hxJ, hx⟩
  have ha := one_sub_pos M
  have hSn : S ∈ 𝓝 p := by
    obtain ⟨x, hxJ, hx⟩ := hpS
    have := image_mem_nhds M hxJ
    rwa [show (1 - M.α) * M.D x = p from hx] at this
  obtain ⟨hqpJ, hqp⟩ := q_spec M hpS
  -- the derivative of q and of π at every point of S
  have hderq : ∀ r ∈ S, deriv M.q r = 1 / ((1 - M.α) * deriv M.D (M.q r)) :=
    fun r hr => (q_hasDerivAt M hr).deriv
  have hpi : ∀ r ∈ S, HasDerivAt M.pi
      (M.α * (M.D (M.q r) * deriv M.q r) + (1 * M.q r + (r - M.c) * deriv M.q r)) r := by
    intro r hr
    obtain ⟨hqJ, -⟩ := q_spec M hr
    have hq := q_hasDerivAt M hr
    rw [← hq.deriv] at hq
    have hR : HasDerivAt (fun y => M.R (M.q y)) (M.D (M.q r) * deriv M.q r) r :=
      (M.hasDerivAt_R _ hqJ).comp r hq
    have h := (hR.const_mul M.α).add (((hasDerivAt_id r).sub_const M.c).mul hq)
    exact h
  -- near p the ratio has a closed form
  set h : ℝ → ℝ := fun r =>
    M.α * M.D (M.q r) + (1 - M.α) * M.q r * deriv M.D (M.q r) + r - M.c with hh
  have heq : (fun r => deriv M.pi r / deriv M.q r) =ᶠ[𝓝 p] h := by
    filter_upwards [hSn] with r hr
    obtain ⟨hqJ, -⟩ := q_spec M hr
    rw [(hpi r hr).deriv, hderq r hr]
    have hD := (M.deriv_D_neg _ hqJ).ne
    simp only [hh]
    field_simp
    ring
  -- derivative of the closed form
  obtain ⟨hqJ, -⟩ := q_spec M hpS
  have hq := q_hasDerivAt M hpS
  rw [← hq.deriv] at hq
  have hD : HasDerivAt (fun r => M.D (M.q r)) (deriv M.D (M.q p) * deriv M.q p) p :=
    (M.differentiableAt_D _ hqJ).hasDerivAt.comp p hq
  have hD' : HasDerivAt (fun r => deriv M.D (M.q r))
      (deriv (deriv M.D) (M.q p) * deriv M.q p) p :=
    (M.differentiableAt_deriv_D _ hqJ).hasDerivAt.comp p hq
  have hhd := ((((hD.const_mul M.α).add ((hq.const_mul (1 - M.α)).mul hD')).add
    (hasDerivAt_id p)).sub_const M.c)
  have hqd : deriv M.q p = 1 / ((1 - M.α) * deriv M.D (M.q p)) := hderq p hpS
  have hDn := (M.deriv_D_neg _ hqJ).ne
  have hval : M.α * (deriv M.D (M.q p) * deriv M.q p) +
      ((1 - M.α) * deriv M.q p * deriv M.D (M.q p) +
        (1 - M.α) * M.q p * (deriv (deriv M.D) (M.q p) * deriv M.q p)) + 1 =
      1 + 1 / (1 - M.α) + (1 - M.α) * deriv (deriv M.D) (M.q p) * M.q p * deriv M.q p := by
    rw [hqd]
    field_simp
    ring
  refine ⟨?_, ?_⟩
  · have := hhd.congr_of_eventuallyEq heq
    rw [← hval]
    convert this using 1
  · have hqneg : deriv M.q p < 0 := by
      rw [hqd]
      exact div_neg_of_pos_of_neg one_pos (mul_neg_of_pos_of_neg ha (M.deriv_D_neg _ hqJ))
    have hq0 : 0 < M.q p := hqJ.1
    have h2 := M.deriv2_D_nonpos _ hqJ
    have : 0 ≤ (1 - M.α) * deriv (deriv M.D) (M.q p) * M.q p * deriv M.q p := by
      have h3 : (1 - M.α) * deriv (deriv M.D) (M.q p) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha.le h2
      have h4 : (1 - M.α) * deriv (deriv M.D) (M.q p) * M.q p ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg h3 hq0.le
      exact mul_nonneg_of_nonpos_of_nonpos h4 hqneg.le
    have : 0 < 1 / (1 - M.α) := by positivity
    linarith

lemma S_of_Ioc (M : Model) {p : ℝ} (hp : p ∈ Set.Ioc 0 M.cbar) :
    p ∈ (fun y => (1 - M.α) * M.D y) '' M.J := by
  obtain ⟨x, hxJ, hx⟩ := M.range_foc p hp
  exact ⟨x, hxJ, hx⟩

lemma q_deriv_neg (M : Model) {p : ℝ} (hp : p ∈ Set.Ioc 0 M.cbar) : deriv M.q p < 0 := by
  have hS := S_of_Ioc M hp
  rw [(q_hasDerivAt M hS).deriv]
  exact div_neg_of_pos_of_neg one_pos
    (mul_neg_of_pos_of_neg (one_sub_pos M) (M.deriv_D_neg _ (q_spec M hS).1))

lemma pi_differentiableAt (M : Model) {p : ℝ} (hp : p ∈ Set.Ioc 0 M.cbar) :
    DifferentiableAt ℝ M.pi p := by
  have hS := S_of_Ioc M hp
  obtain ⟨hqJ, -⟩ := q_spec M hS
  have hq := q_hasDerivAt M hS
  have hR := (M.hasDerivAt_R _ hqJ).comp p hq
  have h : HasDerivAt M.pi _ p := (hR.const_mul M.α).add (((hasDerivAt_id p).sub_const M.c).mul hq)
  exact h.differentiableAt

lemma strict (M : Model) :
    ∀ p₁ ∈ Set.Ioc 0 M.cbar, ∀ p₂ ∈ Set.Ioc 0 M.cbar, ∀ p₃ ∈ Set.Ioc 0 M.cbar,
      p₁ < p₂ → p₂ < p₃ → min (M.pi p₁) (M.pi p₃) < M.pi p₂ := by
  intro p₁ h1 p₂ h2 p₃ h3 h12 h23
  set g : ℝ → ℝ := fun r => deriv M.pi r / deriv M.q r with hg
  have hmono : StrictMonoOn g (Set.Ioc 0 M.cbar) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioc 0 M.cbar)
    · intro x hx
      exact (ratio M hx).1.continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioc] at hx
      have hx' : x ∈ Set.Ioc 0 M.cbar := Set.Ioo_subset_Ioc_self hx
      rw [(ratio M hx').1.deriv]
      exact (ratio M hx').2
  have hsub : ∀ {a b : ℝ}, a ∈ Set.Ioc 0 M.cbar → b ∈ Set.Ioc 0 M.cbar →
      Set.Icc a b ⊆ Set.Ioc 0 M.cbar := fun ha hb => Set.ordConnected_Ioc.out ha hb
  have hcont : ∀ {a b : ℝ}, a ∈ Set.Ioc 0 M.cbar → b ∈ Set.Ioc 0 M.cbar →
      ContinuousOn M.pi (Set.Icc a b) := fun ha hb x hx =>
    (pi_differentiableAt M (hsub ha hb hx)).continuousAt.continuousWithinAt
  have hdiffOn : ∀ {a b : ℝ}, a ∈ Set.Ioc 0 M.cbar → b ∈ Set.Ioc 0 M.cbar →
      DifferentiableOn ℝ M.pi (Set.Ioo a b) := fun ha hb x hx =>
    (pi_differentiableAt M (hsub ha hb (Set.Ioo_subset_Icc_self hx))).differentiableWithinAt
  have hpi_eq : ∀ x ∈ Set.Ioc 0 M.cbar, deriv M.pi x = g x * deriv M.q x := fun x hx =>
    (div_mul_cancel₀ _ (q_deriv_neg M hx).ne).symm
  by_contra hcon
  push Not at hcon
  obtain ⟨a, ha, hda⟩ := exists_deriv_eq_slope M.pi h12 (hcont h1 h2) (hdiffOn h1 h2)
  obtain ⟨b, hb, hdb⟩ := exists_deriv_eq_slope M.pi h23 (hcont h2 h3) (hdiffOn h2 h3)
  have haI : a ∈ Set.Ioc 0 M.cbar := hsub h1 h2 (Set.Ioo_subset_Icc_self ha)
  have hbI : b ∈ Set.Ioc 0 M.cbar := hsub h2 h3 (Set.Ioo_subset_Icc_self hb)
  have hm1 := min_le_left (M.pi p₁) (M.pi p₃)
  have hm3 := min_le_right (M.pi p₁) (M.pi p₃)
  have hda' : deriv M.pi a ≤ 0 := by
    rw [hda]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  have hdb' : 0 ≤ deriv M.pi b := by
    rw [hdb]; exact div_nonneg (by linarith) (by linarith)
  rw [hpi_eq a haI] at hda'
  rw [hpi_eq b hbI] at hdb'
  have hqa := q_deriv_neg M haI
  have hqb := q_deriv_neg M hbI
  have hga : 0 ≤ g a := by
    by_contra h
    push Not at h
    linarith [mul_pos_of_neg_of_neg h hqa]
  have hgb : g b ≤ 0 := by
    by_contra h
    push Not at h
    linarith [mul_neg_of_pos_of_neg h hqb]
  have := hmono haI hbI (ha.2.trans hb.1)
  linarith

lemma max_unique (M : Model) {ps : ℝ} (hps : ps ≤ M.cbar) {x y : ℝ}
    (hx : x ∈ Set.Ioc 0 ps) (hy : y ∈ Set.Ioc 0 ps) (hmax : IsMaxOn M.pi (Set.Ioc 0 ps) x)
    (hxy : M.pi x ≤ M.pi y) : x = y := by
  have hsub : Set.Ioc 0 ps ⊆ Set.Ioc 0 M.cbar := Set.Ioc_subset_Ioc_right hps
  have hm : (x + y) / 2 ∈ Set.Ioc 0 ps := ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩
  have hmax' : M.pi ((x + y) / 2) ≤ M.pi x := hmax hm
  rcases lt_trichotomy x y with h | h | h
  · have := strict M x (hsub hx) _ (hsub hm) y (hsub hy) (by linarith) (by linarith)
    rw [min_eq_left hxy] at this
    linarith
  · exact h
  · have := strict M y (hsub hy) _ (hsub hm) x (hsub hx) (by linarith) (by linarith)
    have hle : min (M.pi y) (M.pi x) ≥ M.pi x := le_min hxy le_rfl
    linarith


theorem sol_ms_foc_output (M : Model) {ct : ℝ} (hct : ct ∈ Set.Ioc 0 M.cbar) (Ft : ℝ) :
    M.q ct ∈ M.J ∧
    (1 - M.α) * M.D (M.q ct) = ct ∧
    IsMaxOn (M.sellerProfit ct Ft) M.J (M.q ct) ∧
    ∀ x ∈ M.J, IsMaxOn (M.sellerProfit ct Ft) M.J x → x = M.q ct := by
  obtain ⟨q0, hq0J, hq0⟩ := M.range_foc ct hct
  have hex : ∃ a ∈ M.J, (fun x => (1 - M.α) * M.D x) a = ct := ⟨q0, hq0J, hq0⟩
  have hqJ : M.q ct ∈ M.J := Function.invFunOn_mem hex
  have hfoc : (1 - M.α) * M.D (M.q ct) = ct := Function.invFunOn_eq hex
  set q := M.q ct with hqdef
  have hJ : M.J = Set.Ioo 0 M.qbar := rfl
  rw [hJ] at hqJ
  have ha : 0 < 1 - M.α := by linarith [M.alpha_lt_one]
  -- D is strictly decreasing on J
  have hDanti : StrictAntiOn M.D (Set.Ioo 0 M.qbar) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioo 0 M.qbar)
    · intro x hx
      exact (M.differentiableAt_D x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioo] at hx
      exact M.deriv_D_neg x hx
  set g := M.sellerProfit ct Ft with hg
  have hgd : ∀ x ∈ Set.Ioo 0 M.qbar, HasDerivAt g ((1 - M.α) * M.D x - ct) x := by
    intro x hx
    have h := ((((M.hasDerivAt_R x hx).const_mul (1 - M.α)).sub
      ((hasDerivAt_id x).const_mul ct)).sub_const Ft)
    have hfun : g = fun y => (1 - M.α) * M.R y - ct * id y - Ft := by
      funext y; simp [hg, Params.sellerProfit]
    rw [hfun]
    simpa using h
  have hgc : ContinuousOn g (Set.Ioo 0 M.qbar) := fun x hx =>
    (hgd x hx).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn g (Set.Ioc 0 q) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioc 0 q)
    · exact hgc.mono (fun x hx => ⟨hx.1, lt_of_le_of_lt hx.2 hqJ.2⟩)
    · intro x hx
      rw [interior_Ioc] at hx
      have hxJ : x ∈ Set.Ioo 0 M.qbar := ⟨hx.1, hx.2.trans hqJ.2⟩
      rw [(hgd x hxJ).deriv]
      have := hDanti hxJ hqJ hx.2
      nlinarith
  have hanti : StrictAntiOn g (Set.Ico q M.qbar) := by
    apply strictAntiOn_of_deriv_neg (convex_Ico q M.qbar)
    · exact hgc.mono (fun x hx => ⟨lt_of_lt_of_le hqJ.1 hx.1, hx.2⟩)
    · intro x hx
      rw [interior_Ico] at hx
      have hxJ : x ∈ Set.Ioo 0 M.qbar := ⟨hqJ.1.trans hx.1, hx.2⟩
      rw [(hgd x hxJ).deriv]
      have := hDanti hqJ hxJ hx.1
      nlinarith
  have hstrict : ∀ x ∈ Set.Ioo 0 M.qbar, x ≠ q → g x < g q := by
    intro x hx hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact hmono ⟨hx.1, h.le⟩ ⟨hqJ.1, le_rfl⟩ h
    · exact hanti ⟨le_rfl, hqJ.2⟩ ⟨h.le, hx.2⟩ h
  have hmax : IsMaxOn g M.J q := by
    intro x hx
    rw [hJ] at hx
    by_cases hxq : x = q
    · rw [hxq]; exact le_refl (g q)
    · exact (hstrict x hx hxq).le
  refine ⟨hJ ▸ hqJ, hfoc, hmax, ?_⟩
  intro x hx hxmax
  rw [hJ] at hx
  by_contra hne
  have h1 := hstrict x hx hne
  have h2 : g q ≤ g x := hxmax (hJ ▸ hqJ)
  linarith

/-- The payoff at any output is at most the payoff at the optimum, for `p ∈ (0, c̄]`. -/
theorem sol_ms_profit_le_payoff (M : Model) {p : ℝ} (hp : p ∈ Set.Ioc 0 M.cbar) (Ft : ℝ)
    {x : ℝ} (hx : x ∈ M.J) : M.sellerProfit p Ft x ≤ M.sellerPayoff p Ft :=
  (sol_ms_foc_output M hp Ft).2.2.1 hx

theorem sol_ms_payoff_strictAnti (M : Model) (Ft : ℝ) :
    StrictAntiOn (fun p => M.sellerPayoff p Ft) (Set.Ioc 0 M.cbar) := by
  intro p₁ h₁ p₂ h₂ h12
  have hqJ := (sol_ms_foc_output M h₂ Ft).1
  have hq0 : 0 < M.q p₂ := hqJ.1
  have hle := sol_ms_profit_le_payoff M h₁ Ft hqJ
  show M.sellerProfit p₂ Ft (M.q p₂) < M.sellerPayoff p₁ Ft
  have : M.sellerProfit p₂ Ft (M.q p₂) < M.sellerProfit p₁ Ft (M.q p₂) := by
    simp only [Params.sellerProfit]; nlinarith
  linarith

theorem piS_eq (M : Model) {ps : ℝ} (hps : ps ∈ Set.Ioc 0 M.cbar)
    (hcut : M.sellerPayoff ps M.f = M.sellerPayoff M.cown M.F) {p : ℝ} (hp : 0 < p) :
    M.piS p = if p ≤ ps then M.pi p else M.piO := by
  have hA := sol_ms_payoff_strictAnti M M.f
  have huse : M.usesPlatformS p ↔ p ≤ ps := by
    constructor
    · rintro ⟨hpc, hge⟩
      have : M.sellerPayoff ps M.f ≤ M.sellerPayoff p M.f := hcut ▸ hge
      exact (hA.le_iff_ge hps ⟨hp, hpc⟩).mp this
    · intro hle
      have hpC : p ∈ Set.Ioc 0 M.cbar := ⟨hp, hle.trans hps.2⟩
      exact ⟨hpC.2, hcut ▸ hA.antitoneOn hpC hps hle⟩
  unfold Params.piS
  by_cases h : p ≤ ps
  · rw [if_pos (huse.mpr h), if_pos h]
  · rw [if_neg (fun h' => h (huse.mp h')), if_neg h]

lemma pi_hasDerivAt (M : Model) {p : ℝ} (hp : p ∈ Set.Ioc 0 M.cbar) :
    HasDerivAt M.pi (M.α * (M.D (M.q p) * deriv M.q p) + (1 * M.q p + (p - M.c) * deriv M.q p)) p := by
  have hS := S_of_Ioc M hp
  obtain ⟨hqJ, -⟩ := q_spec M hS
  have hq := q_hasDerivAt M hS
  rw [← hq.deriv] at hq
  have hR := (M.hasDerivAt_R _ hqJ).comp p hq
  exact (hR.const_mul M.α).add (((hasDerivAt_id p).sub_const M.c).mul hq)

/-- `π` is monotone below `(1 - α) c`. -/
lemma pi_mono (M : Model) {a : ℝ} (ha : a ≤ M.cbar) (hac : a ≤ (1 - M.α) * M.c) :
    MonotoneOn M.pi (Set.Ioc 0 a) := by
  have hsub : Set.Ioc 0 a ⊆ Set.Ioc 0 M.cbar := Set.Ioc_subset_Ioc_right ha
  apply (strictMonoOn_of_deriv_pos (convex_Ioc 0 a) _ _).monotoneOn
  · intro x hx
    exact (pi_differentiableAt M (hsub hx)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioc] at hx
    have hxI : x ∈ Set.Ioc 0 M.cbar := hsub (Set.Ioo_subset_Ioc_self hx)
    rw [(pi_hasDerivAt M hxI).deriv]
    obtain ⟨hqJ, hfoc⟩ := q_spec M (S_of_Ioc M hxI)
    have hq0 : 0 < M.q x := hqJ.1
    have hqd := q_deriv_neg M hxI
    have h1 := one_sub_pos M
    have hlt : M.α * M.D (M.q x) + x - M.c < 0 := by
      have hx2 : x < (1 - M.α) * M.c := hx.2.trans_le hac
      have hD : M.D (M.q x) * (1 - M.α) = x := by linarith
      have hc : M.α * M.D (M.q x) + x - M.c = (x - (1 - M.α) * M.c) / (1 - M.α) := by
        field_simp
        nlinarith
      rw [hc]
      exact div_neg_of_neg_of_pos (by linarith) h1
    nlinarith [mul_pos_of_neg_of_neg hlt hqd]

lemma attain (M : Model) {b : ℝ} (hb : b ∈ Set.Ioc 0 M.cbar) :
    ∃ p ∈ Set.Ioc 0 b, IsMaxOn M.pi (Set.Ioc 0 b) p := by
  set a := min b ((1 - M.α) * M.c) with ha
  have ha0 : 0 < a := lt_min hb.1 (mul_pos (one_sub_pos M) (M.cown_pos.trans M.cown_lt_c))
  have hab : a ≤ b := min_le_left _ _
  have hsub : Set.Icc a b ⊆ Set.Ioc 0 M.cbar := fun x hx => ⟨ha0.trans_le hx.1, hx.2.trans hb.2⟩
  have hcont : ContinuousOn M.pi (Set.Icc a b) := fun x hx =>
    (pi_differentiableAt M (hsub hx)).continuousAt.continuousWithinAt
  obtain ⟨p, hp, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hab) hcont
  have hmono := pi_mono M (hab.trans hb.2) (min_le_right _ _)
  refine ⟨p, ⟨ha0.trans_le hp.1, hp.2⟩, ?_⟩
  intro y hy
  show M.pi y ≤ M.pi p
  by_cases hya : y ≤ a
  · have h1 : M.pi y ≤ M.pi a := hmono ⟨hy.1, hya⟩ ⟨ha0, le_rfl⟩ hya
    have h2 : M.pi a ≤ M.pi p := hmax ⟨le_rfl, hab⟩
    linarith
  · exact hmax ⟨(not_le.mp hya).le, hy.2⟩

lemma sSup_eq (M : Model) {b p : ℝ} (hp : p ∈ Set.Ioc 0 b) (hmax : IsMaxOn M.pi (Set.Ioc 0 b) p) :
    sSup (M.pi '' Set.Ioc 0 b) = M.pi p := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨p, hp, rfl⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact hmax hy

end MSMargins

theorem MSMargins.margins (M : Model) {ps : ℝ} (hps : ps ∈ Set.Ioc 0 M.cbar)
    (hcut : M.sellerPayoff ps M.f = M.sellerPayoff M.cown M.F) :
    (∃ p ∈ Set.Ioc 0 M.cbar, IsMaxOn M.pi (Set.Ioc 0 M.cbar) p) ∧
    (∃ p ∈ Set.Ioc 0 ps, IsMaxOn M.pi (Set.Ioc 0 ps) p) ∧
    (∀ p ∈ Set.Ioc 0 M.cbar, ∀ p' ∈ Set.Ioc 0 M.cbar,
      IsMaxOn M.pi (Set.Ioc 0 M.cbar) p → IsMaxOn M.pi (Set.Ioc 0 M.cbar) p' → p = p') ∧
    (∀ p ∈ Set.Ioc 0 ps, ∀ p' ∈ Set.Ioc 0 ps,
      IsMaxOn M.pi (Set.Ioc 0 ps) p → IsMaxOn M.pi (Set.Ioc 0 ps) p' → p = p') ∧
    M.IN = max (sSup (M.pi '' Set.Ioc 0 M.cbar) - M.piM) 0 ∧
    M.IS = max (sSup (M.pi '' Set.Ioc 0 ps) - M.piO) 0 := by
  have hcb : M.cbar ∈ Set.Ioc 0 M.cbar :=
    ⟨M.cown_pos.trans (M.cown_lt_c.trans M.c_lt_cbar), le_rfl⟩
  obtain ⟨pN, hpN, hN⟩ := attain M hcb
  obtain ⟨pS, hpS, hS⟩ := attain M hps
  refine ⟨⟨pN, hpN, hN⟩, ⟨pS, hpS, hS⟩, ?_, ?_, ?_, ?_⟩
  · intro p hp p' hp' h h'
    exact max_unique M le_rfl hp hp' h (h' hp)
  · intro p hp p' hp' h h'
    exact max_unique M hps.2 hp hp' h (h' hp)
  · rw [sSup_eq M hpN hN]
    unfold Params.IN
    have hG : IsGreatest (M.piN '' Set.Ioi 0) (max (M.pi pN) M.piM) := by
      refine ⟨?_, ?_⟩
      · rcases le_total M.piM (M.pi pN) with h | h
        · refine ⟨pN, hpN.1, ?_⟩
          rw [max_eq_left h, Params.piN, if_pos hpN.2]
        · refine ⟨M.cbar + 1, Set.mem_Ioi.mpr (by linarith [hcb.1]), ?_⟩
          rw [max_eq_right h, Params.piN, if_neg (not_le.mpr (by linarith))]
      · rintro _ ⟨y, hy, rfl⟩
        unfold Params.piN
        split_ifs with h
        · exact (hN ⟨hy, h⟩).trans (le_max_left _ _)
        · exact le_max_right _ _
    rw [hG.csSup_eq, ← max_sub_sub_right, sub_self]
  · rw [sSup_eq M hpS hS]
    unfold Params.IS
    have hG : IsGreatest (M.piS '' Set.Ioi 0) (max (M.pi pS) M.piO) := by
      refine ⟨?_, ?_⟩
      · rcases le_total M.piO (M.pi pS) with h | h
        · refine ⟨pS, hpS.1, ?_⟩
          rw [max_eq_left h, piS_eq M hps hcut hpS.1, if_pos hpS.2]
        · refine ⟨ps + 1, Set.mem_Ioi.mpr (by linarith [hps.1]), ?_⟩
          rw [max_eq_right h, piS_eq M hps hcut (by linarith [hps.1]), if_neg (not_le.mpr (by linarith))]
      · rintro _ ⟨y, hy, rfl⟩
        rw [piS_eq M hps hcut hy]
        split_ifs with h
        · exact (hS ⟨hy, h⟩).trans (le_max_left _ _)
        · exact le_max_right _ _
    rw [hG.csSup_eq, ← max_sub_sub_right, sub_self]

namespace MSChain

lemma D_anti (M : Model) : StrictAntiOn M.D M.J := by
  apply strictAntiOn_of_deriv_neg (convex_Ioo 0 M.qbar)
  · intro x hx
    exact (M.differentiableAt_D x hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioo] at hx
    exact M.deriv_D_neg x hx

lemma R_mono (M : Model) : StrictMonoOn M.R M.J := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo 0 M.qbar)
  · intro x hx
    exact (M.hasDerivAt_R x hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioo] at hx
    rw [(M.hasDerivAt_R x hx).deriv]
    exact M.D_pos x hx

lemma q_spec (M : Model) {p : ℝ} (hp : p ∈ Set.Ioc 0 M.cbar) :
    M.q p ∈ M.J ∧ (1 - M.α) * M.D (M.q p) = p := by
  obtain ⟨x, hxJ, hx⟩ := M.range_foc p hp
  have hex : ∃ a ∈ M.J, (fun y => (1 - M.α) * M.D y) a = p := ⟨x, hxJ, hx⟩
  exact ⟨Function.invFunOn_mem hex, Function.invFunOn_eq hex⟩

lemma q_anti (M : Model) {p₁ p₂ : ℝ} (h₁ : p₁ ∈ Set.Ioc 0 M.cbar) (h₂ : p₂ ∈ Set.Ioc 0 M.cbar)
    (h : p₁ ≤ p₂) : M.q p₂ ≤ M.q p₁ := by
  obtain ⟨hJ₁, hf₁⟩ := q_spec M h₁
  obtain ⟨hJ₂, hf₂⟩ := q_spec M h₂
  by_contra hlt
  replace hlt := not_le.mp hlt
  have hD := D_anti M hJ₁ hJ₂ hlt
  have ha : 0 < 1 - M.α := by linarith [M.alpha_lt_one]
  nlinarith

lemma piM_le_piO (M : Model) : M.piM ≤ M.piO := by
  have hc : M.cown ∈ Set.Ioc 0 M.cbar :=
    ⟨M.cown_pos, (M.cown_lt_c.trans M.c_lt_cbar).le⟩
  have hb : M.cbar ∈ Set.Ioc 0 M.cbar :=
    ⟨M.cown_pos.trans (M.cown_lt_c.trans M.c_lt_cbar), le_rfl⟩
  have hq : M.qm ≤ M.qo := q_anti M hc hb (M.cown_lt_c.trans M.c_lt_cbar).le
  have hR : M.R M.qm ≤ M.R M.qo :=
    (R_mono M).monotoneOn (q_spec M hb).1 (q_spec M hc).1 hq
  unfold Params.piM Params.piO
  exact mul_le_mul_of_nonneg_left hR M.alpha_nonneg
end MSChain

open MSMargins

theorem solution (M : Model) :
    (∃ p ∈ Set.Ioi 0, IsMaxOn M.piN (Set.Ioi 0) p) ∧
    (∃ p ∈ Set.Ioi 0, IsMaxOn M.piS (Set.Ioi 0) p) ∧
    M.IS ≤ M.IN ∧
    (0 < M.IS → ∀ p ∈ Set.Ioi 0, IsMaxOn M.piS (Set.Ioi 0) p → M.usesPlatformS p) ∧
    (∀ p ∈ Set.Ioi 0, ∀ p' ∈ Set.Ioi 0,
      IsMaxOn M.piN (Set.Ioi 0) p → IsMaxOn M.piN (Set.Ioi 0) p' → p = p') ∧
    (∀ p ∈ Set.Ioi 0, ∀ p' ∈ Set.Ioi 0,
      IsMaxOn M.piS (Set.Ioi 0) p → M.usesPlatformS p →
      IsMaxOn M.piS (Set.Ioi 0) p' → M.usesPlatformS p' → p = p') ∧
    (∀ pS ∈ Set.Ioi 0, ∀ pN ∈ Set.Ioi 0,
      IsMaxOn M.piS (Set.Ioi 0) pS → M.usesPlatformS pS → IsMaxOn M.piN (Set.Ioi 0) pN →
      pS ≤ pN ∧ M.q pN ≤ M.q pS ∧ M.pi pS ≤ M.pi pN) := by
  obtain ⟨ps, ⟨hps, hcut⟩, -, -, -, -⟩ := MSCut.cutoff M
  have hcb : M.cbar ∈ Set.Ioc 0 M.cbar :=
    ⟨M.cown_pos.trans (M.cown_lt_c.trans M.c_lt_cbar), le_rfl⟩
  obtain ⟨⟨pN, hpN, hN⟩, ⟨pS, hpS, hS⟩, uN, uS, hIN, hIS⟩ := MSMargins.margins M hps hcut
  rw [sSup_eq M hpN hN] at hIN
  rw [sSup_eq M hpS hS] at hIS
  have hAnti := MSMargins.sol_ms_payoff_strictAnti M M.f
  have huse : ∀ p, 0 < p → (M.usesPlatformS p ↔ p ≤ ps) := by
    intro p hp
    constructor
    · rintro ⟨hpc, hge⟩
      have : M.sellerPayoff ps M.f ≤ M.sellerPayoff p M.f := hcut ▸ hge
      exact (hAnti.le_iff_ge hps ⟨hp, hpc⟩).mp this
    · intro hle
      have hpC : p ∈ Set.Ioc 0 M.cbar := ⟨hp, hle.trans hps.2⟩
      exact ⟨hpC.2, hcut ▸ hAnti.antitoneOn hpC hps hle⟩
  have hpiS : ∀ p, 0 < p → M.piS p = if p ≤ ps then M.pi p else M.piO :=
    fun p hp => piS_eq M hps hcut hp
  have hjump : M.piM < M.pi M.cbar := by
    have hq0 : 0 < M.q M.cbar := (MSChain.q_spec M hcb).1.1
    unfold Params.piM Params.pi Params.qm
    nlinarith [M.c_lt_cbar]
  have hNloc : ∀ p ∈ Set.Ioi 0, IsMaxOn M.piN (Set.Ioi 0) p → p ∈ Set.Ioc 0 M.cbar := by
    intro p hp h
    refine ⟨hp, ?_⟩
    by_contra hc
    push Not at hc
    have h1 : M.piN M.cbar ≤ M.piN p := h (show M.cbar ∈ Set.Ioi 0 from hcb.1)
    rw [Params.piN, Params.piN, if_neg (not_le.mpr hc), if_pos le_rfl] at h1
    linarith
  have hNmax : ∀ p ∈ Set.Ioc 0 M.cbar, IsMaxOn M.piN (Set.Ioi 0) p →
      IsMaxOn M.pi (Set.Ioc 0 M.cbar) p := by
    intro p hp h y hy
    have h1 : M.piN y ≤ M.piN p := h (show y ∈ Set.Ioi 0 from hy.1)
    rw [Params.piN, Params.piN, if_pos hy.2, if_pos hp.2] at h1
    exact h1
  have hpNmax : IsMaxOn M.piN (Set.Ioi 0) pN := by
    intro y hy
    show M.piN y ≤ M.piN pN
    rw [Params.piN, Params.piN, if_pos hpN.2]
    split_ifs with h
    · exact hN ⟨hy, h⟩
    · linarith [show M.pi M.cbar ≤ M.pi pN from hN hcb]
  have hSmax : ∀ p, 0 < p → p ≤ ps → IsMaxOn M.piS (Set.Ioi 0) p →
      IsMaxOn M.pi (Set.Ioc 0 ps) p := by
    intro p hp hle h y hy
    have h1 : M.piS y ≤ M.piS p := h (show y ∈ Set.Ioi 0 from hy.1)
    rw [hpiS p hp, hpiS y hy.1, if_pos hle, if_pos hy.2] at h1
    exact h1
  have hSexist : ∃ p ∈ Set.Ioi 0, IsMaxOn M.piS (Set.Ioi 0) p := by
    rcases le_total M.piO (M.pi pS) with h | h
    · refine ⟨pS, hpS.1, fun y hy => ?_⟩
      show M.piS y ≤ M.piS pS
      rw [hpiS y hy, hpiS pS hpS.1, if_pos hpS.2]
      split_ifs with h'
      · exact hS ⟨hy, h'⟩
      · exact h
    · have hp1 : (0 : ℝ) < ps + 1 := by linarith [hps.1]
      refine ⟨ps + 1, hp1, fun y hy => ?_⟩
      show M.piS y ≤ M.piS (ps + 1)
      rw [hpiS y hy, hpiS (ps + 1) hp1, if_neg (show ¬ (ps + 1 ≤ ps) by linarith)]
      split_ifs with h'
      · exact (hS ⟨hy, h'⟩).trans h
      · exact le_rfl
  refine ⟨⟨pN, hpN.1, hpNmax⟩, hSexist, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hIN, hIS]
    have h1 : M.pi pS ≤ M.pi pN := hN (Set.Ioc_subset_Ioc_right hps.2 hpS)
    have h2 := MSChain.piM_le_piO M
    exact max_le_max (by linarith) le_rfl
  · intro hIS0 p hp h
    rw [huse p hp]
    by_contra hc
    push Not at hc
    have h1 : M.piS pS ≤ M.piS p := h (show pS ∈ Set.Ioi 0 from hpS.1)
    rw [hpiS p hp, hpiS pS hpS.1, if_neg (not_le.mpr hc), if_pos hpS.2] at h1
    rw [hIS] at hIS0
    have h2 : 0 < M.pi pS - M.piO := by
      by_contra h2
      push Not at h2
      rw [max_eq_right h2] at hIS0
      exact lt_irrefl _ hIS0
    linarith
  · intro p hp p' hp' h h'
    exact uN p (hNloc p hp h) p' (hNloc p' hp' h')
      (hNmax p (hNloc p hp h) h) (hNmax p' (hNloc p' hp' h') h')
  · intro p hp p' hp' h hu h' hu'
    have hle := (huse p hp).mp hu
    have hle' := (huse p' hp').mp hu'
    exact uS p ⟨hp, hle⟩ p' ⟨hp', hle'⟩ (hSmax p hp hle h) (hSmax p' hp' hle' h')
  · intro qS hqS qN hqN h hu h'
    have hle := (huse qS hqS).mp hu
    have hSm := hSmax qS hqS hle h
    have hNl := hNloc qN hqN h'
    have hNm := hNmax qN hNl h'
    have hqSc : qS ∈ Set.Ioc 0 M.cbar := ⟨hqS, hle.trans hps.2⟩
    have hpi : M.pi qS ≤ M.pi qN := hNm hqSc
    have hord : qS ≤ qN := by
      by_contra hlt
      push Not at hlt
      have := max_unique M hps.2 ⟨hqS, hle⟩ ⟨hNl.1, hlt.le.trans hle⟩ hSm hpi
      linarith
    exact ⟨hord, MSChain.q_anti M hqSc hNl hord, hpi⟩
