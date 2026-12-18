-- Prove2me | solution 1 for HumanAIProd.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:23:14.971189+00:00
-- url     : https://prove2.me/submissions/a9a35f86-c264-400e-9939-91371cd86a70

import Definitions.hex_b5.hex_e4.Def_HumanAIProd_Model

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

open Set Finset

theorem stationary_succ (N : ℕ) (r : ℕ → ℝ) (μ : ℝ) {i : ℕ} (hi : 1 ≤ i) :
    stationary N r μ (i + 1) = stationary N r μ i * (r i / μ) := by
  rw [stationary_eq, stationary_eq, Finset.prod_Ico_succ_top hi]
  ring

theorem stationary_pos {N : ℕ} (hN : 1 ≤ N) {r : ℕ → ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hr : ∀ i, 0 < r i) (k : ℕ) : 0 < stationary N r μ k := by
  rw [stationary_eq]
  exact div_pos (Finset.prod_pos (fun i _ => div_pos (hr i) hμ))
    (lt_of_lt_of_le zero_lt_one (statDen_ge_one hN hμ (fun i => (hr i).le)))

theorem statDen_ge_one' {N : ℕ} (hN : 1 ≤ N) {r : ℕ → ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hr : ∀ i, 1 ≤ i → i < N → 0 ≤ r i) : 1 ≤ statDen N r μ := by
  unfold statDen
  rw [Finset.Icc_eq_cons_Ioc hN, Finset.sum_cons]
  simp only [Finset.Ico_self, Finset.prod_empty]
  have : 0 ≤ ∑ j ∈ Ioc 1 N, ∏ i ∈ Ico 1 j, r i / μ := by
    apply Finset.sum_nonneg
    intro j hj
    rw [Finset.mem_Ioc] at hj
    apply Finset.prod_nonneg
    intro i hi
    rw [Finset.mem_Ico] at hi
    exact div_nonneg (hr i hi.1 (by omega)) hμ.le
  linarith

theorem stationary_pos' {N : ℕ} (hN : 1 ≤ N) {r : ℕ → ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hr : ∀ i, 1 ≤ i → i < N → 0 < r i) {k : ℕ} (hk : k ≤ N) : 0 < stationary N r μ k := by
  rw [stationary_eq]
  apply div_pos
  · apply Finset.prod_pos
    intro i hi
    rw [Finset.mem_Ico] at hi
    exact div_pos (hr i hi.1 (by omega)) hμ
  · exact lt_of_lt_of_le zero_lt_one (statDen_ge_one' hN hμ (fun i h1 h2 => (hr i h1 h2).le))

/-- A distribution whose consecutive ratios `r_i/μ` are first `≥ 1` then `< 1` along an
antitone sequence of rates is unimodal. -/
theorem unimodal_of_antitone_rates {N : ℕ} (hN : 1 ≤ N) {r : ℕ → ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hr : ∀ i, 1 ≤ i → i < N → 0 < r i) (hanti : ∀ i j, 1 ≤ i → i ≤ j → j < N → r j ≤ r i) :
    IsUnimodal N (stationary N r μ) := by
  classical
  have hex : ∃ k, 1 ≤ k ∧ (N ≤ k ∨ r k < μ) := ⟨N, hN, Or.inl (le_refl N)⟩
  set k := Nat.find hex with hk
  have hkspec := Nat.find_spec hex
  have hkmin : ∀ m, m < k → ¬ (1 ≤ m ∧ (N ≤ m ∨ r m < μ)) := fun m hm => Nat.find_min hex hm
  have hkN : k ≤ N := Nat.find_min' hex ⟨hN, Or.inl (le_refl N)⟩
  refine ⟨k, Finset.mem_Icc.2 ⟨hkspec.1, hkN⟩, ?_, ?_⟩
  · intro i hi
    rw [Finset.mem_Ico] at hi
    have hni := hkmin i hi.2
    have hri : μ ≤ r i := by
      by_contra h; push Not at h
      exact hni ⟨hi.1, Or.inr h⟩
    rw [stationary_succ N r μ hi.1]
    have h0 := stationary_pos' hN hμ hr (k := i) (by omega)
    have : 1 ≤ r i / μ := by rw [le_div_iff₀ hμ]; linarith
    nlinarith
  · intro i hi
    rw [Finset.mem_Ico] at hi
    rcases hkspec.2 with h | h
    · omega
    have hri : r i < μ := lt_of_le_of_lt (hanti k i hkspec.1 hi.1 hi.2) h
    rw [stationary_succ N r μ (le_trans hkspec.1 hi.1)]
    have h0 := stationary_pos' hN hμ hr (k := i) (by omega)
    have : r i / μ ≤ 1 := by rw [div_le_iff₀ hμ]; linarith
    nlinarith

/-- Three states with ratios `< 1` then `> 1` give a multimodal distribution. -/
theorem multimodal_three {r : ℕ → ℝ} {μ : ℝ} (hμ : 0 < μ) (hr : ∀ i, 1 ≤ i → i < 3 → 0 < r i)
    (h1 : r 1 < μ) (h2 : μ < r 2) : IsMultimodal 3 (stationary 3 r μ) := by
  have p1 := stationary_pos' (by norm_num : 1 ≤ 3) hμ hr (k := 1) (by norm_num)
  have p2 := stationary_pos' (by norm_num : 1 ≤ 3) hμ hr (k := 2) (by norm_num)
  have e2 := stationary_succ 3 r μ (by norm_num : 1 ≤ 1)
  have e3 := stationary_succ 3 r μ (by norm_num : 1 ≤ 2)
  have q1 : r 1 / μ < 1 := by rw [div_lt_iff₀ hμ]; linarith
  have q2 : 1 < r 2 / μ := by rw [lt_div_iff₀ hμ]; linarith
  have d12 : stationary 3 r μ 2 < stationary 3 r μ 1 := by
    rw [show (2:ℕ) = 1 + 1 from rfl, e2]; nlinarith
  have d23 : stationary 3 r μ 2 < stationary 3 r μ 3 := by
    rw [show (3:ℕ) = 2 + 1 from rfl, e3]; nlinarith
  rintro ⟨k, hk, hup, hdown⟩
  rw [Finset.mem_Icc] at hk
  obtain ⟨hk1, hk3⟩ := hk
  interval_cases k
  · have := hdown 2 (by decide); linarith
  · have := hup 1 (by decide); linarith
  · have := hup 1 (by decide); linarith

end HumanAIProd

namespace HumanAIProd

open Set Filter Topology

/-- A continuous strictly quasi-concave function on `[L, R]` is strictly increasing up to its
maximizer and strictly decreasing after it. -/
theorem sqc_unimodal {f : ℝ → ℝ} {L R : ℝ} (hLR : L ≤ R) (hc : ContinuousOn f (Icc L R))
    (hq : ∀ x y z, L ≤ x → x < y → y < z → z ≤ R → min (f x) (f z) < f y) :
    ∃ τ ∈ Icc L R, (∀ x ∈ Icc L R, f x ≤ f τ) ∧ StrictMonoOn f (Icc L τ) ∧
      StrictAntiOn f (Icc τ R) := by
  obtain ⟨τ, hτ, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hLR) hc
  have hmax' : ∀ x ∈ Icc L R, f x ≤ f τ := fun x hx => hmax hx
  refine ⟨τ, hτ, hmax', ?_, ?_⟩
  · intro x hx y hy hxy
    have hxR : x ∈ Icc L R := ⟨hx.1, le_trans hx.2 hτ.2⟩
    have h1 := hmax' x hxR
    rcases eq_or_lt_of_le hy.2 with hyτ | hyτ
    · rw [hyτ]
      rcases eq_or_lt_of_le h1 with he | hl
      · exfalso
        have hxτ : x < τ := hyτ ▸ hxy
        have := hq x ((x + τ) / 2) τ hx.1 (by linarith) (by linarith) hτ.2
        rw [he, min_self] at this
        have := hmax' ((x + τ) / 2) ⟨by linarith [hx.1], by linarith [hτ.2]⟩
        linarith
      · exact hl
    · have := hq x y τ hx.1 hxy hyτ hτ.2
      rwa [min_eq_left h1] at this
  · intro x hx y hy hxy
    have hyR : y ∈ Icc L R := ⟨le_trans hτ.1 hy.1, hy.2⟩
    have h1 := hmax' y hyR
    rcases eq_or_lt_of_le hx.1 with hxτ | hxτ
    · rw [← hxτ]
      rcases eq_or_lt_of_le h1 with he | hl
      · exfalso
        have hτy : τ < y := hxτ ▸ hxy
        have := hq τ ((τ + y) / 2) y hτ.1 (by linarith) (by linarith) hy.2
        rw [he, min_self] at this
        have := hmax' ((τ + y) / 2) ⟨by linarith [hτ.1], by linarith [hy.2]⟩
        linarith
      · exact hl
    · have := hq τ x y hτ.1 hxτ hxy hy.2
      rwa [min_eq_right h1] at this

/-- Convexity of `1/λ` for a positive increasing concave `λ` (weak form). -/
theorem inv_lam_conv {lam : ℝ → ℝ} (hpos : ∀ e, 0 ≤ e → 0 < lam e)
    (hconc : ConcaveOn ℝ (Ici 0) lam) {vx vz θ : ℝ} (hvx : 0 ≤ vx) (hvz : 0 ≤ vz)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    1 / lam (θ * vx + (1 - θ) * vz) ≤ θ * (1 / lam vx) + (1 - θ) * (1 / lam vz) := by
  have hA := hpos vx hvx
  have hB := hpos vz hvz
  have hc := hconc.2 (mem_Ici.2 hvx) (mem_Ici.2 hvz) hθ0 (by linarith : 0 ≤ 1 - θ) (by ring)
  simp only [smul_eq_mul] at hc
  have hM : 0 < θ * lam vx + (1 - θ) * lam vz := by
    rcases eq_or_lt_of_le hθ0 with h | h
    · rw [← h]; simp; exact hB
    · have : 0 ≤ (1 - θ) * lam vz := mul_nonneg (by linarith) hB.le
      have := mul_pos h hA; linarith
  calc 1 / lam (θ * vx + (1 - θ) * vz) ≤ 1 / (θ * lam vx + (1 - θ) * lam vz) :=
        one_div_le_one_div_of_le hM hc
    _ ≤ θ * (1 / lam vx) + (1 - θ) * (1 / lam vz) := by
        rw [div_le_iff₀ hM]
        have key : (θ * (1 / lam vx) + (1 - θ) * (1 / lam vz)) * (θ * lam vx + (1 - θ) * lam vz) - 1
            = θ * (1 - θ) * (lam vx - lam vz) ^ 2 / (lam vx * lam vz) := by
          field_simp; ring
        have : 0 ≤ θ * (1 - θ) * (lam vx - lam vz) ^ 2 / (lam vx * lam vz) :=
          div_nonneg (mul_nonneg (mul_nonneg hθ0 (by linarith)) (sq_nonneg _))
            (mul_pos hA hB).le
        linarith

/-- Strict convexity of `1/λ` for a positive strictly increasing concave `λ`. -/
theorem inv_lam_conv_strict {lam : ℝ → ℝ} (hpos : ∀ e, 0 ≤ e → 0 < lam e)
    (hmono : StrictMonoOn lam (Ici 0))
    (hconc : ConcaveOn ℝ (Ici 0) lam) {vx vz θ : ℝ} (hvx : 0 ≤ vx) (hvz : 0 ≤ vz)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hne : vx ≠ vz) :
    1 / lam (θ * vx + (1 - θ) * vz) < θ * (1 / lam vx) + (1 - θ) * (1 / lam vz) := by
  have hA := hpos vx hvx
  have hB := hpos vz hvz
  have hAB : lam vx ≠ lam vz := fun h => hne (hmono.injOn (mem_Ici.2 hvx) (mem_Ici.2 hvz) h)
  have hc := hconc.2 (mem_Ici.2 hvx) (mem_Ici.2 hvz) hθ0.le (by linarith : 0 ≤ 1 - θ) (by ring)
  simp only [smul_eq_mul] at hc
  have hM : 0 < θ * lam vx + (1 - θ) * lam vz := by
    have : 0 ≤ (1 - θ) * lam vz := mul_nonneg (by linarith) hB.le
    have := mul_pos hθ0 hA; linarith
  calc 1 / lam (θ * vx + (1 - θ) * vz) ≤ 1 / (θ * lam vx + (1 - θ) * lam vz) :=
        one_div_le_one_div_of_le hM hc
    _ < θ * (1 / lam vx) + (1 - θ) * (1 / lam vz) := by
        rw [div_lt_iff₀ hM]
        have key : (θ * (1 / lam vx) + (1 - θ) * (1 / lam vz)) * (θ * lam vx + (1 - θ) * lam vz) - 1
            = θ * (1 - θ) * (lam vx - lam vz) ^ 2 / (lam vx * lam vz) := by
          field_simp; ring
        have : 0 < θ * (1 - θ) * (lam vx - lam vz) ^ 2 / (lam vx * lam vz) :=
          div_pos (mul_pos (mul_pos hθ0 (by linarith)) (by
            have : lam vx - lam vz ≠ 0 := sub_ne_zero.2 hAB
            positivity)) (mul_pos hA hB)
        linarith

/-- Products of nonnegative, similarly ordered, convex (at a fixed triple) functions. -/
theorem prod_conv3 {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ → ℝ) {x y z θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hy : ∀ i ∈ s, 0 ≤ f i y) (hx : ∀ i ∈ s, 0 ≤ f i x) (hxz : ∀ i ∈ s, f i x ≤ f i z)
    (hconv : ∀ i ∈ s, f i y ≤ θ * f i x + (1 - θ) * f i z) :
    0 ≤ ∏ i ∈ s, f i y ∧ 0 ≤ ∏ i ∈ s, f i x ∧ ∏ i ∈ s, f i x ≤ ∏ i ∈ s, f i z ∧
      ∏ i ∈ s, f i y ≤ θ * ∏ i ∈ s, f i x + (1 - θ) * ∏ i ∈ s, f i z := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    obtain ⟨i1, i2, i3, i4⟩ := ih (fun i hi => hy i (Finset.mem_insert_of_mem hi))
      (fun i hi => hx i (Finset.mem_insert_of_mem hi)) (fun i hi => hxz i (Finset.mem_insert_of_mem hi))
      (fun i hi => hconv i (Finset.mem_insert_of_mem hi))
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.prod_insert hj]
    have j1 := hy j (Finset.mem_insert_self j s)
    have j2 := hx j (Finset.mem_insert_self j s)
    have j3 := hxz j (Finset.mem_insert_self j s)
    have j4 := hconv j (Finset.mem_insert_self j s)
    set F := f j y; set Fx := f j x; set Fz := f j z
    set G := ∏ i ∈ s, f i y; set Gx := ∏ i ∈ s, f i x; set Gz := ∏ i ∈ s, f i z
    refine ⟨mul_nonneg j1 i1, mul_nonneg j2 i2, mul_le_mul j3 i3 i2 (le_trans j2 j3), ?_⟩
    have h1 : F * G ≤ (θ * Fx + (1 - θ) * Fz) * (θ * Gx + (1 - θ) * Gz) :=
      mul_le_mul j4 i4 i1 (le_trans j1 j4)
    have h2 : 0 ≤ θ * (1 - θ) * ((Fz - Fx) * (Gz - Gx)) :=
      mul_nonneg (mul_nonneg hθ0 (by linarith)) (mul_nonneg (by linarith) (by linarith))
    nlinarith

/-- Log-derivative of a finite product. -/
theorem hasDerivAt_prod_log {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ → ℝ)
    (f' : ι → ℝ) {t : ℝ} (hd : ∀ i ∈ s, HasDerivAt (f i) (f' i) t) (hne : ∀ i ∈ s, f i t ≠ 0) :
    HasDerivAt (fun x => ∏ i ∈ s, f i x) ((∏ i ∈ s, f i t) * ∑ i ∈ s, f' i / f i t) t := by
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const t (1 : ℝ)
  | insert j s hj ih =>
    have ih' := ih (fun i hi => hd i (Finset.mem_insert_of_mem hi))
      (fun i hi => hne i (Finset.mem_insert_of_mem hi))
    have hj' := hd j (Finset.mem_insert_self j s)
    have hjne := hne j (Finset.mem_insert_self j s)
    have h := hj'.fun_mul ih'
    simp only [Finset.prod_insert hj, Finset.sum_insert hj]
    refine h.congr_deriv ?_
    field_simp

theorem ev_left_gt {F : ℝ → ℝ} {d t0 : ℝ} (h : HasDerivAt F d t0) (hd : d < 0) :
    ∀ᶠ t in 𝓝[<] t0, F t0 < F t := by
  have h1 := h.hasDerivWithinAt (s := Iio t0)
  rw [hasDerivWithinAt_iff_tendsto_slope] at h1
  have hs : Iio t0 \ {t0} = Iio t0 := by
    ext y; simp only [Set.mem_sdiff, mem_Iio, mem_singleton_iff]
    exact ⟨fun h => h.1, fun h => ⟨h, ne_of_lt h⟩⟩
  rw [hs] at h1
  filter_upwards [h1.eventually (Iio_mem_nhds hd), self_mem_nhdsWithin] with t ht htl
  simp only [mem_Iio] at ht htl
  rw [slope_def_field] at ht
  have : t - t0 < 0 := by linarith
  have := (div_neg_iff.1 ht)
  rcases this with ⟨_, h2⟩ | ⟨h2, _⟩
  · linarith
  · linarith

theorem ev_left_lt {F : ℝ → ℝ} {d t0 : ℝ} (h : HasDerivAt F d t0) (hd : 0 < d) :
    ∀ᶠ t in 𝓝[<] t0, F t < F t0 := by
  have h' : HasDerivAt (fun t => -F t) (-d) t0 := h.neg
  filter_upwards [ev_left_gt h' (by linarith)] with t ht
  linarith

theorem ev_right_gt {F : ℝ → ℝ} {d t0 : ℝ} (h : HasDerivAt F d t0) (hd : 0 < d) :
    ∀ᶠ t in 𝓝[>] t0, F t0 < F t := by
  have h1 := h.hasDerivWithinAt (s := Ioi t0)
  rw [hasDerivWithinAt_iff_tendsto_slope] at h1
  have hs : Ioi t0 \ {t0} = Ioi t0 := by
    ext y; simp only [Set.mem_sdiff, mem_Ioi, mem_singleton_iff]
    exact ⟨fun h => h.1, fun h => ⟨h, ne_of_gt h⟩⟩
  rw [hs] at h1
  filter_upwards [h1.eventually (Ioi_mem_nhds hd), self_mem_nhdsWithin] with t ht htl
  simp only [mem_Ioi] at ht htl
  rw [slope_def_field] at ht
  have : 0 < t - t0 := by linarith
  have := (div_pos_iff.1 ht)
  rcases this with ⟨h2, _⟩ | ⟨h2, _⟩
  · linarith
  · linarith

/-- Sign persistence near `0`. -/
theorem small_pos {X : ℝ → ℝ} (hX : ContinuousAt X 0) (h0 : 0 < X 0) :
    ∃ δ > 0, ∀ u, 0 < u → u < δ → 0 < X u := by
  have hev : ∀ᶠ u in 𝓝 0, 0 < X u := hX.eventually (lt_mem_nhds h0)
  obtain ⟨δ, hδ, H⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨δ, hδ, fun u hu hud => H ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos hu]; exact hud

end HumanAIProd

namespace HumanAIProd

open Set Filter Topology

/-- `A_{k,m}(t) = ∏_{i=k}^m 1/λ(x⋆ − (B_i + C_i t))`. -/
noncomputable def Ak (lam : ℝ → ℝ) (xs : ℝ) (B C : ℕ → ℝ) (m k : ℕ) (t : ℝ) : ℝ :=
  ∏ i ∈ Finset.Ico k (m + 1), 1 / lam (xs - (B i + C i * t))

noncomputable def Zc (lam : ℝ → ℝ) (N m : ℕ) (u : ℝ) : ℝ :=
  ∑ k ∈ Finset.Ico (m + 1) (N + 1), (lam 0 * u) ^ (k - m - 1)

/-- Scaled denominator `∑_{k ≤ m} u^{k-1} A_k(t) + u^m ∑_{k>m} (λ(0)u)^{k-m-1}`. -/
noncomputable def Dh (lam : ℝ → ℝ) (xs : ℝ) (B C : ℕ → ℝ) (N m : ℕ) (u t : ℝ) : ℝ :=
  ∑ k ∈ Finset.Ico 1 (m + 1), u ^ (k - 1) * Ak lam xs B C m k t + u ^ m * Zc lam N m u

/-- Scaled numerator `∑_{k>m} (λ(0)u)^{k-m-1} (p(B_k + C_k t) − p(x⋆))`. -/
noncomputable def Qh (p lam : ℝ → ℝ) (xs : ℝ) (B C : ℕ → ℝ) (N m : ℕ) (u t : ℝ) : ℝ :=
  ∑ k ∈ Finset.Ico (m + 1) (N + 1), (lam 0 * u) ^ (k - m - 1) * (p (B k + C k * t) - p xs)

theorem effort1_eq {p : ℝ → ℝ} {γ : ℝ} (hp : IsProductionFn p γ) {h : ℝ → ℝ → ℝ} {x a : ℝ}
    (hH : 0 ≤ h x a) : effort1 p h γ x a = max (xstar p γ - h x a) 0 := by
  unfold effort1; exact hap_effort_basic hp hH

theorem Zc_nonneg {lam : ℝ → ℝ} (hl : 0 < lam 0) {N m : ℕ} {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ Zc lam N m u :=
  Finset.sum_nonneg (fun k _ => pow_nonneg (mul_nonneg hl.le hu) _)

/-- Closed form of the steady-state productivity on the closure of `I_m`. -/
theorem closed_form {p : ℝ → ℝ} {h : ℝ → ℝ → ℝ} {γ : ℝ} {lam : ℝ → ℝ} {μ : ℝ} {N : ℕ}
    {s : ℕ → ℝ} {B C : ℕ → ℝ} {m : ℕ} {a T : ℝ}
    (hp : IsProductionFn p γ) (hh : IsInteraction h) (hlam : IsTransition lam) (hμ : 0 < μ)
    (hS : IsSkillSet N s) (hm1 : 1 ≤ m) (hmN : m < N) (ha : 0 ≤ a)
    (hrep : ∀ i, h (s i) a = B i + C i * T)
    (hlo : h (s m) a ≤ xstar p γ) (hhi : xstar p γ ≤ h (s (m + 1)) a) :
    prodSS p h γ lam μ N s a = p (xstar p γ) + (1 / μ) ^ m *
      (Qh p lam (xstar p γ) B C N m (1 / μ) T / Dh lam (xstar p γ) B C N m (1 / μ) T) := by
  set xs := xstar p γ with hxs
  set u := 1 / μ with hu_def
  have hu : 0 < u := by positivity
  have hsn : ∀ i, 1 ≤ i → i ≤ N → 0 ≤ s i := fun i hi hiN => hap_skill_nonneg hS hi hiN
  have hmono : ∀ i j, 1 ≤ i → i ≤ j → j ≤ N → h (s i) a ≤ h (s j) a := fun i j hi hij hj =>
    (hh.mono_s a ha).monotoneOn (mem_Ici.2 (hsn i hi (le_trans hij hj))) (mem_Ici.2 (hsn j (le_trans hi hij) hj))
      (hap_skill_mono hS hi hij hj)
  have heff : ∀ i, 1 ≤ i → i ≤ N → effort1 p h γ (s i) a = max (xs - h (s i) a) 0 :=
    fun i hi hiN => effort1_eq hp (hh.nonneg _ _ (hsn i hi hiN) ha)
  have hlo' : ∀ i, 1 ≤ i → i ≤ m → effort1 p h γ (s i) a = xs - h (s i) a := by
    intro i hi him
    rw [heff i hi (by omega)]
    exact max_eq_left (by linarith [hmono i m hi him (by omega)])
  have hhi' : ∀ i, m + 1 ≤ i → i ≤ N → effort1 p h γ (s i) a = 0 := by
    intro i hi hiN
    rw [heff i (by omega) hiN]
    exact max_eq_right (by linarith [hmono (m + 1) i (by omega) hi hiN])
  set r : ℕ → ℝ := fun i => lam (effort1 p h γ (s i) a) with hr_def
  have hr0 : ∀ i, 0 < r i := fun i => hlam.pos _ (hap_lm_nonneg _)
  have hrlo : ∀ i, 1 ≤ i → i ≤ m → r i = lam (xs - (B i + C i * T)) := by
    intro i hi him; simp only [hr_def]; rw [hlo' i hi him, hrep]
  have hrhi : ∀ i, m + 1 ≤ i → i ≤ N → r i = lam 0 := by
    intro i hi hiN; simp only [hr_def]; rw [hhi' i hi hiN]
  set π : ℕ → ℝ := fun k => ∏ i ∈ Finset.Ico 1 k, r i / μ with hπ_def
  have hπpos : ∀ k, 0 < π k := fun k => Finset.prod_pos (fun i _ => div_pos (hr0 i) hμ)
  set M := π (m + 1) with hM
  have hMpos : 0 < M := hπpos _
  have hrdiv : ∀ i, r i / μ = r i * u := fun i => by rw [hu_def]; ring
  -- (a) lower states
  have hA : ∀ k ∈ Finset.Ico 1 (m + 1), π k * u ^ m = M * (u ^ (k - 1) * Ak lam xs B C m k T) := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    have hsplit : M = π k * ∏ i ∈ Finset.Ico k (m + 1), r i / μ := by
      simp only [hM, hπ_def]
      rw [Finset.prod_Ico_consecutive _ hk.1 (by omega)]
    have hprod : ∏ i ∈ Finset.Ico k (m + 1), r i / μ =
        (∏ i ∈ Finset.Ico k (m + 1), r i) * u ^ (m + 1 - k) := by
      simp only [hrdiv]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Ico]
    have hAk : Ak lam xs B C m k T = 1 / ∏ i ∈ Finset.Ico k (m + 1), r i := by
      unfold Ak
      rw [one_div, ← Finset.prod_inv_distrib]
      apply Finset.prod_congr rfl
      intro i hi
      rw [Finset.mem_Ico] at hi
      rw [hrlo i (by omega) (by omega), one_div]
    have hPpos : 0 < ∏ i ∈ Finset.Ico k (m + 1), r i := Finset.prod_pos (fun i _ => hr0 i)
    rw [hsplit, hprod, hAk]
    have hpow : u ^ (m + 1 - k) * u ^ (k - 1) = u ^ m := by
      rw [← pow_add]; congr 1; omega
    field_simp
    rw [← hpow]; ring
  -- (b) upper states
  have hB : ∀ k ∈ Finset.Ico (m + 1) (N + 1), π k = M * (lam 0 * u) ^ (k - m - 1) := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    simp only [hM, hπ_def]
    rw [← Finset.prod_Ico_consecutive _ (by omega : 1 ≤ m + 1) hk.1]
    congr 1
    rw [show k - m - 1 = (Finset.Ico (m + 1) k).card by rw [Nat.card_Ico]; omega, ← Finset.prod_const]
    apply Finset.prod_congr rfl
    intro i hi
    rw [Finset.mem_Ico] at hi
    rw [hrdiv, hrhi i hi.1 (by omega)]
  have hIcc : Finset.Icc 1 N = Finset.Ico 1 (N + 1) := (Finset.Ico_add_one_right_eq_Icc 1 N).symm
  have hsplit : ∀ f : ℕ → ℝ, ∑ k ∈ Finset.Icc 1 N, f k =
      ∑ k ∈ Finset.Ico 1 (m + 1), f k + ∑ k ∈ Finset.Ico (m + 1) (N + 1), f k := by
    intro f
    rw [hIcc, Finset.sum_Ico_consecutive _ (by omega) (by omega)]
  set Den := ∑ k ∈ Finset.Icc 1 N, π k with hDen
  have hDenpos : 0 < Den := by
    rw [hDen, hsplit]
    have h1 : 0 < ∑ k ∈ Finset.Ico 1 (m + 1), π k :=
      Finset.sum_pos (fun k _ => hπpos k) ⟨1, by rw [Finset.mem_Ico]; omega⟩
    have h2 : 0 ≤ ∑ k ∈ Finset.Ico (m + 1) (N + 1), π k :=
      Finset.sum_nonneg (fun k _ => (hπpos k).le)
    linarith
  have hden : Den * u ^ m = M * Dh lam xs B C N m u T := by
    rw [hDen, Finset.sum_mul, hsplit]
    unfold Dh Zc
    rw [mul_add, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl hA
    · rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k hk; rw [hB k hk]; ring
  -- pstar values
  have hps : ∀ k ∈ Finset.Icc 1 N, pstar1 p h γ (s k) a - p xs =
      if k ≤ m then 0 else p (B k + C k * T) - p xs := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    unfold pstar1
    split_ifs with hkm
    · rw [hlo' k hk.1 hkm]; simp
    · rw [hhi' k (by omega) hk.2, zero_add, hrep]
  have hnum : ∑ k ∈ Finset.Icc 1 N, π k * (pstar1 p h γ (s k) a - p xs) =
      M * Qh p lam xs B C N m u T := by
    rw [Finset.sum_congr rfl (fun k hk => by rw [hps k hk]), hsplit]
    have h1 : ∑ k ∈ Finset.Ico 1 (m + 1), π k * (if k ≤ m then 0 else p (B k + C k * T) - p xs) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      rw [Finset.mem_Ico] at hk
      rw [if_pos (by omega), mul_zero]
    rw [h1, zero_add]
    unfold Qh
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [hB k hk]
    have : ¬ k ≤ m := by rw [Finset.mem_Ico] at hk; omega
    rw [if_neg this]; ring
  unfold prodSS piSS stationary
  have hgoal : ∑ k ∈ Finset.Icc 1 N, (∏ i ∈ Finset.Ico 1 k, lam (effort1 p h γ (s i) a) / μ) /
      (∑ j ∈ Finset.Icc 1 N, ∏ i ∈ Finset.Ico 1 j, lam (effort1 p h γ (s i) a) / μ) *
        pstar1 p h γ (s k) a =
      p xs + (∑ k ∈ Finset.Icc 1 N, π k * (pstar1 p h γ (s k) a - p xs)) / Den := by
    have e1 : ∑ k ∈ Finset.Icc 1 N, π k * (pstar1 p h γ (s k) a - p xs) =
        ∑ k ∈ Finset.Icc 1 N, π k * pstar1 p h γ (s k) a - p xs * Den := by
      rw [hDen, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro k _; ring
    rw [e1]
    have e2 : ∑ k ∈ Finset.Icc 1 N, (∏ i ∈ Finset.Ico 1 k, lam (effort1 p h γ (s i) a) / μ) /
        (∑ j ∈ Finset.Icc 1 N, ∏ i ∈ Finset.Ico 1 j, lam (effort1 p h γ (s i) a) / μ) *
          pstar1 p h γ (s k) a = (∑ k ∈ Finset.Icc 1 N, π k * pstar1 p h γ (s k) a) / Den := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl; intro k _
      simp only [hπ_def, hDen, hr_def]; ring
    rw [e2]
    field_simp
    ring
  rw [hgoal, hnum]
  have hDhpos : 0 < Dh lam xs B C N m u T := by
    have := mul_pos hDenpos (pow_pos hu m); rw [hden] at this
    exact pos_of_mul_pos_right this hMpos.le
  have hDh : Dh lam xs B C N m u T = Den * u ^ m / M := by
    rw [hden]; field_simp
  rw [hDh]
  field_simp

end HumanAIProd

namespace HumanAIProd

open Set Filter Topology

section prodfacts

variable {p : ℝ → ℝ} {γ : ℝ}

theorem deriv_p_xstar (hp : IsProductionFn p γ) (hx : 0 < xstar p γ) :
    deriv p (xstar p γ) = γ := by
  have hmax := (hap_xstar_spec hp).1
  have hloc : IsLocalMax (fun x => p x - γ * x) (xstar p γ) := by
    filter_upwards [Ici_mem_nhds hx] with y hy
    exact hmax.2 y hy
  have hd : HasDerivAt (fun x => p x - γ * x) (deriv p (xstar p γ) - γ * 1) (xstar p γ) :=
    (hp.diff _).hasDerivAt.sub ((hasDerivAt_id _).const_mul γ)
  have := hloc.hasDerivAt_eq_zero hd
  linarith

theorem p_gt_xstar (hp : IsProductionFn p γ) (hγ : 0 < γ) (hx : 0 < xstar p γ) {x : ℝ}
    (hxx : xstar p γ < x) : p (xstar p γ) < p x := by
  have hd : HasDerivAt p γ (xstar p γ) := by
    have := (hp.diff (xstar p γ)).hasDerivAt; rwa [deriv_p_xstar hp hx] at this
  obtain ⟨t, ht1, ht2⟩ := ((ev_right_gt hd hγ).and (Ioo_mem_nhdsGT hxx)).exists
  exact lt_of_lt_of_le ht1 (hp.mono (mem_Ici.2 (by linarith [ht2.1])) (mem_Ici.2 (by linarith [ht2.1, ht2.2]))
    ht2.2.le)

theorem deriv_nonneg_of_monotoneOn {f : ℝ → ℝ} (hf : MonotoneOn f (Ici 0)) (hd : Differentiable ℝ f)
    {x : ℝ} (hx : 0 ≤ x) : 0 ≤ deriv f x := by
  by_contra h
  push Not at h
  have h' : HasDerivAt (fun t => -f t) (-deriv f x) x := (hd x).hasDerivAt.neg
  obtain ⟨t, ht1, ht2⟩ := ((ev_right_gt h' (by linarith)).and (self_mem_nhdsWithin)).exists
  have ht2' : x < t := ht2
  have := hf (mem_Ici.2 hx) (mem_Ici.2 (by linarith)) ht2'.le
  linarith

end prodfacts

section tanalysis

variable {p lam : ℝ → ℝ} {γ xs : ℝ} {B C : ℕ → ℝ} {N m : ℕ}
variable (hp : IsProductionFn p γ) (hlam : IsTransition lam) (hm1 : 1 ≤ m) (hmN : m < N)
  (hB : ∀ i, 1 ≤ i → i ≤ N → 0 ≤ B i) (hC : ∀ i, 1 ≤ i → i ≤ N → 0 < C i)
  (hBm : ∀ i j, 1 ≤ i → i ≤ j → j ≤ N → B i ≤ B j) (hCm : ∀ i j, 1 ≤ i → i ≤ j → j ≤ N → C i ≤ C j)

/-- The effort argument `x⋆ − (B_i + C_i t)` is nonnegative for `i ≤ m` and `0 ≤ t ≤ tR`. -/
theorem arg_nonneg {tR t : ℝ} (hBC : ∀ i j, 1 ≤ i → i ≤ j → j ≤ N → B i ≤ B j ∧ C i ≤ C j)
    (hCnn : ∀ i, 1 ≤ i → i ≤ N → 0 ≤ C i) (hmN : m < N)
    (hR : B m + C m * tR ≤ xs) {i : ℕ} (hi : 1 ≤ i) (him : i ≤ m) (ht0 : 0 ≤ t) (htR : t ≤ tR) :
    0 ≤ xs - (B i + C i * t) := by
  obtain ⟨h1, h2⟩ := hBC i m hi him (by omega)
  have h3 : C i * t ≤ C m * t := mul_le_mul_of_nonneg_right h2 ht0
  have h4 : C m * t ≤ C m * tR := mul_le_mul_of_nonneg_left htR (hCnn m (by omega) (by omega))
  linarith

include hlam in
/-- Factor facts at a triple. -/
theorem fac_triple {i : ℕ} {x z θ : ℝ} (hCi : 0 ≤ C i) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hxz : x ≤ z)
    (hvz : 0 ≤ xs - (B i + C i * z)) :
    let f := fun t => 1 / lam (xs - (B i + C i * t))
    0 ≤ f (θ * x + (1 - θ) * z) ∧ 0 ≤ f x ∧ f x ≤ f z ∧
      f (θ * x + (1 - θ) * z) ≤ θ * f x + (1 - θ) * f z := by
  intro f
  have hvx : 0 ≤ xs - (B i + C i * x) := by nlinarith
  have hvy : 0 ≤ xs - (B i + C i * (θ * x + (1 - θ) * z)) := by nlinarith
  have hy : xs - (B i + C i * (θ * x + (1 - θ) * z)) =
      θ * (xs - (B i + C i * x)) + (1 - θ) * (xs - (B i + C i * z)) := by ring
  refine ⟨(one_div_pos.2 (hlam.pos _ hvy)).le, (one_div_pos.2 (hlam.pos _ hvx)).le, ?_, ?_⟩
  · apply one_div_le_one_div_of_le (hlam.pos _ hvz)
    exact hlam.mono.monotoneOn (mem_Ici.2 hvz) (mem_Ici.2 hvx) (by nlinarith)
  · show 1 / lam (xs - (B i + C i * (θ * x + (1 - θ) * z))) ≤
      θ * (1 / lam (xs - (B i + C i * x))) + (1 - θ) * (1 / lam (xs - (B i + C i * z)))
    rw [hy]
    exact inv_lam_conv hlam.pos hlam.concave hvx hvz hθ0 hθ1

end tanalysis

section tcore

variable {p lam : ℝ → ℝ} {γ xs : ℝ} {B C : ℕ → ℝ} {N m : ℕ} {tR : ℝ}
variable (hlam : IsTransition lam) (hm1 : 1 ≤ m) (hmN : m < N)
  (hBC : ∀ i j, 1 ≤ i → i ≤ j → j ≤ N → B i ≤ B j ∧ C i ≤ C j)
  (hBnn : ∀ i, 1 ≤ i → i ≤ N → 0 ≤ B i) (hCpos : ∀ i, 1 ≤ i → i ≤ N → 0 < C i)
  (hR : B m + C m * tR ≤ xs)

include hlam hmN hBC hCpos hR in
theorem Ak_triple {k : ℕ} (hk : 1 ≤ k) {x z θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hx0 : 0 ≤ x)
    (hxz : x ≤ z) (hzR : z ≤ tR) :
    0 ≤ Ak lam xs B C m k (θ * x + (1 - θ) * z) ∧ 0 ≤ Ak lam xs B C m k x ∧
      Ak lam xs B C m k x ≤ Ak lam xs B C m k z ∧
      Ak lam xs B C m k (θ * x + (1 - θ) * z) ≤
        θ * Ak lam xs B C m k x + (1 - θ) * Ak lam xs B C m k z := by
  unfold Ak
  have hCnn : ∀ i, 1 ≤ i → i ≤ N → 0 ≤ C i := fun i h1 h2 => (hCpos i h1 h2).le
  have hfac : ∀ i ∈ Finset.Ico k (m + 1), _ := fun i hi => by
    rw [Finset.mem_Ico] at hi
    exact fac_triple (lam := lam) (xs := xs) (B := B) (C := C) hlam (hCnn i (by omega) (by omega))
      hθ0 hθ1 hxz (arg_nonneg hBC hCnn hmN hR (by omega) (by omega) (by linarith) hzR)
  exact prod_conv3 (Finset.Ico k (m + 1)) (fun i t => 1 / lam (xs - (B i + C i * t))) hθ0 hθ1
    (fun i hi => (hfac i hi).1) (fun i hi => (hfac i hi).2.1) (fun i hi => (hfac i hi).2.2.1)
    (fun i hi => (hfac i hi).2.2.2)

include hlam hmN hBC hCpos hR in
theorem Ak_pos {k : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht0 : 0 ≤ t) (htR : t ≤ tR) :
    0 < Ak lam xs B C m k t := by
  unfold Ak
  apply Finset.prod_pos
  intro i hi
  rw [Finset.mem_Ico] at hi
  exact one_div_pos.2 (hlam.pos _ (arg_nonneg hBC (fun i h1 h2 => (hCpos i h1 h2).le) hmN hR
    (by omega) (by omega) ht0 htR))

include hlam hm1 hmN hBC hCpos hR in
theorem Dh_pos {u t : ℝ} (hu : 0 < u) (ht0 : 0 ≤ t) (htR : t ≤ tR) :
    0 < Dh lam xs B C N m u t := by
  unfold Dh
  have h1 : 0 < ∑ k ∈ Finset.Ico 1 (m + 1), u ^ (k - 1) * Ak lam xs B C m k t := by
    apply Finset.sum_pos
    · intro k hk
      rw [Finset.mem_Ico] at hk
      exact mul_pos (pow_pos hu _) (Ak_pos hlam hmN hBC hCpos hR hk.1 ht0 htR)
    · exact ⟨1, by rw [Finset.mem_Ico]; omega⟩
  have h2 : 0 ≤ u ^ m * Zc lam N m u := mul_nonneg (pow_nonneg hu.le _) (Zc_nonneg (hlam.pos 0 le_rfl) hu.le)
  linarith

include hlam hm1 hmN hBC hCpos hR in
theorem Dh_strict {u x z θ : ℝ} (hu : 0 < u) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hx0 : 0 ≤ x)
    (hxz : x < z) (hzR : z ≤ tR) :
    Dh lam xs B C N m u (θ * x + (1 - θ) * z) <
      θ * Dh lam xs B C N m u x + (1 - θ) * Dh lam xs B C N m u z := by
  unfold Dh
  have hle : ∀ k ∈ Finset.Ico 1 (m + 1), u ^ (k - 1) * Ak lam xs B C m k (θ * x + (1 - θ) * z) ≤
      θ * (u ^ (k - 1) * Ak lam xs B C m k x) + (1 - θ) * (u ^ (k - 1) * Ak lam xs B C m k z) := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    have := (Ak_triple hlam hmN hBC hCpos hR hk.1 hθ0.le hθ1.le hx0 hxz.le hzR).2.2.2
    have hu' := pow_nonneg hu.le (k - 1)
    nlinarith
  have hlt : u ^ (m - 1) * Ak lam xs B C m m (θ * x + (1 - θ) * z) <
      θ * (u ^ (m - 1) * Ak lam xs B C m m x) + (1 - θ) * (u ^ (m - 1) * Ak lam xs B C m m z) := by
    have hAm : ∀ t, Ak lam xs B C m m t = 1 / lam (xs - (B m + C m * t)) := by
      intro t; unfold Ak; rw [Nat.Ico_succ_singleton, Finset.prod_singleton]
    rw [hAm, hAm, hAm]
    have hCnn : ∀ i, 1 ≤ i → i ≤ N → 0 ≤ C i := fun i h1 h2 => (hCpos i h1 h2).le
    have hvz := arg_nonneg hBC hCnn hmN hR hm1 le_rfl (by linarith) hzR
    have hvx := arg_nonneg hBC hCnn hmN hR hm1 le_rfl hx0 (by linarith)
    have hy : xs - (B m + C m * (θ * x + (1 - θ) * z)) =
        θ * (xs - (B m + C m * x)) + (1 - θ) * (xs - (B m + C m * z)) := by ring
    have hne : xs - (B m + C m * x) ≠ xs - (B m + C m * z) := by
      have := hCpos m hm1 hmN.le
      intro h
      have : C m * (z - x) = 0 := by linarith
      rcases mul_eq_zero.1 this with h1 | h1 <;> [linarith; linarith]
    rw [hy]
    have := inv_lam_conv_strict hlam.pos hlam.mono hlam.concave hvx hvz hθ0 hθ1 hne
    have hu' := pow_pos hu (m - 1)
    nlinarith
  have hsum := Finset.sum_lt_sum hle ⟨m, by rw [Finset.mem_Ico]; omega, hlt⟩
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  linarith

end tcore

section qcore

variable {p lam : ℝ → ℝ} {γ : ℝ} {B C : ℕ → ℝ} {N m : ℕ}
variable (hp : IsProductionFn p γ) (hlam : IsTransition lam) (hmN : m < N)
  (hBC : ∀ i j, 1 ≤ i → i ≤ j → j ≤ N → B i ≤ B j ∧ C i ≤ C j)
  (hBnn : ∀ i, 1 ≤ i → i ≤ N → 0 ≤ B i) (hCpos : ∀ i, 1 ≤ i → i ≤ N → 0 < C i)

include hp hlam hBnn hCpos in
theorem Qh_conc {xs u x z θ : ℝ} (hu : 0 ≤ u) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hx0 : 0 ≤ x) (hz0 : 0 ≤ z) :
    θ * Qh p lam xs B C N m u x + (1 - θ) * Qh p lam xs B C N m u z ≤
      Qh p lam xs B C N m u (θ * x + (1 - θ) * z) := by
  unfold Qh
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro k hk
  rw [Finset.mem_Ico] at hk
  have hc : 0 ≤ (lam 0 * u) ^ (k - m - 1) := pow_nonneg (mul_nonneg (hlam.pos 0 le_rfl).le hu) _
  have hBk := hBnn k (by omega) (by omega)
  have hCk := (hCpos k (by omega) (by omega)).le
  have hX : 0 ≤ B k + C k * x := by positivity
  have hZ : 0 ≤ B k + C k * z := by positivity
  have hconc := hp.concave.2 (mem_Ici.2 hX) (mem_Ici.2 hZ) hθ0 (by linarith : 0 ≤ 1 - θ) (by ring)
  simp only [smul_eq_mul] at hconc
  have hy : θ * (B k + C k * x) + (1 - θ) * (B k + C k * z) = B k + C k * (θ * x + (1 - θ) * z) := by
    ring
  rw [hy] at hconc
  nlinarith

include hp hlam hmN hBC hBnn hCpos in
theorem Qh_nonneg {u tL t : ℝ} (hu : 0 ≤ u) (htL0 : 0 ≤ tL) (htL : tL ≤ t)
    (hL : xstar p γ ≤ B (m + 1) + C (m + 1) * tL) :
    0 ≤ Qh p lam (xstar p γ) B C N m u t := by
  unfold Qh
  apply Finset.sum_nonneg
  intro k hk
  rw [Finset.mem_Ico] at hk
  have hc : 0 ≤ (lam 0 * u) ^ (k - m - 1) := pow_nonneg (mul_nonneg (hlam.pos 0 le_rfl).le hu) _
  apply mul_nonneg hc
  obtain ⟨h1, h2⟩ := hBC (m + 1) k (by omega) hk.1 (by omega)
  have hC1 := (hCpos (m + 1) (by omega) (by omega)).le
  have h3 : C (m + 1) * tL ≤ C (m + 1) * t := mul_le_mul_of_nonneg_left htL hC1
  have h4 : C (m + 1) * t ≤ C k * t := mul_le_mul_of_nonneg_right h2 (by linarith)
  have hx0 := hap_xstar_nonneg hp
  have := hp.mono (mem_Ici.2 hx0) (mem_Ici.2 (by linarith)) (by linarith :
    xstar p γ ≤ B k + C k * t)
  linarith

include hp hlam hmN hBC hBnn hCpos in
theorem Qh_pos (hγ : 0 < γ) (hx : 0 < xstar p γ) {u tL t : ℝ} (hu : 0 ≤ u) (htL0 : 0 ≤ tL)
    (htL : tL < t) (hL : xstar p γ ≤ B (m + 1) + C (m + 1) * tL) :
    0 < Qh p lam (xstar p γ) B C N m u t := by
  have hnn := Qh_nonneg hp hlam hmN hBC hBnn hCpos hu htL0 htL.le hL
  unfold Qh at hnn ⊢
  apply Finset.sum_pos' (fun k hk => by
    rw [Finset.mem_Ico] at hk
    have hc : 0 ≤ (lam 0 * u) ^ (k - m - 1) := pow_nonneg (mul_nonneg (hlam.pos 0 le_rfl).le hu) _
    apply mul_nonneg hc
    obtain ⟨h1, h2⟩ := hBC (m + 1) k (by omega) hk.1 (by omega)
    have hC1 := (hCpos (m + 1) (by omega) (by omega)).le
    have h3 : C (m + 1) * tL ≤ C (m + 1) * t := mul_le_mul_of_nonneg_left htL.le hC1
    have h4 : C (m + 1) * t ≤ C k * t := mul_le_mul_of_nonneg_right h2 (by linarith)
    have := hp.mono (mem_Ici.2 hx.le) (mem_Ici.2 (by linarith)) (by linarith :
      xstar p γ ≤ B k + C k * t)
    linarith)
  refine ⟨m + 1, by rw [Finset.mem_Ico]; omega, ?_⟩
  rw [show m + 1 - m - 1 = 0 by omega, pow_zero, one_mul]
  have hC1 := hCpos (m + 1) (by omega) (by omega)
  have : C (m + 1) * tL < C (m + 1) * t := mul_lt_mul_of_pos_left htL hC1
  have := p_gt_xstar hp hγ hx (by linarith : xstar p γ < B (m + 1) + C (m + 1) * t)
  linarith

end qcore

section sqc

variable {p lam : ℝ → ℝ} {γ : ℝ} {B C : ℕ → ℝ} {N m : ℕ} {tR : ℝ}

/-- Strict quasi-concavity of `F = Qh/Dh` on `[tL, tR]`. -/
theorem F_sqc (hp : IsProductionFn p γ) (hγ : 0 < γ) (hlam : IsTransition lam) (hm1 : 1 ≤ m)
    (hmN : m < N) (hBC : ∀ i j, 1 ≤ i → i ≤ j → j ≤ N → B i ≤ B j ∧ C i ≤ C j)
    (hBnn : ∀ i, 1 ≤ i → i ≤ N → 0 ≤ B i) (hCpos : ∀ i, 1 ≤ i → i ≤ N → 0 < C i)
    (hR : B m + C m * tR ≤ xstar p γ) (hx : 0 < xstar p γ) {u tL : ℝ} (hu : 0 < u)
    (htL0 : 0 ≤ tL) (hL : xstar p γ ≤ B (m + 1) + C (m + 1) * tL) :
    ∀ x y z, tL ≤ x → x < y → y < z → z ≤ tR →
      min (Qh p lam (xstar p γ) B C N m u x / Dh lam (xstar p γ) B C N m u x)
          (Qh p lam (xstar p γ) B C N m u z / Dh lam (xstar p γ) B C N m u z) <
        Qh p lam (xstar p γ) B C N m u y / Dh lam (xstar p γ) B C N m u y := by
  intro x y z hx1 hxy hyz hzR
  set θ := (z - y) / (z - x) with hθ
  have hzx : 0 < z - x := by linarith
  have hθ0 : 0 < θ := div_pos (by linarith) hzx
  have hθ1 : θ < 1 := by rw [div_lt_one hzx]; linarith
  have hyeq : y = θ * x + (1 - θ) * z := by
    rw [hθ]; field_simp; ring
  have hx0 : 0 ≤ x := le_trans htL0 hx1
  have hDx := Dh_pos (xs := xstar p γ) hlam hm1 hmN hBC hCpos hR hu (t := x) hx0 (by linarith)
  have hDz := Dh_pos (xs := xstar p γ) hlam hm1 hmN hBC hCpos hR hu (t := z) (by linarith) hzR
  have hDy := Dh_pos (xs := xstar p γ) hlam hm1 hmN hBC hCpos hR hu (t := y) (by linarith) (by linarith)
  have hQx := Qh_nonneg hp hlam hmN hBC hBnn hCpos hu.le htL0 hx1 hL
  have hQz := Qh_nonneg hp hlam hmN hBC hBnn hCpos hu.le htL0 (by linarith : tL ≤ z) hL
  have hQy := Qh_pos hp hlam hmN hBC hBnn hCpos hγ hx hu.le htL0 (by linarith : tL < y) hL
  have hconc := Qh_conc (xs := xstar p γ) (N := N) (m := m) hp hlam hBnn hCpos hu.le hθ0.le hθ1.le
    hx0 (by linarith : (0:ℝ) ≤ z)
  have hstrict := Dh_strict (xs := xstar p γ) hlam hm1 hmN hBC hCpos hR hu hθ0 hθ1 hx0 (by linarith) hzR
  rw [← hyeq] at hconc hstrict
  set Qx := Qh p lam (xstar p γ) B C N m u x
  set Qy := Qh p lam (xstar p γ) B C N m u y
  set Qz := Qh p lam (xstar p γ) B C N m u z
  set Dx := Dh lam (xstar p γ) B C N m u x
  set Dy := Dh lam (xstar p γ) B C N m u y
  set Dz := Dh lam (xstar p γ) B C N m u z
  set m0 := min (Qx / Dx) (Qz / Dz) with hm0
  have hm0x : m0 * Dx ≤ Qx := (le_div_iff₀ hDx).1 (min_le_left _ _)
  have hm0z : m0 * Dz ≤ Qz := (le_div_iff₀ hDz).1 (min_le_right _ _)
  have hm0nn : 0 ≤ m0 := le_min (div_nonneg hQx hDx.le) (div_nonneg hQz hDz.le)
  rw [lt_div_iff₀ hDy]
  rcases eq_or_lt_of_le hm0nn with h0 | h0
  · rw [← h0, zero_mul]; exact hQy
  · have h1 : m0 * Dy < m0 * (θ * Dx + (1 - θ) * Dz) := mul_lt_mul_of_pos_left hstrict h0
    nlinarith

end sqc

section derivs

variable {p lam : ℝ → ℝ} {γ xs : ℝ} {B C : ℕ → ℝ} {N m : ℕ}

theorem fac_hasDerivAt (hlam : IsTransition lam) (i : ℕ) {t0 : ℝ} (hv : 0 ≤ xs - (B i + C i * t0)) :
    HasDerivAt (fun t => 1 / lam (xs - (B i + C i * t)))
      (C i * deriv lam (xs - (B i + C i * t0)) / lam (xs - (B i + C i * t0)) ^ 2) t0 := by
  have hin : HasDerivAt (fun t => xs - (B i + C i * t)) (-(C i * 1)) t0 :=
    (((hasDerivAt_id t0).const_mul (C i)).const_add (B i)).const_sub xs
  have hg := (hlam.diff (xs - (B i + C i * t0))).hasDerivAt.comp t0 hin
  have hne : lam (xs - (B i + C i * t0)) ≠ 0 := (hlam.pos _ hv).ne'
  have h := hg.inv hne
  simp only [one_div]
  refine h.congr_deriv ?_
  simp only [Function.comp_def]
  ring

/-- Derivative value of `A_k` (log-derivative form). -/
noncomputable def Akd (lam : ℝ → ℝ) (xs : ℝ) (B C : ℕ → ℝ) (m k : ℕ) (t0 : ℝ) : ℝ :=
  Ak lam xs B C m k t0 * ∑ i ∈ Finset.Ico k (m + 1),
    C i * deriv lam (xs - (B i + C i * t0)) / lam (xs - (B i + C i * t0))

theorem Ak_hasDerivAt (hlam : IsTransition lam) {k : ℕ} {t0 : ℝ}
    (hv : ∀ i ∈ Finset.Ico k (m + 1), 0 ≤ xs - (B i + C i * t0)) :
    HasDerivAt (fun t => Ak lam xs B C m k t) (Akd lam xs B C m k t0) t0 := by
  unfold Ak Akd
  have h := hasDerivAt_prod_log (Finset.Ico k (m + 1)) (fun i t => 1 / lam (xs - (B i + C i * t)))
    (fun i => C i * deriv lam (xs - (B i + C i * t0)) / lam (xs - (B i + C i * t0)) ^ 2)
    (fun i hi => fac_hasDerivAt hlam i (hv i hi))
    (fun i hi => (one_div_pos.2 (hlam.pos _ (hv i hi))).ne')
  refine h.congr_deriv ?_
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have hne : lam (xs - (B i + C i * t0)) ≠ 0 := (hlam.pos _ (hv i hi)).ne'
  field_simp

noncomputable def Dd (lam : ℝ → ℝ) (xs : ℝ) (B C : ℕ → ℝ) (m : ℕ) (u t0 : ℝ) : ℝ :=
  ∑ k ∈ Finset.Ico 1 (m + 1), u ^ (k - 1) * Akd lam xs B C m k t0

noncomputable def Qd (p lam : ℝ → ℝ) (B C : ℕ → ℝ) (N m : ℕ) (u t0 : ℝ) : ℝ :=
  ∑ k ∈ Finset.Ico (m + 1) (N + 1), (lam 0 * u) ^ (k - m - 1) * (deriv p (B k + C k * t0) * C k)

theorem Dh_hasDerivAt (hlam : IsTransition lam) {u t0 : ℝ}
    (hv : ∀ i, 1 ≤ i → i ≤ m → 0 ≤ xs - (B i + C i * t0)) :
    HasDerivAt (fun t => Dh lam xs B C N m u t) (Dd lam xs B C m u t0) t0 := by
  unfold Dh Dd
  have h := HasDerivAt.fun_sum (u := Finset.Ico 1 (m + 1))
    (A := fun k t => u ^ (k - 1) * Ak lam xs B C m k t)
    (A' := fun k => u ^ (k - 1) * Akd lam xs B C m k t0) (x := t0) (fun k hk => by
      rw [Finset.mem_Ico] at hk
      exact (Ak_hasDerivAt hlam (fun i hi => by
        rw [Finset.mem_Ico] at hi; exact hv i (by omega) (by omega))).const_mul _)
  exact h.add_const (u ^ m * Zc lam N m u)

theorem Qh_hasDerivAt (hp : IsProductionFn p γ) {u t0 : ℝ} :
    HasDerivAt (fun t => Qh p lam xs B C N m u t) (Qd p lam B C N m u t0) t0 := by
  unfold Qh Qd
  have h := HasDerivAt.fun_sum (u := Finset.Ico (m + 1) (N + 1))
    (A := fun k t => (lam 0 * u) ^ (k - m - 1) * (p (B k + C k * t) - p xs))
    (A' := fun k => (lam 0 * u) ^ (k - m - 1) * (deriv p (B k + C k * t0) * C k)) (x := t0)
    (fun k _ => by
      have hin : HasDerivAt (fun t => B k + C k * t) (C k * 1) t0 :=
        ((hasDerivAt_id t0).const_mul (C k)).const_add (B k)
      have hg := ((hp.diff (B k + C k * t0)).hasDerivAt.comp t0 hin).sub_const (p xs)
      have := hg.const_mul ((lam 0 * u) ^ (k - m - 1))
      refine this.congr_deriv ?_
      try simp only [Function.comp_def]
      ring)
  exact h

/-- `X(u) = Q'·D − Q·D'` at `t0`. -/
noncomputable def Xfun (p lam : ℝ → ℝ) (xs : ℝ) (B C : ℕ → ℝ) (N m : ℕ) (t0 u : ℝ) : ℝ :=
  Qd p lam B C N m u t0 * Dh lam xs B C N m u t0 - Qh p lam xs B C N m u t0 * Dd lam xs B C m u t0

theorem F_hasDerivAt (hp : IsProductionFn p γ) (hlam : IsTransition lam) {u t0 : ℝ}
    (hv : ∀ i, 1 ≤ i → i ≤ m → 0 ≤ xs - (B i + C i * t0)) (hD : Dh lam xs B C N m u t0 ≠ 0) :
    HasDerivAt (fun t => Qh p lam xs B C N m u t / Dh lam xs B C N m u t)
      (Xfun p lam xs B C N m t0 u / (Dh lam xs B C N m u t0) ^ 2) t0 :=
  (Qh_hasDerivAt hp).div (Dh_hasDerivAt hlam hv) hD

theorem Xfun_continuous (p lam : ℝ → ℝ) (xs : ℝ) (B C : ℕ → ℝ) (N m : ℕ) (t0 : ℝ) :
    Continuous (Xfun p lam xs B C N m t0) := by
  unfold Xfun Qd Dh Qh Dd Zc
  fun_prop

theorem Xfun_zero (hm1 : 1 ≤ m) (hmN : m < N) (t0 : ℝ) :
    Xfun p lam xs B C N m t0 0 =
      deriv p (B (m + 1) + C (m + 1) * t0) * C (m + 1) * Ak lam xs B C m 1 t0 -
        (p (B (m + 1) + C (m + 1) * t0) - p xs) * Akd lam xs B C m 1 t0 := by
  have hQd : Qd p lam B C N m 0 t0 = deriv p (B (m + 1) + C (m + 1) * t0) * C (m + 1) := by
    unfold Qd
    rw [Finset.sum_eq_single_of_mem (m + 1) (by rw [Finset.mem_Ico]; omega)]
    · rw [show m + 1 - m - 1 = 0 by omega, pow_zero, one_mul]
    · intro k hk hne
      rw [Finset.mem_Ico] at hk
      rw [mul_zero, zero_pow (by omega), zero_mul]
  have hQh : Qh p lam xs B C N m 0 t0 = p (B (m + 1) + C (m + 1) * t0) - p xs := by
    unfold Qh
    rw [Finset.sum_eq_single_of_mem (m + 1) (by rw [Finset.mem_Ico]; omega)]
    · rw [show m + 1 - m - 1 = 0 by omega, pow_zero, one_mul]
    · intro k hk hne
      rw [Finset.mem_Ico] at hk
      rw [mul_zero, zero_pow (by omega), zero_mul]
  have hDh : Dh lam xs B C N m 0 t0 = Ak lam xs B C m 1 t0 := by
    unfold Dh
    rw [Finset.sum_eq_single_of_mem 1 (by rw [Finset.mem_Ico]; omega)]
    · rw [zero_pow (by omega : m ≠ 0), zero_mul, add_zero, Nat.sub_self, pow_zero, one_mul]
    · intro k hk hne
      rw [Finset.mem_Ico] at hk
      rw [zero_pow (by omega), zero_mul]
  have hDd : Dd lam xs B C m 0 t0 = Akd lam xs B C m 1 t0 := by
    unfold Dd
    rw [Finset.sum_eq_single_of_mem 1 (by rw [Finset.mem_Ico]; omega)]
    · rw [Nat.sub_self, pow_zero, one_mul]
    · intro k hk hne
      rw [Finset.mem_Ico] at hk
      rw [zero_pow (by omega), zero_mul]
  unfold Xfun
  rw [hQd, hQh, hDh, hDd]

end derivs

end HumanAIProd

namespace HumanAIProd

open Set Filter Topology

section setting

variable {p b w1 w2 lam : ℝ → ℝ} {γ : ℝ} {N : ℕ} {s : ℕ → ℝ}
variable (hγ : 0 < γ) (hp : IsProductionFn p γ) (hh : IsInteraction (fun s a => b s + w1 s * w2 a))
  (hb : IsFactor b) (hw1 : IsFactor w1) (hw2 : IsFactor w2) (hlam : IsTransition lam)
  (hS : IsSkillSet N s)

include hh hw1 in
theorem w1_pos {x : ℝ} (hx : 0 ≤ x) : 0 < w1 x := by
  have := hh.mono_a x hx (mem_Ici.2 le_rfl) (mem_Ici.2 zero_le_one) zero_lt_one
  simp only at this
  rcases (hw1.nonneg x hx).lt_or_eq with h | h
  · exact h
  · rw [← h] at this; simp at this

include hh hw1 hS in
theorem w2_strict : StrictMonoOn w2 (Ici 0) := by
  intro x hx y hy hxy
  have h1 := hh.mono_a (s 1) hS.2.1 hx hy hxy
  simp only at h1
  have h2 := w1_pos hh hw1 hS.2.1
  by_contra hc
  push Not at hc
  have : w1 (s 1) * w2 y ≤ w1 (s 1) * w2 x := mul_le_mul_of_nonneg_left hc h2.le
  linarith

include hb hw1 hS in
theorem BC_mono : ∀ i j, 1 ≤ i → i ≤ j → j ≤ N →
    b (s i) ≤ b (s j) ∧ w1 (s i) ≤ w1 (s j) := by
  intro i j hi hij hj
  have hsi := hap_skill_nonneg hS hi (le_trans hij hj)
  have hsj := hap_skill_nonneg hS (le_trans hi hij) hj
  have hle := hap_skill_mono hS hi hij hj
  exact ⟨hb.mono (mem_Ici.2 hsi) (mem_Ici.2 hsj) hle, hw1.mono (mem_Ici.2 hsi) (mem_Ici.2 hsj) hle⟩

include hh hS in
theorem h_mono_s {a : ℝ} (ha : 0 ≤ a) {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ N) :
    b (s i) + w1 (s i) * w2 a ≤ b (s j) + w1 (s j) * w2 a :=
  (hh.mono_s a ha).monotoneOn (mem_Ici.2 (hap_skill_nonneg hS hi (le_trans hij hj)))
    (mem_Ici.2 (hap_skill_nonneg hS (le_trans hi hij) hj)) (hap_skill_mono hS hi hij hj)

include hh hw2 hS in
/-- The left endpoint of `I_m`. -/
theorem aL_exists {m : ℕ} (hm1 : 1 ≤ m) (hmN : m < N)
    (hI : (Imid (fun s a => b s + w1 s * w2 a) (xstar p γ) N s m).Nonempty)
    {g0 : ℝ} (hg0 : IsGEnd (fun s a => b s + w1 s * w2 a) (xstar p γ) (s m) g0) :
    ∃ aL, 0 ≤ aL ∧ aL < g0 ∧
      (∀ a, a ∈ Imid (fun s a => b s + w1 s * w2 a) (xstar p γ) N s m ↔ aL ≤ a ∧ a < g0) ∧
      (∀ a, 0 ≤ a → (xstar p γ ≤ b (s (m + 1)) + w1 (s (m + 1)) * w2 a ↔ aL ≤ a)) ∧
      (b (s (m + 1)) + w1 (s (m + 1)) * w2 0 ≤ xstar p γ →
        b (s (m + 1)) + w1 (s (m + 1)) * w2 aL = xstar p γ) := by
  have hm0 : m ≠ 0 := by omega
  have hmN' : m ≠ N := by omega
  have hImem : ∀ a, a ∈ Imid (fun s a => b s + w1 s * w2 a) (xstar p γ) N s m ↔
      0 ≤ a ∧ b (s m) + w1 (s m) * w2 a < xstar p γ ∧
        xstar p γ ≤ b (s (m + 1)) + w1 (s (m + 1)) * w2 a := by
    intro a; unfold Imid; rw [if_neg hm0, if_neg hmN']; rfl
  set H := fun a => b (s (m + 1)) + w1 (s (m + 1)) * w2 a with hH
  have hs1 : 0 ≤ s (m + 1) := hap_skill_nonneg hS (by omega) (by omega)
  have hHmono : StrictMonoOn H (Ici 0) := hh.mono_a (s (m + 1)) hs1
  have hHc : Continuous H := by
    simp only [hH]; exact continuous_const.add (continuous_const.mul hw2.diff.continuous)
  have hsm : 0 ≤ s m := hap_skill_nonneg hS hm1 hmN.le
  have hGmono : StrictMonoOn (fun a => b (s m) + w1 (s m) * w2 a) (Ici 0) := hh.mono_a (s m) hsm
  -- characterization of `h(s_m, a) < x⋆`
  have hlt : ∀ a, 0 ≤ a → (b (s m) + w1 (s m) * w2 a < xstar p γ ↔ a < g0) := by
    intro a ha
    rw [← hg0.2]
    exact hGmono.lt_iff_lt (mem_Ici.2 ha) (mem_Ici.2 hg0.1)
  obtain ⟨a0, ha0⟩ := hI
  rw [hImem] at ha0
  obtain ⟨ha00, ha0lo, ha0hi⟩ := ha0
  -- define aL
  have key : ∃ aL, 0 ≤ aL ∧ aL ≤ a0 ∧ (∀ a, 0 ≤ a → (xstar p γ ≤ H a ↔ aL ≤ a)) ∧
      (H 0 ≤ xstar p γ → H aL = xstar p γ) := by
    by_cases h0 : xstar p γ ≤ H 0
    · refine ⟨0, le_rfl, ha00, fun a ha => ⟨fun _ => ha, fun _ => le_trans h0
        (hHmono.monotoneOn (mem_Ici.2 le_rfl) (mem_Ici.2 ha) ha)⟩, fun h1 => le_antisymm h1 h0⟩
    · push Not at h0
      obtain ⟨c, hc, hcv⟩ := intermediate_value_Icc ha00 hHc.continuousOn ⟨h0.le, ha0hi⟩
      refine ⟨c, hc.1, hc.2, fun a ha => ?_, fun _ => hcv⟩
      rw [← hcv]
      exact hHmono.le_iff_le (mem_Ici.2 hc.1) (mem_Ici.2 ha)
  obtain ⟨aL, haL0, haLa0, haLiff, haLeq⟩ := key
  have ha0g : a0 < g0 := (hlt a0 ha00).1 ha0lo
  refine ⟨aL, haL0, lt_of_le_of_lt haLa0 ha0g, fun a => ?_, haLiff, haLeq⟩
  rw [hImem]
  constructor
  · rintro ⟨ha, h1, h2⟩
    exact ⟨(haLiff a ha).1 h2, (hlt a ha).1 h1⟩
  · rintro ⟨h1, h2⟩
    have ha : 0 ≤ a := le_trans haL0 h1
    exact ⟨ha, (hlt a ha).2 h2, (haLiff a ha).2 h1⟩

include hγ hp hh hb hw1 hw2 hlam hS in
theorem core_shape {m : ℕ} (hm1 : 1 ≤ m) (hmN : m < N) {g0 : ℝ}
    (hg0 : IsGEnd (fun s a => b s + w1 s * w2 a) (xstar p γ) (s m) g0) {aL : ℝ} (haL0 : 0 ≤ aL)
    (haLg : aL < g0)
    (haLiff : ∀ a, 0 ≤ a → (xstar p γ ≤ b (s (m + 1)) + w1 (s (m + 1)) * w2 a ↔ aL ≤ a))
    {μ : ℝ} (hμ : 0 < μ) :
    ∃ τ ∈ Icc aL g0,
      StrictMonoOn (prodSS p (fun s a => b s + w1 s * w2 a) γ lam μ N s) (Icc aL τ) ∧
      StrictAntiOn (prodSS p (fun s a => b s + w1 s * w2 a) γ lam μ N s) (Icc τ g0) ∧
      (Xfun p lam (xstar p γ) (fun i => b (s i)) (fun i => w1 (s i)) N m (w2 g0) (1 / μ) < 0 →
        τ < g0) ∧
      (0 < Xfun p lam (xstar p γ) (fun i => b (s i)) (fun i => w1 (s i)) N m (w2 g0) (1 / μ) →
        τ = g0) ∧
      (0 < Xfun p lam (xstar p γ) (fun i => b (s i)) (fun i => w1 (s i)) N m (w2 aL) (1 / μ) →
        aL < τ) := by
  set xs := xstar p γ with hxs
  set B : ℕ → ℝ := fun i => b (s i) with hB
  set C : ℕ → ℝ := fun i => w1 (s i) with hC
  set u := 1 / μ with hu_def
  have hu : 0 < u := by positivity
  have hsm : 0 ≤ s m := hap_skill_nonneg hS hm1 hmN.le
  have hGm : StrictMonoOn (fun a => b (s m) + w1 (s m) * w2 a) (Ici 0) := hh.mono_a (s m) hsm
  have hg00 : 0 ≤ g0 := hg0.1
  have hx : 0 < xs := by
    have h1 := hGm (mem_Ici.2 haL0) (mem_Ici.2 hg00) haLg
    have h2 := hh.nonneg (s m) aL hsm haL0
    simp only at h1 h2
    have h3 := hg0.2
    simp only at h3
    linarith
  have hBnn : ∀ i, 1 ≤ i → i ≤ N → 0 ≤ B i := fun i hi hiN => hb.nonneg _ (hap_skill_nonneg hS hi hiN)
  have hCpos : ∀ i, 1 ≤ i → i ≤ N → 0 < C i := fun i hi hiN => w1_pos hh hw1 (hap_skill_nonneg hS hi hiN)
  have hBC := BC_mono hb hw1 hS
  have hw2s := w2_strict hh hw1 hS
  have hw2c : Continuous w2 := hw2.diff.continuous
  set tL := w2 aL with htL
  set tR := w2 g0 with htR
  have htL0 : 0 ≤ tL := hw2.nonneg aL haL0
  have htLR : tL < tR := hw2s (mem_Ici.2 haL0) (mem_Ici.2 hg00) haLg
  have hR : B m + C m * tR ≤ xs := le_of_eq hg0.2
  have hL : xs ≤ B (m + 1) + C (m + 1) * tL := (haLiff aL haL0).2 le_rfl
  set F := fun t => Qh p lam xs B C N m u t / Dh lam xs B C N m u t with hF
  have hP : ∀ a ∈ Icc aL g0, prodSS p (fun s a => b s + w1 s * w2 a) γ lam μ N s a =
      p xs + u ^ m * F (w2 a) := by
    intro a ha
    have ha0 : 0 ≤ a := le_trans haL0 ha.1
    have hlo : b (s m) + w1 (s m) * w2 a ≤ xs := by
      rw [← hg0.2]; exact hGm.monotoneOn (mem_Ici.2 ha0) (mem_Ici.2 hg00) ha.2
    exact closed_form (B := B) (C := C) (T := w2 a) hp hh hlam hμ hS hm1 hmN ha0 (fun i => rfl) hlo
      ((haLiff a ha0).2 ha.1)
  have hargs : ∀ t, 0 ≤ t → t ≤ tR → ∀ i, 1 ≤ i → i ≤ m → 0 ≤ xs - (B i + C i * t) :=
    fun t ht0 htR' i hi him => arg_nonneg hBC (fun i h1 h2 => (hCpos i h1 h2).le) hmN hR hi him ht0 htR'
  have hDpos : ∀ t, 0 ≤ t → t ≤ tR → 0 < Dh lam xs B C N m u t := fun t ht0 htR' =>
    Dh_pos hlam hm1 hmN hBC hCpos hR hu ht0 htR'
  have hFd : ∀ t, 0 ≤ t → t ≤ tR → HasDerivAt F (Xfun p lam xs B C N m t u /
      (Dh lam xs B C N m u t) ^ 2) t := fun t ht0 htR' =>
    F_hasDerivAt hp hlam (hargs t ht0 htR') (hDpos t ht0 htR').ne'
  -- quasi-concavity in `a`
  have hsqc := F_sqc hp hγ hlam hm1 hmN hBC hBnn hCpos hR hx hu htL0 hL
  set G := fun a => F (w2 a) with hG
  have hGq : ∀ x y z, aL ≤ x → x < y → y < z → z ≤ g0 → min (G x) (G z) < G y := by
    intro x y z hx1 hxy hyz hz
    have hx0 : 0 ≤ x := le_trans haL0 hx1
    have e1 := hw2s (mem_Ici.2 hx0) (mem_Ici.2 (by linarith : (0:ℝ) ≤ y)) hxy
    have e2 := hw2s (mem_Ici.2 (by linarith : (0:ℝ) ≤ y)) (mem_Ici.2 (by linarith : (0:ℝ) ≤ z)) hyz
    have e3 := hw2s.monotoneOn (mem_Ici.2 haL0) (mem_Ici.2 hx0) hx1
    have e4 := hw2s.monotoneOn (mem_Ici.2 (by linarith : (0:ℝ) ≤ z)) (mem_Ici.2 hg00) hz
    exact hsqc (w2 x) (w2 y) (w2 z) e3 e1 e2 e4
  have hGc : ContinuousOn G (Icc aL g0) := by
    intro a ha
    have ha0 : 0 ≤ a := le_trans haL0 ha.1
    have hta : w2 a ≤ tR := hw2s.monotoneOn (mem_Ici.2 ha0) (mem_Ici.2 hg00) ha.2
    exact ((hFd (w2 a) (hw2.nonneg a ha0) hta).continuousAt.comp hw2c.continuousAt).continuousWithinAt
  obtain ⟨τ, hτ, hmax, hmono, hanti⟩ := sqc_unimodal haLg.le hGc hGq
  have humpos : 0 < u ^ m := pow_pos hu m
  refine ⟨τ, hτ, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    rw [hP x ⟨hx.1, le_trans hx.2 hτ.2⟩, hP y ⟨hy.1, le_trans hy.2 hτ.2⟩]
    have := hmono hx hy hxy
    have := mul_lt_mul_of_pos_left this humpos
    linarith
  · intro x hx y hy hxy
    rw [hP x ⟨le_trans hτ.1 hx.1, hx.2⟩, hP y ⟨le_trans hτ.1 hy.1, hy.2⟩]
    have := hanti hx hy hxy
    have := mul_lt_mul_of_pos_left this humpos
    linarith
  · intro hX
    have hd := hFd tR (by linarith) le_rfl
    have hneg : Xfun p lam xs B C N m tR u / (Dh lam xs B C N m u tR) ^ 2 < 0 :=
      div_neg_of_neg_of_pos hX (pow_pos (hDpos tR (by linarith) le_rfl) 2)
    obtain ⟨t, ht1, ht2⟩ := ((ev_left_gt hd hneg).and (Ioo_mem_nhdsLT htLR)).exists
    obtain ⟨a, ha, hat⟩ := intermediate_value_Icc haLg.le hw2c.continuousOn
      (⟨ht2.1.le, ht2.2.le⟩ : t ∈ Icc (w2 aL) (w2 g0))
    rcases eq_or_lt_of_le hτ.2 with hτg | hτg
    · exfalso
      have h1 := hmax a ha
      have hag : a ≠ g0 := by intro h; rw [h] at hat; linarith [ht2.2]
      simp only [hG] at h1
      rw [hat, hτg] at h1
      linarith
    · exact hτg
  · intro hX
    have hd := hFd tR (by linarith) le_rfl
    have hpos : 0 < Xfun p lam xs B C N m tR u / (Dh lam xs B C N m u tR) ^ 2 :=
      div_pos hX (pow_pos (hDpos tR (by linarith) le_rfl) 2)
    have hev := ev_left_lt hd hpos
    have hg0pos : 0 < g0 := by linarith
    have hT : Tendsto w2 (𝓝[<] g0) (𝓝[<] tR) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (hw2c.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (by
          filter_upwards [Ioo_mem_nhdsLT hg0pos] with a ha
          exact hw2s (mem_Ici.2 ha.1.le) (mem_Ici.2 hg00) ha.2)
    have hev' := hT.eventually hev
    by_contra hne
    have hτg : τ < g0 := lt_of_le_of_ne hτ.2 hne
    obtain ⟨a, ha1, ha2⟩ := (hev'.and (Ioo_mem_nhdsLT hτg)).exists
    have := hanti ⟨ha2.1.le, ha2.2.le⟩ ⟨hτg.le, le_rfl⟩ ha2.2
    simp only [hG] at this
    linarith
  · intro hX
    have hd := hFd tL htL0 htLR.le
    have hpos : 0 < Xfun p lam xs B C N m tL u / (Dh lam xs B C N m u tL) ^ 2 :=
      div_pos hX (pow_pos (hDpos tL htL0 htLR.le) 2)
    obtain ⟨t, ht1, ht2⟩ := ((ev_right_gt hd hpos).and (Ioo_mem_nhdsGT htLR)).exists
    obtain ⟨a, ha, hat⟩ := intermediate_value_Icc haLg.le hw2c.continuousOn
      (⟨ht2.1.le, ht2.2.le⟩ : t ∈ Icc (w2 aL) (w2 g0))
    rcases eq_or_lt_of_le hτ.1 with hτL | hτL
    · exfalso
      have haL : aL < a := by
        rcases eq_or_lt_of_le ha.1 with h | h
        · rw [← h] at hat; linarith [ht2.1]
        · exact h
      have := hanti (show aL ∈ Icc τ g0 from ⟨le_of_eq hτL.symm, haLg.le⟩)
        (show a ∈ Icc τ g0 from ⟨by rw [← hτL]; exact haL.le, ha.2⟩) haL
      simp only [hG] at this
      rw [hat] at this
      linarith
    · exact hτL

include hp hw2 hlam in
/-- The semi-elasticity gap in `t = w₂(a)` coordinates. -/
theorem deltaGap_eq {m : ℕ} {g0 : ℝ} (hv : ∀ i, 1 ≤ i → i ≤ m →
      0 ≤ xstar p γ - (b (s i) + w1 (s i) * w2 g0)) :
    deltaGap p (fun s a => b s + w1 s * w2 a) lam (xstar p γ) s m (s (m + 1)) g0 =
      deriv w2 g0 * ((∑ i ∈ Finset.Ico 1 (m + 1), w1 (s i) *
          deriv lam (xstar p γ - (b (s i) + w1 (s i) * w2 g0)) /
            lam (xstar p γ - (b (s i) + w1 (s i) * w2 g0))) -
        deriv p (b (s (m + 1)) + w1 (s (m + 1)) * w2 g0) * w1 (s (m + 1)) /
          (p (b (s (m + 1)) + w1 (s (m + 1)) * w2 g0) - p (xstar p γ))) := by
  unfold deltaGap
  have hterm : ∀ j, deriv (fun a => lam (xstar p γ - (b (s j) + w1 (s j) * w2 a))) g0 =
      deriv lam (xstar p γ - (b (s j) + w1 (s j) * w2 g0)) * (-(w1 (s j) * deriv w2 g0)) := by
    intro j
    have hin : HasDerivAt (fun a => xstar p γ - (b (s j) + w1 (s j) * w2 a))
        (-(w1 (s j) * deriv w2 g0)) g0 :=
      (((hw2.diff g0).hasDerivAt.const_mul (w1 (s j))).const_add (b (s j))).const_sub (xstar p γ)
    exact ((hlam.diff _).hasDerivAt.comp g0 hin).deriv
  have hpd : deriv (fun a => p (b (s (m + 1)) + w1 (s (m + 1)) * w2 a)) g0 =
      deriv p (b (s (m + 1)) + w1 (s (m + 1)) * w2 g0) * (w1 (s (m + 1)) * deriv w2 g0) := by
    have hin : HasDerivAt (fun a => b (s (m + 1)) + w1 (s (m + 1)) * w2 a)
        (w1 (s (m + 1)) * deriv w2 g0) g0 :=
      ((hw2.diff g0).hasDerivAt.const_mul (w1 (s (m + 1)))).const_add (b (s (m + 1)))
    exact ((hp.diff _).hasDerivAt.comp g0 hin).deriv
  simp only
  rw [hpd, ← Finset.Ico_add_one_right_eq_Icc, mul_sub, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro j _
    rw [hterm]; ring
  · ring

end setting

section boundary

variable {p h lam : ℝ → ℝ} {γ μ : ℝ} {N : ℕ} {s : ℕ → ℝ}

theorem stationary_sum_one {N : ℕ} (hN : 1 ≤ N) {r : ℕ → ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hr : ∀ i, 0 ≤ r i) : ∑ k ∈ Finset.Icc 1 N, stationary N r μ k = 1 := by
  have h1 := statDen_ge_one hN hμ hr
  unfold statDen at h1
  unfold stationary
  rw [← Finset.sum_div]
  exact div_self (by linarith)

theorem stationary_congr {N : ℕ} {r r' : ℕ → ℝ} {μ : ℝ} (h : ∀ i, 1 ≤ i → i < N → r i = r' i)
    {k : ℕ} (hk : k ≤ N) : stationary N r μ k = stationary N r' μ k := by
  unfold stationary
  congr 1
  · apply Finset.prod_congr rfl
    intro i hi; rw [Finset.mem_Ico] at hi; rw [h i hi.1 (by omega)]
  · apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_Icc] at hj
    apply Finset.prod_congr rfl
    intro i hi; rw [Finset.mem_Ico] at hi; rw [h i hi.1 (by omega)]

end boundary

section boundary2

variable {p b w1 w2 lam : ℝ → ℝ} {γ : ℝ} {N : ℕ} {s : ℕ → ℝ}

theorem mono_mN (hp : IsProductionFn p γ) (hh : IsInteraction (fun s a => b s + w1 s * w2 a))
    (hlam : IsTransition lam) (hS : IsSkillSet N s) {μ : ℝ} (hμ : 0 < μ) :
    MonotoneOn (prodSS p (fun s a => b s + w1 s * w2 a) γ lam μ N s)
      (Imid (fun s a => b s + w1 s * w2 a) (xstar p γ) N s N) := by
  have hN : 1 ≤ N := hS.1
  have hN0 : N ≠ 0 := by omega
  have hconst : ∀ a ∈ Imid (fun s a => b s + w1 s * w2 a) (xstar p γ) N s N,
      prodSS p (fun s a => b s + w1 s * w2 a) γ lam μ N s a = p (xstar p γ) := by
    intro a ha
    unfold Imid at ha
    rw [if_neg hN0, if_pos rfl] at ha
    obtain ⟨ha0, haN⟩ := ha
    unfold prodSS piSS
    have hk : ∀ k ∈ Finset.Icc 1 N, pstar1 p (fun s a => b s + w1 s * w2 a) γ (s k) a = p (xstar p γ) := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      have hsk := hap_skill_nonneg hS hk.1 hk.2
      have hle := (hh.mono_s a ha0).monotoneOn (mem_Ici.2 hsk) (mem_Ici.2 (hap_skill_nonneg hS hN le_rfl))
        (hap_skill_mono hS hk.1 hk.2 le_rfl)
      simp only at hle haN
      unfold pstar1
      rw [effort1_eq (h := fun s a => b s + w1 s * w2 a) (x := s k) (a := a) hp (hh.nonneg _ _ hsk ha0), max_eq_left (by linarith)]
      simp only; ring_nf
    rw [Finset.sum_congr rfl (fun k hk' => by rw [hk k hk']), ← Finset.sum_mul,
      stationary_sum_one hN hμ
      (r := fun i => lam (effort1 p (fun s a => b s + w1 s * w2 a) γ (s i) a))
      (fun i => (hlam.pos _ (hap_lm_nonneg _)).le), one_mul]
  intro x hx y hy _
  rw [hconst x hx, hconst y hy]

theorem mono_m0 (hp : IsProductionFn p γ) (hh : IsInteraction (fun s a => b s + w1 s * w2 a))
    (hlam : IsTransition lam) (hS : IsSkillSet N s) {μ : ℝ} (hμ : 0 < μ) :
    MonotoneOn (prodSS p (fun s a => b s + w1 s * w2 a) γ lam μ N s)
      (Imid (fun s a => b s + w1 s * w2 a) (xstar p γ) N s 0) := by
  have hN : 1 ≤ N := hS.1
  have hmem : ∀ a ∈ Imid (fun s a => b s + w1 s * w2 a) (xstar p γ) N s 0,
      0 ≤ a ∧ ∀ k, 1 ≤ k → k ≤ N → effort1 p (fun s a => b s + w1 s * w2 a) γ (s k) a = 0 := by
    intro a ha
    unfold Imid at ha
    rw [if_pos rfl] at ha
    obtain ⟨ha0, ha1⟩ := ha
    refine ⟨ha0, fun k hk hkN => ?_⟩
    have hsk := hap_skill_nonneg hS hk hkN
    have hle := (hh.mono_s a ha0).monotoneOn (mem_Ici.2 (hap_skill_nonneg hS le_rfl hN)) (mem_Ici.2 hsk)
      (hap_skill_mono hS le_rfl hk hkN)
    simp only at hle ha1
    rw [effort1_eq (h := fun s a => b s + w1 s * w2 a) (x := s k) (a := a) hp (hh.nonneg _ _ hsk ha0), max_eq_right (by linarith)]
  intro x hx y hy hxy
  obtain ⟨hx0, hxe⟩ := hmem x hx
  obtain ⟨hy0, hye⟩ := hmem y hy
  unfold prodSS piSS
  apply Finset.sum_le_sum
  intro k hk
  rw [Finset.mem_Icc] at hk
  have hst : stationary N (fun i => lam (effort1 p (fun s a => b s + w1 s * w2 a) γ (s i) x)) μ k =
      stationary N (fun i => lam (effort1 p (fun s a => b s + w1 s * w2 a) γ (s i) y)) μ k := by
    apply stationary_congr _ hk.2
    intro i hi hiN
    show lam _ = lam _
    rw [hxe i hi hiN.le, hye i hi hiN.le]
  rw [hst]
  apply mul_le_mul_of_nonneg_left
  · unfold pstar1
    rw [hxe k hk.1 hk.2, hye k hk.1 hk.2, zero_add, zero_add]
    have hsk := hap_skill_nonneg hS hk.1 hk.2
    apply hp.mono (mem_Ici.2 (hh.nonneg _ _ hsk hx0)) (mem_Ici.2 (hh.nonneg _ _ hsk hy0))
    exact (hh.mono_a (s k) hsk).monotoneOn (mem_Ici.2 hx0) (mem_Ici.2 hy0) hxy
  · exact stationary_nonneg hN hμ
      (r := fun i => lam (effort1 p (fun s a => b s + w1 s * w2 a) γ (s i) y))
      (fun i => (hlam.pos _ (hap_lm_nonneg _)).le) k

end boundary2

section dummy


end dummy

end HumanAIProd

namespace HumanAIProd

open Set Filter Topology

section final

variable {p b w1 w2 lam : ℝ → ℝ} {γ : ℝ} {N : ℕ} {s : ℕ → ℝ}
variable (hγ : 0 < γ) (hp : IsProductionFn p γ) (hh : IsInteraction (fun s a => b s + w1 s * w2 a))
  (hb : IsFactor b) (hw1 : IsFactor w1) (hw2 : IsFactor w2) (hlam : IsTransition lam)
  (hS : IsSkillSet N s)

include hγ hp hh hb hw1 hw2 hlam hS in
/-- Sign of `X(0)` at the right endpoint from the semi-elasticity gap. -/
theorem X0R_sign {m : ℕ} (hm1 : 1 ≤ m) (hmN : m < N) {g0 : ℝ}
    (hg0 : IsGEnd (fun s a => b s + w1 s * w2 a) (xstar p γ) (s m) g0)
    (hq : 0 < p (b (s (m + 1)) + w1 (s (m + 1)) * w2 g0) - p (xstar p γ)) :
    (0 < deltaGap p (fun s a => b s + w1 s * w2 a) lam (xstar p γ) s m (s (m + 1)) g0 →
      Xfun p lam (xstar p γ) (fun i => b (s i)) (fun i => w1 (s i)) N m (w2 g0) 0 < 0) ∧
    (deltaGap p (fun s a => b s + w1 s * w2 a) lam (xstar p γ) s m (s (m + 1)) g0 < 0 →
      0 < Xfun p lam (xstar p γ) (fun i => b (s i)) (fun i => w1 (s i)) N m (w2 g0) 0) := by
  set xs := xstar p γ with hxs
  have hv : ∀ i, 1 ≤ i → i ≤ m → 0 ≤ xs - (b (s i) + w1 (s i) * w2 g0) := by
    intro i hi him
    have := h_mono_s hh hS hg0.1 hi him hmN.le
    have h2 := hg0.2
    simp only at h2
    linarith
  have hBC := BC_mono hb hw1 hS
  have hCpos : ∀ i, 1 ≤ i → i ≤ N → 0 < w1 (s i) := fun i hi hiN =>
    w1_pos hh hw1 (hap_skill_nonneg hS hi hiN)
  have hR : b (s m) + w1 (s m) * w2 g0 ≤ xs := le_of_eq hg0.2
  have hA1 := Ak_pos (B := fun i => b (s i)) (C := fun i => w1 (s i)) (tR := w2 g0) hlam hmN hBC hCpos hR
    (k := 1) le_rfl (hw2.nonneg g0 hg0.1) le_rfl
  have hΔ := deltaGap_eq (m := m) (s := s) hp hw2 hlam hv
  have hw' := deriv_nonneg_of_monotoneOn hw2.mono hw2.diff hg0.1
  set S := ∑ i ∈ Finset.Ico 1 (m + 1), w1 (s i) * deriv lam (xs - (b (s i) + w1 (s i) * w2 g0)) /
    lam (xs - (b (s i) + w1 (s i) * w2 g0)) with hS_def
  set H := b (s (m + 1)) + w1 (s (m + 1)) * w2 g0 with hH
  set q := p H - p xs with hq_def
  have hX : Xfun p lam xs (fun i => b (s i)) (fun i => w1 (s i)) N m (w2 g0) 0 =
      -(Ak lam xs (fun i => b (s i)) (fun i => w1 (s i)) m 1 (w2 g0) * q *
        (S - deriv p H * w1 (s (m + 1)) / q)) := by
    rw [Xfun_zero hm1 hmN]
    unfold Akd
    simp only
    rw [← hS_def, ← hH, ← hq_def]
    field_simp
    ring
  set A := Ak lam xs (fun i => b (s i)) (fun i => w1 (s i)) m 1 (w2 g0)
  constructor
  · intro hpos
    rw [hΔ] at hpos
    have hgap : 0 < S - deriv p H * w1 (s (m + 1)) / q := by
      by_contra hc; push Not at hc
      have : deriv w2 g0 * (S - deriv p H * w1 (s (m + 1)) / q) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hw' hc
      linarith
    rw [hX]
    have := mul_pos (mul_pos hA1 hq) hgap
    linarith
  · intro hneg
    rw [hΔ] at hneg
    have hgap : S - deriv p H * w1 (s (m + 1)) / q < 0 := by
      by_contra hc; push Not at hc
      have : 0 ≤ deriv w2 g0 * (S - deriv p H * w1 (s (m + 1)) / q) := mul_nonneg hw' hc
      linarith
    rw [hX]
    have := mul_neg_of_pos_of_neg (mul_pos hA1 hq) hgap
    linarith

theorem one_div_lt_of_gt {δ μ : ℝ} (hδ : 0 < δ) (h : 1 / δ < μ) : 1 / μ < δ := by
  have hμ : 0 < μ := lt_trans (by positivity) h
  rw [div_lt_iff₀ hμ]
  rw [div_lt_iff₀ hδ] at h
  linarith

include hγ hp hh hb hw1 hw2 hlam hS in
theorem per_m (m : ℕ) :
    ∃ μm : ℝ, 0 < μm ∧ ∀ μ : ℝ, μm < μ → m ≤ N →
      (Imid (fun s a => b s + w1 s * w2 a) (xstar p γ) N s m).Nonempty →
      ((1 ≤ m ∧ m < N ∧
          GapPos p (fun s a => b s + w1 s * w2 a) lam (xstar p γ) s m (s (m + 1))) →
        (∃ a1 ∈ Imid (fun s a => b s + w1 s * w2 a) (xstar p γ) N s m,
          ∃ a2 ∈ Imid (fun s a => b s + w1 s * w2 a) (xstar p γ) N s m, a1 < a2 ∧
            StrictAntiOn (prodSS p (fun s a => b s + w1 s * w2 a) γ lam μ N s)
              (Set.Icc a1 a2)) ∧
        (b (s (m + 1)) + w1 (s (m + 1)) * w2 0 ≤ xstar p γ →
          IncThenDec (prodSS p (fun s a => b s + w1 s * w2 a) γ lam μ N s)
            (Imid (fun s a => b s + w1 s * w2 a) (xstar p γ) N s m))) ∧
      ((m = 0 ∨ m = N ∨ (1 ≤ m ∧ m < N ∧
          GapNeg p (fun s a => b s + w1 s * w2 a) lam (xstar p γ) s m (s (m + 1)))) →
        MonotoneOn (prodSS p (fun s a => b s + w1 s * w2 a) γ lam μ N s)
          (Imid (fun s a => b s + w1 s * w2 a) (xstar p γ) N s m)) := by
  set xs := xstar p γ with hxs
  have hBC := BC_mono hb hw1 hS
  have hBnn : ∀ i, 1 ≤ i → i ≤ N → 0 ≤ b (s i) := fun i hi hiN =>
    hb.nonneg _ (hap_skill_nonneg hS hi hiN)
  have hCpos : ∀ i, 1 ≤ i → i ≤ N → 0 < w1 (s i) := fun i hi hiN =>
    w1_pos hh hw1 (hap_skill_nonneg hS hi hiN)
  -- positive gap part
  have hA : ∃ μ1 : ℝ, 0 < μ1 ∧ ∀ μ : ℝ, μ1 < μ →
      (Imid (fun s a => b s + w1 s * w2 a) xs N s m).Nonempty → 1 ≤ m → m < N →
      GapPos p (fun s a => b s + w1 s * w2 a) lam xs s m (s (m + 1)) →
        (∃ a1 ∈ Imid (fun s a => b s + w1 s * w2 a) xs N s m,
          ∃ a2 ∈ Imid (fun s a => b s + w1 s * w2 a) xs N s m, a1 < a2 ∧
            StrictAntiOn (prodSS p (fun s a => b s + w1 s * w2 a) γ lam μ N s)
              (Set.Icc a1 a2)) ∧
        (b (s (m + 1)) + w1 (s (m + 1)) * w2 0 ≤ xs →
          IncThenDec (prodSS p (fun s a => b s + w1 s * w2 a) γ lam μ N s)
            (Imid (fun s a => b s + w1 s * w2 a) xs N s m)) := by
    by_cases hc : (Imid (fun s a => b s + w1 s * w2 a) xs N s m).Nonempty ∧ 1 ≤ m ∧ m < N ∧
        GapPos p (fun s a => b s + w1 s * w2 a) lam xs s m (s (m + 1))
    · obtain ⟨hI, hm1, hmN, g0, hg0, hq, hΔ⟩ := hc
      obtain ⟨aL, haL0, haLg, hIiff, haLiff, haLeq⟩ := aL_exists hh hw2 hS hm1 hmN hI hg0
      have hX0 := (X0R_sign hγ hp hh hb hw1 hw2 hlam hS hm1 hmN hg0 hq).1 hΔ
      obtain ⟨δ1, hδ1, hδ1'⟩ := small_pos (X := fun u => -Xfun p lam xs (fun i => b (s i))
        (fun i => w1 (s i)) N m (w2 g0) u) (Xfun_continuous _ _ _ _ _ _ _ _).neg.continuousAt
        (by linarith)
      have hx : 0 < xs := by
        obtain ⟨a0, ha0⟩ := hI
        unfold Imid at ha0
        rw [if_neg (by omega), if_neg (by omega)] at ha0
        have := hh.nonneg (s m) a0 (hap_skill_nonneg hS hm1 hmN.le) ha0.1
        try simp only at this
        linarith [ha0.2.1]
      have hL : ∃ δ2 : ℝ, 0 < δ2 ∧ (b (s (m + 1)) + w1 (s (m + 1)) * w2 0 ≤ xs →
          ∀ u, 0 < u → u < δ2 →
            0 < Xfun p lam xs (fun i => b (s i)) (fun i => w1 (s i)) N m (w2 aL) u) := by
        by_cases hcond : b (s (m + 1)) + w1 (s (m + 1)) * w2 0 ≤ xs
        · have heq := haLeq hcond
          have hR : b (s m) + w1 (s m) * w2 g0 ≤ xs := le_of_eq hg0.2
          have hw2s := w2_strict hh hw1 hS
          have htLR : w2 aL ≤ w2 g0 := hw2s.monotoneOn (mem_Ici.2 haL0) (mem_Ici.2 hg0.1) haLg.le
          have hA1 := Ak_pos (B := fun i => b (s i)) (C := fun i => w1 (s i)) (tR := w2 g0) hlam hmN
            hBC hCpos hR (k := 1) le_rfl (hw2.nonneg aL haL0) htLR
          have hX0L : 0 < Xfun p lam xs (fun i => b (s i)) (fun i => w1 (s i)) N m (w2 aL) 0 := by
            rw [Xfun_zero hm1 hmN]
            try simp only
            rw [heq, sub_self, zero_mul, sub_zero, hxs, deriv_p_xstar hp hx]
            exact mul_pos (mul_pos hγ (hCpos (m + 1) (by omega) (by omega))) hA1
          obtain ⟨δ2, hδ2, hδ2'⟩ := small_pos (Xfun_continuous _ _ _ _ _ _ _ _).continuousAt hX0L
          exact ⟨δ2, hδ2, fun _ => hδ2'⟩
        · exact ⟨1, one_pos, fun h => absurd h hcond⟩
      obtain ⟨δ2, hδ2, hδ2'⟩ := hL
      refine ⟨1 / δ1 + 1 / δ2, by positivity, ?_⟩
      intro μ hμ _ _ _ _
      have hμ1 : 1 / δ1 < μ := by have : 0 < 1 / δ2 := by positivity
                                  linarith
      have hμ2 : 1 / δ2 < μ := by have : 0 < 1 / δ1 := by positivity
                                  linarith
      have hμ0 : 0 < μ := lt_trans (by positivity) hμ1
      have hu0 : 0 < 1 / μ := by positivity
      obtain ⟨τ, hτ, hmono, hanti, hE1, _, hE3⟩ :=
        core_shape hγ hp hh hb hw1 hw2 hlam hS hm1 hmN hg0 haL0 haLg haLiff hμ0
      have hτg : τ < g0 := hE1 (by have := hδ1' (1 / μ) hu0 (one_div_lt_of_gt hδ1 hμ1); linarith)
      have hτI : τ ∈ Imid (fun s a => b s + w1 s * w2 a) xs N s m := (hIiff τ).2 ⟨hτ.1, hτg⟩
      constructor
      · refine ⟨τ, hτI, (τ + g0) / 2, (hIiff _).2 ⟨by linarith [hτ.1], by linarith⟩, by linarith, ?_⟩
        exact hanti.mono (Icc_subset_Icc le_rfl (by linarith))
      · intro hcond
        have haLτ : aL < τ := hE3 (hδ2' hcond (1 / μ) hu0 (one_div_lt_of_gt hδ2 hμ2))
        refine ⟨τ, hτI, ⟨aL, (hIiff aL).2 ⟨le_rfl, haLg⟩, haLτ⟩, ?_, ?_⟩
        · exact hmono.mono (fun a ha => ⟨((hIiff a).1 ha.1).1, ha.2⟩)
        · exact hanti.mono (fun a ha => ⟨ha.2, ((hIiff a).1 ha.1).2.le⟩)
    · exact ⟨1, one_pos, fun μ _ hI hm1 hmN hgp => absurd ⟨hI, hm1, hmN, hgp⟩ hc⟩
  -- negative gap part
  have hB : ∃ μ2 : ℝ, 0 < μ2 ∧ ∀ μ : ℝ, μ2 < μ →
      (Imid (fun s a => b s + w1 s * w2 a) xs N s m).Nonempty → 1 ≤ m → m < N →
      GapNeg p (fun s a => b s + w1 s * w2 a) lam xs s m (s (m + 1)) →
        MonotoneOn (prodSS p (fun s a => b s + w1 s * w2 a) γ lam μ N s)
          (Imid (fun s a => b s + w1 s * w2 a) xs N s m) := by
    by_cases hc : (Imid (fun s a => b s + w1 s * w2 a) xs N s m).Nonempty ∧ 1 ≤ m ∧ m < N ∧
        GapNeg p (fun s a => b s + w1 s * w2 a) lam xs s m (s (m + 1))
    · obtain ⟨hI, hm1, hmN, g0, hg0, hq, hΔ⟩ := hc
      obtain ⟨aL, haL0, haLg, hIiff, haLiff, _⟩ := aL_exists hh hw2 hS hm1 hmN hI hg0
      have hX0 := (X0R_sign hγ hp hh hb hw1 hw2 hlam hS hm1 hmN hg0 hq).2 hΔ
      obtain ⟨δ3, hδ3, hδ3'⟩ := small_pos (Xfun_continuous _ _ _ _ _ _ _ _).continuousAt hX0
      refine ⟨1 / δ3, by positivity, ?_⟩
      intro μ hμ _ _ _ _
      have hμ0 : 0 < μ := lt_trans (by positivity) hμ
      have hu0 : 0 < 1 / μ := by positivity
      obtain ⟨τ, hτ, hmono, _, _, hE2, _⟩ :=
        core_shape hγ hp hh hb hw1 hw2 hlam hS hm1 hmN hg0 haL0 haLg haLiff hμ0
      have hτg : τ = g0 := hE2 (hδ3' (1 / μ) hu0 (one_div_lt_of_gt hδ3 hμ))
      rw [hτg] at hmono
      exact hmono.monotoneOn.mono (fun a ha => ⟨((hIiff a).1 ha).1, ((hIiff a).1 ha).2.le⟩)
    · exact ⟨1, one_pos, fun μ _ hI hm1 hmN hgn => absurd ⟨hI, hm1, hmN, hgn⟩ hc⟩
  obtain ⟨μ1, hμ1, hA'⟩ := hA
  obtain ⟨μ2, hμ2, hB'⟩ := hB
  refine ⟨μ1 + μ2, by linarith, ?_⟩
  intro μ hμ _ hI
  have hμ0 : 0 < μ := by linarith
  constructor
  · rintro ⟨hm1, hmN, hgp⟩
    exact hA' μ (by linarith) hI hm1 hmN hgp
  · rintro (h0 | hN | ⟨hm1, hmN, hgn⟩)
    · subst h0; exact mono_m0 hp hh hlam hS hμ0
    · subst hN; exact mono_mN hp hh hlam hS hμ0
    · exact hB' μ (by linarith) hI hm1 hmN hgn

end final

end HumanAIProd

open HumanAIProd Set

theorem solution (p b w1 w2 lam : ℝ → ℝ) (γ : ℝ) (N : ℕ) (s : ℕ → ℝ) (hγ : 0 < γ)
    (hp : IsProductionFn p γ) (hh : IsInteraction (fun s a => b s + w1 s * w2 a))
    (hb : IsFactor b) (hw1 : IsFactor w1) (hw2 : IsFactor w2)
    (hlam : IsTransition lam) (hS : IsSkillSet N s) :
    ∃ μbar : ℝ, 0 < μbar ∧ ∀ μ : ℝ, μbar < μ → ∀ m : ℕ, m ≤ N →
      (Imid (fun s a => b s + w1 s * w2 a) (xstar p γ) N s m).Nonempty →
      ((1 ≤ m ∧ m < N ∧
          GapPos p (fun s a => b s + w1 s * w2 a) lam (xstar p γ) s m (s (m + 1))) →
        (∃ a1 ∈ Imid (fun s a => b s + w1 s * w2 a) (xstar p γ) N s m,
          ∃ a2 ∈ Imid (fun s a => b s + w1 s * w2 a) (xstar p γ) N s m, a1 < a2 ∧
            StrictAntiOn (prodSS p (fun s a => b s + w1 s * w2 a) γ lam μ N s)
              (Set.Icc a1 a2)) ∧
        (b (s (m + 1)) + w1 (s (m + 1)) * w2 0 ≤ xstar p γ →
          IncThenDec (prodSS p (fun s a => b s + w1 s * w2 a) γ lam μ N s)
            (Imid (fun s a => b s + w1 s * w2 a) (xstar p γ) N s m))) ∧
      ((m = 0 ∨ m = N ∨ (1 ≤ m ∧ m < N ∧
          GapNeg p (fun s a => b s + w1 s * w2 a) lam (xstar p γ) s m (s (m + 1)))) →
        MonotoneOn (prodSS p (fun s a => b s + w1 s * w2 a) γ lam μ N s)
          (Imid (fun s a => b s + w1 s * w2 a) (xstar p γ) N s m)) := by
  have hper := fun m => per_m hγ hp hh hb hw1 hw2 hlam hS m
  choose f hf0 hf using hper
  refine ⟨∑ m ∈ Finset.range (N + 1), f m,
    Finset.sum_pos (fun m _ => hf0 m) ⟨0, Finset.mem_range.2 (by omega)⟩, ?_⟩
  intro μ hμ m hm hI
  have hle : f m ≤ ∑ m ∈ Finset.range (N + 1), f m :=
    Finset.single_le_sum (fun i _ => (hf0 i).le) (Finset.mem_range.2 (by omega))
  exact hf m μ (by linarith) hm hI
