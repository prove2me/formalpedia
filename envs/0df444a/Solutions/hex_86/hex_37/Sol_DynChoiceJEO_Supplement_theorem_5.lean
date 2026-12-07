-- Prove2me | solution 1 for DynChoiceJEO.Supplement.theorem_5
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T02:07:16.536826+00:00
-- url     : https://prove2.me/submissions/c6ebc2b0-49d7-43da-83bf-d0139c6abedb

import Mathlib
import Definitions.hex_84.hex_38.Def_ModernOnlineLearning_OMD_Defs
import Definitions.hex_57.hex_02.Def_DynChoiceJEO_Supplement_weightedRegretAgainst

open DynChoiceJEO
open DynChoiceJEO.Supplement

/-- **Theorem 5 (corrected: the update includes `θ_{t+1}αω`): follow-the-leader.**
Ho-Nguyen & Kılınç-Karzan, *Dynamic Data-Driven Estimation of Non-Parametric Choice Models*,
arXiv:1702.05702v5, Theorem 5, p.16: "Suppose that Z satisfies Assumption 3(a), and that for all t ∈ [T],
Assumption 4 holds for h_t, and Assumption 2 holds for h_t − αω. Let θ_t = t for all t ∈ [T], and
compute z_1 ∈ arg min_{z∈Z} ω(z), z_{t+1} = arg min_{z∈Z} {(1/Θ_t) ∑_{s∈[t]} θ_s h_s(z)}.
Then (1/Θ_T) ∑ θ_t h_t(z_t) − min_{z∈Z} (1/Θ_T) ∑ θ_t h_t(z) ≤ 2G²/(α(T+1))."
Assumption 2, p.15: "There exists a G < ∞ such that for any z ∈ Z, ‖∇h(z)‖_* ≤ G."
Assumption 3, p.15: "There exists a convex function ω : Z → ℝ satisfying: (a) for any z,z′ ∈ Z,
⟨∇ω(z) − ∇ω(z′), z − z′⟩ ≥ ‖z − z′‖²."
Assumption 4, p.15: "Let ω : Z → ℝ be a function satisfying Assumption 3(a). There exists α > 0
such that the function h − αω is convex."

**Correction** The printed update is false: on `Z = [-1,1]` take `ω(z) = z²/2`, `α = 1`, `T = 2`,
`h_1(z) = z²/2 + z`, `h_2(z) = z²/2 - z`, `G = 1`; it gives `z_2 = -1` and regret `19/18 > 2/3`.
The proof (p.ec2, PDF 24) applies Shalev-Shwartz and Kakade to `ℓ_t = θ_tαω + θ_t(h_t − αω)` with
the denominator `α ∑_{s∈[t]} θ_s`, so round `t`'s regularizer `θ_tαω` is already in the objective
that `z_t` minimizes. The corrected update is therefore that `z_{t+1}` minimizes
`θ_{t+1}αω + ∑_{s∈[t]} θ_s h_s` on `Z`; the constant is unchanged and no instance is excluded.

**Formalization Note** `Z` lives in a finite-dimensional real normed space `E` with an arbitrary norm. A
(sub)gradient is a continuous linear functional, `⟨g, v⟩` is `g v`, and `‖g‖_*` is the operator
norm `sup {g v : ‖v‖ ≤ 1}` (the paper's p.6 prints "min" and "‖x‖ ≤ 1", a misprint). Functions on
`Z` are total functions on `E` of which only the values on `Z` are used. Rounds are `t = 1, …, T`
(index `0` unused); each argmin is membership in `Z` plus `IsMinOn`, with no uniqueness, and only
`z_1, …, z_T` are constrained. The regret bound is stated against every comparator `u ∈ Z`, which
is the bound on (14). The losses are arbitrary, so they may depend on the iterates.
`θ_t = t`. `∇ω` is any subgradient selection of `ω` on `Z` satisfying Assumption 3(a), and
`∇(h_t − αω)` is any subgradient selection of `h_t − αω` on `Z` bounded by `G`. `α`, `ω`, `G` are
common to all rounds. Convexity of `Z` is part of `ConvexOn ℝ Z ω`; convexity of each `h_t`
follows from that of `h_t - αω` and `ω`. -/
theorem solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (Z : Set E) (ω : E → ℝ) (hω : ConvexOn ℝ Z ω) (gω : E → E →L[ℝ] ℝ)
    (hgω : ∀ w ∈ Z, ModernOnlineLearning.OMD.IsSubgradientOn Z ω w (gω w))
    (hωa : ∀ z ∈ Z, ∀ z' ∈ Z, ‖z - z'‖ ^ 2 ≤ (gω z - gω z') (z - z'))
    (T : ℕ) (hT : 1 ≤ T) (α : ℝ) (hα : 0 < α)
    (h : ℕ → E → ℝ) (hrel : ∀ t ∈ Finset.Icc 1 T, ConvexOn ℝ Z (fun w => h t w - α * ω w))
    (gφ : ℕ → E → E →L[ℝ] ℝ)
    (hgφ : ∀ t ∈ Finset.Icc 1 T, ∀ w ∈ Z,
      ModernOnlineLearning.OMD.IsSubgradientOn Z (fun v => h t v - α * ω v) w (gφ t w))
    (G : ℝ) (hgφG : ∀ t ∈ Finset.Icc 1 T, ∀ w ∈ Z, ‖gφ t w‖ ≤ G)
    (z : ℕ → E) (hz : ∀ t ∈ Finset.Icc 1 T, z t ∈ Z) (hz1 : IsMinOn ω Z (z 1))
    (hstep : ∀ t ∈ Finset.Ico 1 T,
      IsMinOn (fun w => ((t : ℝ) + 1) * α * ω w + ∑ s ∈ Finset.Icc 1 t, (s : ℝ) * h s w)
        Z (z (t + 1))) :
    ∀ u ∈ Z, weightedRegretAgainst T (fun t => (t : ℝ)) h z u ≤
      2 * G ^ 2 / (α * ((T : ℝ) + 1)) := by
        intro u hu
        have hZ : Convex ℝ Z := hω.1
        have hlim : ∀ a b : ℝ, (∀ k : ℕ, b ≤ a + b * (1/2:ℝ)^k) → b ≤ a := by
          intro a b hk
          have ht : Filter.Tendsto (fun k : ℕ => a + b * (1/2:ℝ)^k) Filter.atTop (nhds (a + b * 0)) :=
            tendsto_const_nhds.add (tendsto_const_nhds.mul
              (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)))
          rw [mul_zero, add_zero] at ht
          exact ge_of_tendsto' ht hk
        have hSSI0 : ∀ k : ℕ, ∀ x ∈ Z, ∀ y ∈ Z,
            ω x + gω x (y - x) + (1/2 - (1/2:ℝ)^(k+1)) * ‖y - x‖^2 ≤ ω y := by
          intro k
          induction k with
          | zero =>
            intro x hx y hy
            have := hgω x hx y hy
            norm_num
            simp only [map_sub] at this ⊢
            linarith
          | succ k ih =>
            intro x hx y hy
            obtain ⟨m, hm⟩ : ∃ m : E, m = (1/2:ℝ) • x + (1/2:ℝ) • y := ⟨_, rfl⟩
            have hmZ : m ∈ Z := hm ▸ hZ hx hy (by norm_num) (by norm_num) (by norm_num)
            have e1 : y - m = (1/2:ℝ) • (y - x) := by rw [hm]; module
            have e2 : m - x = (1/2:ℝ) • (y - x) := by rw [hm]; module
            have h1 := ih m hmZ y hy
            have h2 := ih x hx m hmZ
            have h3 := hωa m hmZ x hx
            rw [e1] at h1
            rw [e2] at h2 h3
            simp only [map_smul, smul_eq_mul, norm_smul, ContinuousLinearMap.sub_apply] at h1 h2 h3
            norm_num at h1 h2 h3
            have hp : (1/2:ℝ)^(k+1+1) = (1/2:ℝ)^(k+1) * (1/2) := pow_succ _ _
            rw [hp]
            simp only [map_sub]
            nlinarith
        have hSSI : ∀ x ∈ Z, ∀ y ∈ Z, ω x + gω x (y - x) + 1/2 * ‖y - x‖^2 ≤ ω y := by
          intro x hx y hy
          have := hlim (ω y - ω x - gω x (y - x)) (1/2 * ‖y - x‖^2) (fun k => by
            have := hSSI0 k x hx y hy
            rw [pow_succ] at this
            nlinarith)
          linarith
        have hSC : ∀ x ∈ Z, ∀ y ∈ Z, ∀ l : ℝ, 0 ≤ l → l ≤ 1 →
            ω ((1-l) • x + l • y) ≤ (1-l) * ω x + l * ω y - l*(1-l)/2 * ‖y - x‖^2 := by
          intro x hx y hy l hl0 hl1
          have hw : (1-l) • x + l • y ∈ Z := hZ hx hy (by linarith) hl0 (by ring)
          have e1 : x - ((1-l) • x + l • y) = (-l) • (y - x) := by module
          have e2 : y - ((1-l) • x + l • y) = (1-l) • (y - x) := by module
          have h1 := hSSI _ hw x hx
          have h2 := hSSI _ hw y hy
          rw [e1] at h1
          rw [e2] at h2
          simp only [map_smul, smul_eq_mul, norm_smul, Real.norm_eq_abs, abs_neg,
            abs_of_nonneg hl0, abs_of_nonneg (by linarith : (0:ℝ) ≤ 1 - l)] at h1 h2
          nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0:ℝ) ≤ 1 - l),
            mul_le_mul_of_nonneg_left h2 hl0]
        have hgauss : ∀ m : ℕ, ∑ s ∈ Finset.Icc 1 m, (s:ℝ) = (m:ℝ) * ((m:ℝ) + 1) / 2 := by
          intro m
          induction m with
          | zero => simp
          | succ m ih =>
            rw [Finset.sum_Icc_succ_top (by omega), ih]
            push_cast; ring
        obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : ℕ → E → ℝ, ∀ m w,
            Ψ m w = ((m:ℝ) + 1) * α * ω w + ∑ s ∈ Finset.Icc 1 m, (s:ℝ) * h s w := ⟨_, fun _ _ => rfl⟩
        have hmin : ∀ m, m < T → ∀ w ∈ Z, Ψ m (z (m+1)) ≤ Ψ m w := by
          intro m hm w hw
          rcases Nat.eq_zero_or_pos m with h0 | h0
          · subst h0
            rw [hΨ, hΨ]
            have := hz1 hw
            simp only [Set.mem_setOf_eq] at this
            simp
            nlinarith
          · have := hstep m (Finset.mem_Ico.2 ⟨h0, hm⟩) hw
            simp only [Set.mem_setOf_eq] at this
            rw [hΨ, hΨ]; exact this
        have hΨSC : ∀ m, m < T → ∀ x ∈ Z, ∀ y ∈ Z, ∀ l : ℝ, 0 ≤ l → l ≤ 1 →
            Ψ m ((1-l) • x + l • y) ≤ (1-l) * Ψ m x + l * Ψ m y
              - l*(1-l)/2 * α * (((m:ℝ)+1) + ∑ s ∈ Finset.Icc 1 m, (s:ℝ)) * ‖y - x‖^2 := by
          intro m hm x hx y hy l hl0 hl1
          have hsc := hSC x hx y hy l hl0 hl1
          have hs : ∀ s ∈ Finset.Icc 1 m, (s:ℝ) * h s ((1-l) • x + l • y) ≤
              (1-l) * ((s:ℝ) * h s x) + l * ((s:ℝ) * h s y) - (l*(1-l)/2 * α * ‖y - x‖^2) * (s:ℝ) := by
            intro s hs'
            have hsT : s ∈ Finset.Icc 1 T := by
              simp only [Finset.mem_Icc] at hs' ⊢; omega
            have hc := (hrel s hsT).2 hx hy (by linarith : (0:ℝ) ≤ 1 - l) hl0 (by ring)
            simp only [smul_eq_mul] at hc
            have hs0 : (0:ℝ) ≤ s := by positivity
            have : h s ((1-l) • x + l • y) ≤ (1-l) * h s x + l * h s y - l*(1-l)/2 * α * ‖y - x‖^2 := by
              nlinarith [mul_le_mul_of_nonneg_left hsc hα.le]
            nlinarith [mul_le_mul_of_nonneg_left this hs0]
          have hsum := Finset.sum_le_sum hs
          rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            ← Finset.mul_sum] at hsum
          rw [hΨ, hΨ, hΨ]
          have hm0 : (0:ℝ) ≤ ((m:ℝ)+1) * α := by positivity
          nlinarith [mul_le_mul_of_nonneg_left hsc hm0]
        have hQG : ∀ m, m < T → ∀ u ∈ Z,
            Ψ m (z (m+1)) + α * ((m:ℝ)+1) * ((m:ℝ)+2) / 4 * ‖u - z (m+1)‖^2 ≤ Ψ m u := by
          intro m hm u hu
          have hzm : z (m+1) ∈ Z := hz _ (by simp only [Finset.mem_Icc]; omega)
          have key := hlim (Ψ m u - Ψ m (z (m+1))) (α * ((m:ℝ)+1) * ((m:ℝ)+2) / 4 * ‖u - z (m+1)‖^2)
            (fun k => by
              have hl0 : (0:ℝ) < (1/2:ℝ)^k := by positivity
              have hl1 : (1/2:ℝ)^k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
              have h1 := hΨSC m hm _ hzm u hu ((1/2:ℝ)^k) hl0.le hl1
              have hw : (1 - (1/2:ℝ)^k) • z (m+1) + (1/2:ℝ)^k • u ∈ Z :=
                hZ hzm hu (by linarith) hl0.le (by ring)
              have h2 := hmin m hm _ hw
              rw [hgauss] at h1
              have h3 : (1/2:ℝ)^k * ((1 - (1/2:ℝ)^k) * (α * ((m:ℝ)+1) * ((m:ℝ)+2) / 4 * ‖u - z (m+1)‖^2))
                  ≤ (1/2:ℝ)^k * (Ψ m u - Ψ m (z (m+1))) := by
                nlinarith
              have h4 := le_of_mul_le_mul_left h3 hl0
              nlinarith)
          linarith
        have hGL : ∀ n ∈ Finset.Icc 1 T, ∀ a ∈ Z, ∀ b ∈ Z,
            (n:ℝ) * ((h n a - α * ω a) - (h n b - α * ω b)) - α * (n:ℝ) * ((n:ℝ)+1) / 4 * ‖b - a‖^2
              ≤ G^2/α := by
          intro n hn a ha b hb
          have hg := hgφ n hn a ha b hb
          simp only at hg
          have hnorm : -(gφ n a (b - a)) ≤ G * ‖b - a‖ := by
            calc -(gφ n a (b - a)) ≤ |gφ n a (b - a)| := neg_le_abs _
              _ = ‖gφ n a (b - a)‖ := (Real.norm_eq_abs _).symm
              _ ≤ ‖gφ n a‖ * ‖b - a‖ := (gφ n a).le_opNorm _
              _ ≤ G * ‖b - a‖ := mul_le_mul_of_nonneg_right (hgφG n hn a ha) (norm_nonneg _)
          have hX : (h n a - α * ω a) - (h n b - α * ω b) ≤ G * ‖b - a‖ := by linarith
          have hn0 : (0:ℝ) ≤ n := by positivity
          have hnX := mul_le_mul_of_nonneg_left hX hn0
          rw [le_div_iff₀ hα]
          nlinarith [sq_nonneg (α * n * ‖b - a‖ / 2 - G), mul_le_mul_of_nonneg_left hnX hα.le,
            mul_nonneg (mul_nonneg (sq_nonneg α) hn0) (sq_nonneg ‖b - a‖)]
        have hR : ∀ m, m < T → ∀ u ∈ Z,
            ∑ t ∈ Finset.Icc 1 (m+1), (t:ℝ) * h t (z t) ≤ Ψ m u
              + ((m:ℝ)+1) * (h (m+1) (z (m+1)) - α * ω (z (m+1)))
              - α * ((m:ℝ)+1) * ((m:ℝ)+2) / 4 * ‖u - z (m+1)‖^2 + (m:ℝ) * (G^2/α) := by
          intro m
          induction m with
          | zero =>
            intro _ u hu
            have hq := hQG 0 (by omega) u hu
            rw [hΨ, hΨ] at hq
            rw [hΨ]
            have he : Finset.Icc 1 0 = (∅ : Finset ℕ) := rfl
            simp only [he, Finset.sum_empty, zero_add, Finset.Icc_self, Finset.sum_singleton] at hq ⊢
            push_cast at hq ⊢
            linarith
          | succ m ih =>
            intro hm u hu
            have ih' := ih (by omega) (z (m+1+1)) (hz _ (by simp only [Finset.mem_Icc]; omega))
            have hsum : ∑ t ∈ Finset.Icc 1 (m+1+1), (t:ℝ) * h t (z t)
                = ∑ t ∈ Finset.Icc 1 (m+1), (t:ℝ) * h t (z t) + ((m+1+1 : ℕ):ℝ) * h (m+1+1) (z (m+1+1)) :=
              Finset.sum_Icc_succ_top (by omega) _
            have hrelΨ : ∀ w, Ψ (m+1) w = Ψ m w + α * ω w + ((m:ℝ)+1) * h (m+1) w := by
              intro w
              rw [hΨ, hΨ, Finset.sum_Icc_succ_top (by omega)]
              push_cast; ring
            have hq := hQG (m+1) hm u hu
            have hg := hGL (m+1) (by simp only [Finset.mem_Icc]; omega) (z (m+1))
              (hz _ (by simp only [Finset.mem_Icc]; omega)) (z (m+1+1))
              (hz _ (by simp only [Finset.mem_Icc]; omega))
            rw [hrelΨ (z (m+1+1))] at hq
            rw [hsum]
            push_cast at hq hg ih' ⊢
            linarith
        obtain ⟨m, rfl⟩ : ∃ m, T = m + 1 := ⟨T - 1, by omega⟩
        have hfin := hR m (by omega) u hu
        have hsu : ∑ t ∈ Finset.Icc 1 (m+1), (t:ℝ) * h t u
            = Ψ m u + ((m:ℝ)+1) * (h (m+1) u - α * ω u) := by
          rw [hΨ, Finset.sum_Icc_succ_top (by omega)]
          push_cast; ring
        have hg := hGL (m+1) (by simp only [Finset.mem_Icc]; omega) (z (m+1))
          (hz _ (by simp only [Finset.mem_Icc]; omega)) u hu
        push_cast at hg
        have hdiff : ∑ t ∈ Finset.Icc 1 (m+1), (t:ℝ) * h t (z t) - ∑ t ∈ Finset.Icc 1 (m+1), (t:ℝ) * h t u
            ≤ ((m:ℝ)+1) * (G^2/α) := by
          rw [hsu]; linarith
        have hΘ := hgauss (m+1)
        push_cast at hΘ
        unfold weightedRegretAgainst
        simp only []
        rw [hΘ, ← mul_sub]
        have hpos : (0:ℝ) < ((m:ℝ)+1) * ((m:ℝ)+1+1) / 2 := by positivity
        calc (((m:ℝ)+1) * ((m:ℝ)+1+1) / 2)⁻¹ *
              (∑ t ∈ Finset.Icc 1 (m+1), (t:ℝ) * h t (z t) - ∑ t ∈ Finset.Icc 1 (m+1), (t:ℝ) * h t u)
            ≤ (((m:ℝ)+1) * ((m:ℝ)+1+1) / 2)⁻¹ * (((m:ℝ)+1) * (G^2/α)) :=
              mul_le_mul_of_nonneg_left hdiff (inv_nonneg.2 hpos.le)
          _ = 2 * G ^ 2 / (α * (((m+1:ℕ):ℝ) + 1)) := by
              push_cast
              field_simp
