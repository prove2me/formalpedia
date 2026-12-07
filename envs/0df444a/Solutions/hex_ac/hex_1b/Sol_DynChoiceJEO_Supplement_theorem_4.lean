-- Prove2me | solution 1 for DynChoiceJEO.Supplement.theorem_4
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T02:07:01.319727+00:00
-- url     : https://prove2.me/submissions/dab5cd24-5c61-4dee-abfb-cd586f1180f4

import Mathlib
import Definitions.hex_84.hex_38.Def_ModernOnlineLearning_OMD_Defs
import Definitions.hex_57.hex_02.Def_DynChoiceJEO_Supplement_weightedRegretAgainst
import Definitions.hex_6d.hex_91.Def_DynChoiceJEO_Supplement_IsDirectionalGradientOn

open DynChoiceJEO
open DynChoiceJEO.Supplement

/-- **Theorem 4 (corrected: `∇ω` is the directional derivative of `ω` along `Z`): online mirror
descent under relative strong convexity.**
Ho-Nguyen & Kılınç-Karzan, *Dynamic Data-Driven Estimation of Non-Parametric Choice Models*,
arXiv:1702.05702v5, Theorem 4, p.15: "Suppose that Z satisfies Assumption 3(a), and that for all t ∈ [T],
Assumptions 2 and 4 hold for h_t. Let θ_t = t for all t ∈ [T], and compute
z_1 ∈ arg min_{z∈Z} ω(z), z_{t+1} = arg min_{z∈Z} {⟨(2/(α(θ_t + 1)))∇h_t(z_t) − ∇ω(z_t), z⟩ + ω(z)}.
Then (1/Θ_T) ∑ θ_t h_t(z_t) − min_{z∈Z} (1/Θ_T) ∑ θ_t h_t(z) ≤ 2G²/(α(T+1))."
Assumption 2, p.15: "There exists a G < ∞ such that for any z ∈ Z, ‖∇h(z)‖_* ≤ G."
Assumption 3, p.15: "There exists a convex function ω : Z → ℝ satisfying: (a) for any z,z′ ∈ Z,
⟨∇ω(z) − ∇ω(z′), z − z′⟩ ≥ ‖z − z′‖²."
Assumption 4, p.15: "Let ω : Z → ℝ be a function satisfying Assumption 3(a). There exists α > 0
such that the function h − αω is convex."

**Correction** The paper lets `∇ω(z)` be any subgradient (p.6). The statement is then false:
on `Z = [-1,1]` take `ω(z) = z²/2 + |z|`, `∇ω(0) = -1`, `α = 1`, `h_t(z) = ω(z) - 2z`,
`∇h_t(0) = -1`, `G = 4`, `T = 64`; every `z_t` is `0` and the regret `1/2` exceeds `32/65`. The
hypothesis `hgω` repairs this by requiring `∇ω(z)` to give the one-sided derivative of `ω` along
`Z`, as a gradient does. It excludes `ω` with a kink where the selection is not this derivative.
For convex `ω` it implies that `∇ω(z)` is a subgradient on `Z`.

**Formalization Note** `Z` lives in a finite-dimensional real normed space `E` with an arbitrary norm. A
(sub)gradient is a continuous linear functional, `⟨g, v⟩` is `g v`, and `‖g‖_*` is the operator
norm `sup {g v : ‖v‖ ≤ 1}` (the paper's p.6 prints "min" and "‖x‖ ≤ 1", a misprint). Functions on
`Z` are total functions on `E` of which only the values on `Z` are used. Rounds are `t = 1, …, T`
(index `0` unused); each argmin is membership in `Z` plus `IsMinOn`, with no uniqueness, and only
`z_1, …, z_T` are constrained. The regret bound is stated against every comparator `u ∈ Z`, which
is the bound on (14). The losses are arbitrary, so they may depend on the iterates.
`θ_t = t`, and the step carries no further factor `θ_t`. `α`, `ω`, `G` are common to all rounds.
Convexity of `Z` is part of `ConvexOn ℝ Z ω`; convexity of each `h_t` follows from that of
`h_t - αω` and `ω`. -/
theorem solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (Z : Set E) (ω : E → ℝ) (hω : ConvexOn ℝ Z ω) (gω : E → E →L[ℝ] ℝ)
    (hgω : IsDirectionalGradientOn Z ω gω)
    (hωa : ∀ z ∈ Z, ∀ z' ∈ Z, ‖z - z'‖ ^ 2 ≤ (gω z - gω z') (z - z'))
    (T : ℕ) (hT : 1 ≤ T) (α : ℝ) (hα : 0 < α)
    (h : ℕ → E → ℝ) (hrel : ∀ t ∈ Finset.Icc 1 T, ConvexOn ℝ Z (fun w => h t w - α * ω w))
    (gh : ℕ → E → E →L[ℝ] ℝ)
    (hgh : ∀ t ∈ Finset.Icc 1 T, ∀ w ∈ Z,
      ModernOnlineLearning.OMD.IsSubgradientOn Z (h t) w (gh t w))
    (G : ℝ) (hghG : ∀ t ∈ Finset.Icc 1 T, ∀ w ∈ Z, ‖gh t w‖ ≤ G)
    (z : ℕ → E) (hz : ∀ t ∈ Finset.Icc 1 T, z t ∈ Z) (hz1 : IsMinOn ω Z (z 1))
    (hstep : ∀ t ∈ Finset.Ico 1 T,
      IsMinOn (fun w => ((2 / (α * ((t : ℝ) + 1))) • gh t (z t) - gω (z t)) w + ω w)
        Z (z (t + 1))) :
    ∀ u ∈ Z, weightedRegretAgainst T (fun t => (t : ℝ)) h z u ≤
      2 * G ^ 2 / (α * ((T : ℝ) + 1)) := by
        intro u hu
        have hZ : Convex ℝ Z := hω.1
        have hlim : ∀ a ∈ Z, ∀ b ∈ Z, Filter.Tendsto
            (fun s : ℝ => s⁻¹ * (ω (a + s • (b - a)) - ω a))
            (nhdsWithin 0 (Set.Ioo 0 1)) (nhds (gω a (b - a))) := by
          intro a ha b hb
          have h1 := (hgω a ha b hb).mono Set.Ioo_subset_Icc_self
          rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)] at h1
          refine h1.congr' ?_
          filter_upwards with s
          simp [slope_def_field, div_eq_inv_mul]
        have hNB : (nhdsWithin (0:ℝ) (Set.Ioo 0 1)).NeBot := left_nhdsWithin_Ioo_neBot one_pos
        have hge : ∀ a ∈ Z, ∀ b ∈ Z, ∀ P : ℝ,
            (∀ s ∈ Set.Ioo (0:ℝ) 1, P ≤ s⁻¹ * (ω (a + s • (b - a)) - ω a)) → P ≤ gω a (b - a) := by
          intro a ha b hb P hP
          exact ge_of_tendsto (hlim a ha b hb) (eventually_nhdsWithin_of_forall hP)
        have hle : ∀ a ∈ Z, ∀ b ∈ Z, ∀ P : ℝ,
            (∀ s ∈ Set.Ioo (0:ℝ) 1, s⁻¹ * (ω (a + s • (b - a)) - ω a) ≤ P) → gω a (b - a) ≤ P := by
          intro a ha b hb P hP
          exact le_of_tendsto (hlim a ha b hb) (eventually_nhdsWithin_of_forall hP)
        have hcomb : ∀ a b : E, ∀ s : ℝ, (1 - s) • a + s • b = a + s • (b - a) := by
          intro a b s; simp only [sub_smul, smul_sub, one_smul]; abel
        have hmem : ∀ a ∈ Z, ∀ b ∈ Z, ∀ s ∈ Set.Ioo (0:ℝ) 1, a + s • (b - a) ∈ Z := by
          intro a ha b hb s hs
          exact hZ.add_smul_sub_mem ha hb ⟨hs.1.le, hs.2.le⟩
        have hsub : ∀ a ∈ Z, ∀ b ∈ Z, ω a + gω a (b - a) ≤ ω b := by
          intro a ha b hb
          have := hle a ha b hb (ω b - ω a) (by
            intro s hs
            have hc := hω.2 ha hb (by linarith [hs.2] : (0:ℝ) ≤ 1 - s) hs.1.le (by ring)
            rw [hcomb, smul_eq_mul, smul_eq_mul] at hc
            rw [inv_mul_le_iff₀ hs.1]
            nlinarith)
          linarith
        set D : E → E → ℝ := fun a b => ω a - ω b - gω b (a - b) with hDdef
        have hD0 : ∀ a ∈ Z, ∀ b ∈ Z, 0 ≤ D a b := by
          intro a ha b hb
          have := hsub b hb a ha
          simp only [hDdef]; linarith
        have hDn : ∀ n : ℕ, ∀ a ∈ Z, ∀ b ∈ Z, (1/2 - (1/2:ℝ)^(n+1)) * ‖a - b‖^2 ≤ D a b := by
          intro n
          induction n with
          | zero =>
            intro a ha b hb
            have := hD0 a ha b hb
            norm_num; exact this
          | succ n ih =>
            intro a ha b hb
            set m := b + (1/2:ℝ) • (a - b) with hm
            have hmZ : m ∈ Z := hmem b hb a ha (1/2) ⟨by norm_num, by norm_num⟩
            have hm1 : m - b = (1/2:ℝ) • (a - b) := by rw [hm]; abel
            have hm2 : a - m = (1/2:ℝ) • (a - b) := by
              rw [hm]; module
            have i1 := ih m hmZ b hb
            have i2 := ih a ha m hmZ
            have i3 := hωa m hmZ b hb
            simp only [hDdef] at i1 i2 ⊢
            rw [hm1] at i1 i3
            rw [hm2] at i2
            rw [norm_smul] at i1 i2 i3
            simp only [map_smul, ContinuousLinearMap.sub_apply, smul_eq_mul] at i1 i2 i3
            have hq : (1/2:ℝ)^(n+1+1) = (1/2)^(n+1) * (1/2) := pow_succ _ _
            rw [hq]
            have hn : ‖(1/2:ℝ)‖ = 1/2 := by norm_num
            rw [hn] at i1 i2 i3
            nlinarith
        have hDhalf : ∀ a ∈ Z, ∀ b ∈ Z, ‖a - b‖^2 / 2 ≤ D a b := by
          intro a ha b hb
          have ht : Filter.Tendsto (fun n : ℕ => (1/2 - (1/2:ℝ)^(n+1)) * ‖a - b‖^2) Filter.atTop
              (nhds ((1/2 - 0) * ‖a - b‖^2)) := by
            refine (tendsto_const_nhds.sub ?_).mul_const _
            exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
              (Filter.tendsto_add_atTop_nat 1)
          have := le_of_tendsto' ht (fun n => hDn n a ha b hb)
          linarith
        have hrelb : ∀ t ∈ Finset.Icc 1 T, ∀ w ∈ Z,
            h t w - h t u ≤ gh t w (w - u) - α * D u w := by
          intro t ht w hw
          set K := h t u - h t w - α * (ω u - ω w) with hK
          have := hge w hw u hu ((gh t w (u - w) - K) / α) (by
            intro s hs
            have hc := (hrel t ht).2 hw hu (by linarith [hs.2] : (0:ℝ) ≤ 1 - s) hs.1.le (by ring)
            rw [hcomb, smul_eq_mul, smul_eq_mul] at hc
            have hsg := hgh t ht w hw (w + s • (u - w)) (hmem w hw u hu s hs)
            rw [add_sub_cancel_left, map_smul, smul_eq_mul] at hsg
            rw [div_le_iff₀ hα]
            set Q := s⁻¹ * (ω (w + s • (u - w)) - ω w) with hQ
            have hsQ : s * Q = ω (w + s • (u - w)) - ω w := by
              rw [hQ, ← mul_assoc, mul_inv_cancel₀ hs.1.ne', one_mul]
            have : s * (gh t w (u - w) - K) ≤ s * (Q * α) := by nlinarith
            exact le_of_mul_le_mul_left this hs.1)
          rw [div_le_iff₀ hα] at this
          have hneg : gh t w (w - u) = - gh t w (u - w) := by rw [← map_neg, neg_sub]
          simp only [hDdef]
          rw [hneg]
          nlinarith
        have hopt : ∀ t ∈ Finset.Ico 1 T,
            (2 / (α * ((t : ℝ) + 1))) * gh t (z t) (z (t+1) - u) ≤
              D u (z t) - D u (z (t+1)) - D (z (t+1)) (z t) := by
          intro t ht
          have htI : t ∈ Finset.Icc 1 T := by
            simp only [Finset.mem_Icc, Finset.mem_Ico] at ht ⊢; omega
          have ht1 : t + 1 ∈ Finset.Icc 1 T := by
            simp only [Finset.mem_Icc, Finset.mem_Ico] at ht ⊢; omega
          have hzt := hz t htI
          have hzt1 := hz (t+1) ht1
          set η := 2 / (α * ((t : ℝ) + 1))
          set c := η • gh t (z t) - gω (z t) with hc
          have hmin := isMinOn_iff.mp (hstep t ht)
          have := hge (z (t+1)) hzt1 u hu (- c (u - z (t+1))) (by
            intro s hs
            have hm := hmin _ (hmem (z (t+1)) hzt1 u hu s hs)
            try simp only at hm
            rw [map_add, map_smul, smul_eq_mul] at hm
            set Q := s⁻¹ * (ω (z (t+1) + s • (u - z (t+1))) - ω (z (t+1))) with hQ
            have hsQ : s * Q = ω (z (t+1) + s • (u - z (t+1))) - ω (z (t+1)) := by
              rw [hQ, ← mul_assoc, mul_inv_cancel₀ hs.1.ne', one_mul]
            have : s * (- c (u - z (t+1))) ≤ s * Q := by nlinarith
            exact le_of_mul_le_mul_left this hs.1)
          rw [hc] at this
          simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, smul_eq_mul] at this
          have e1 : u - z t = (u - z (t+1)) + (z (t+1) - z t) := by abel
          have hneg : gh t (z t) (z (t+1) - u) = - gh t (z t) (u - z (t+1)) := by
            rw [← map_neg, neg_sub]
          simp only [hDdef]
          rw [e1, map_add, hneg]
          linarith
        set B : ℕ → ℝ := fun t => if t ≤ T then D u (z t) else 0 with hBdef
        set a : ℕ → ℝ := fun t => α * ((t:ℝ) * ((t:ℝ) - 1) / 2) with hadef
        have hround : ∀ t ∈ Finset.Icc 1 T, (t:ℝ) * (h t (z t) - h t u) ≤
            (a t * B t - a (t+1) * B (t+1)) + G^2 / α := by
          intro t ht
          have ht' := Finset.mem_Icc.mp ht
          have hzt := hz t ht
          set η := 2 / (α * ((t : ℝ) + 1)) with hη
          have ht0 : (0:ℝ) < t := by exact_mod_cast (by omega : 0 < t)
          have hη0 : 0 < η := by positivity
          have hGb : ∀ v : E, gh t (z t) v ≤ G * ‖v‖ := by
            intro v
            have h1 := (gh t (z t)).le_opNorm v
            rw [Real.norm_eq_abs] at h1
            have h2 := hghG t ht (z t) hzt
            nlinarith [le_abs_self (gh t (z t) v), norm_nonneg v]
          have key : η * gh t (z t) (z t - u) ≤ η^2 * G^2 / 2 + D u (z t) - B (t+1) := by
            by_cases hlt : t + 1 ≤ T
            · have hB1 : B (t+1) = D u (z (t+1)) := by simp only [hBdef]; rw [if_pos hlt]
              rw [hB1]
              have hti : t ∈ Finset.Ico 1 T := Finset.mem_Ico.mpr ⟨ht'.1, by omega⟩
              have ho := hopt t hti
              have hzt1 := hz (t+1) (Finset.mem_Icc.mpr ⟨by omega, hlt⟩)
              have e1 : z t - u = (z t - z (t+1)) + (z (t+1) - u) := by abel
              rw [e1, map_add, mul_add]
              have hg := hGb (z t - z (t+1))
              have hd := hDhalf (z (t+1)) hzt1 (z t) hzt
              rw [norm_sub_rev] at hd
              have := mul_le_mul_of_nonneg_left hg hη0.le
              nlinarith [sq_nonneg (η * G - ‖z t - z (t+1)‖)]
            · have hB1 : B (t+1) = 0 := by simp only [hBdef]; rw [if_neg hlt]
              rw [hB1]
              have hg := hGb (z t - u)
              have hd := hDhalf u hu (z t) hzt
              rw [norm_sub_rev] at hd
              have := mul_le_mul_of_nonneg_left hg hη0.le
              nlinarith [sq_nonneg (η * G - ‖z t - u‖)]
          have hBt : B t = D u (z t) := by simp only [hBdef]; rw [if_pos ht'.2]
          have hr := hrelb t ht (z t) hzt
          set c : ℝ := α * (t:ℝ) * ((t:ℝ) + 1) / 2 with hcdef
          have hcη : c * η = t := by rw [hcdef, hη]; field_simp
          have hc0 : 0 ≤ c := by positivity
          have k2 := mul_le_mul_of_nonneg_left key hc0
          have k3 : (t:ℝ) * gh t (z t) (z t - u) ≤ (t:ℝ) * (η * G^2 / 2) + c * (D u (z t) - B (t+1)) := by
            calc (t:ℝ) * gh t (z t) (z t - u) = c * (η * gh t (z t) (z t - u)) := by
                  rw [← mul_assoc, hcη]
              _ ≤ c * (η^2 * G^2 / 2 + D u (z t) - B (t+1)) := k2
              _ = (c * η) * (η * G^2 / 2) + c * (D u (z t) - B (t+1)) := by ring
              _ = (t:ℝ) * (η * G^2 / 2) + c * (D u (z t) - B (t+1)) := by rw [hcη]
          have htη : (t:ℝ) * η ≤ 2 / α := by
            have : (t:ℝ) * η = 2 / α * ((t:ℝ) / ((t:ℝ) + 1)) := by rw [hη]; field_simp
            rw [this]
            apply mul_le_of_le_one_right (by positivity)
            rw [div_le_one (by positivity)]; linarith
          have k4 : (t:ℝ) * (η * G^2 / 2) ≤ G^2 / α := by
            have := mul_le_mul_of_nonneg_right htη (by positivity : (0:ℝ) ≤ G^2 / 2)
            calc (t:ℝ) * (η * G^2 / 2) = (t * η) * (G^2/2) := by ring
              _ ≤ 2 / α * (G^2/2) := this
              _ = G^2 / α := by ring
          have k5 := mul_le_mul_of_nonneg_left hr ht0.le
          have ea : a t = c - α * t := by simp only [hadef, hcdef]; ring
          have ea1 : a (t+1) = c := by simp only [hadef, hcdef]; push_cast; ring
          rw [ea, ea1, hBt]
          nlinarith
        have htel : ∀ n : ℕ, ∑ t ∈ Finset.Icc 1 n, (a t * B t - a (t+1) * B (t+1)) =
            a 1 * B 1 - a (n+1) * B (n+1) := by
          intro n
          induction n with
          | zero => simp
          | succ n ih => rw [Finset.sum_Icc_succ_top (by omega), ih]; ring
        have hΘ : ∀ n : ℕ, ∑ t ∈ Finset.Icc 1 n, (t:ℝ) = (n:ℝ) * ((n:ℝ) + 1) / 2 := by
          intro n
          induction n with
          | zero => simp
          | succ n ih => rw [Finset.sum_Icc_succ_top (by omega), ih]; push_cast; ring
        have hsum : ∑ t ∈ Finset.Icc 1 T, (t:ℝ) * (h t (z t) - h t u) ≤ (T:ℝ) * (G^2 / α) := by
          calc ∑ t ∈ Finset.Icc 1 T, (t:ℝ) * (h t (z t) - h t u)
              ≤ ∑ t ∈ Finset.Icc 1 T, ((a t * B t - a (t+1) * B (t+1)) + G^2 / α) :=
                Finset.sum_le_sum hround
            _ = (a 1 * B 1 - a (T+1) * B (T+1)) + (T:ℝ) * (G^2 / α) := by
                rw [Finset.sum_add_distrib, htel, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
                simp
            _ = (T:ℝ) * (G^2 / α) := by
                have h1 : a 1 = 0 := by simp [hadef]
                have h2 : B (T+1) = 0 := by simp only [hBdef]; rw [if_neg (by omega)]
                rw [h1, h2]; ring
        unfold weightedRegretAgainst
        simp only
        rw [hΘ T, ← mul_sub, ← Finset.sum_sub_distrib]
        have hS : ∑ t ∈ Finset.Icc 1 T, ((t:ℝ) * h t (z t) - (t:ℝ) * h t u) =
            ∑ t ∈ Finset.Icc 1 T, (t:ℝ) * (h t (z t) - h t u) := by
          apply Finset.sum_congr rfl; intro t _; ring
        rw [hS]
        have hT0 : (0:ℝ) < T := by exact_mod_cast (by omega : 0 < T)
        have hpos : 0 ≤ ((T:ℝ) * ((T:ℝ) + 1) / 2)⁻¹ := by positivity
        calc ((T:ℝ) * ((T:ℝ) + 1) / 2)⁻¹ * ∑ t ∈ Finset.Icc 1 T, (t:ℝ) * (h t (z t) - h t u)
            ≤ ((T:ℝ) * ((T:ℝ) + 1) / 2)⁻¹ * ((T:ℝ) * (G^2 / α)) :=
              mul_le_mul_of_nonneg_left hsum hpos
          _ = 2 * G ^ 2 / (α * ((T : ℝ) + 1)) := by field_simp
