-- Prove2me | solution 1 for EthierKurtz.time_inhomogeneous_diffusion_one_dim_unique_continuous
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T14:52:28.773066+00:00
-- url     : https://prove2.me/submissions/b0d1d5d0-38e6-4976-8a7b-4ba7e40efc26

import Theorems.hex_07.hex_e2.Thm_EthierKurtz_tid_one_dim_unique_small_oscillation
import Theorems.hex_ba.hex_94.Thm_EthierKurtz_tid_one_dim_unique_of_local_wellposed
import Theorems.hex_d0.hex_63.Thm_EthierKurtz_tid_exists_small_oscillation

open MeasureTheory Filter
open scoped NNReal Topology ContDiff

namespace EthierKurtz.UAux

variable {d : ℕ}

lemma ell_scale {A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)} {ε : ℝ}
    (h : ∀ θ : EuclideanSpace ℝ (Fin d), ‖θ‖ = 1 → ε ≤ inner ℝ θ (A θ))
    (θ : EuclideanSpace ℝ (Fin d)) : ε * ‖θ‖ ^ 2 ≤ inner ℝ θ (A θ) := by
  by_cases hθ : θ = 0
  · subst hθ; simp
  have hn : 0 < ‖θ‖ := norm_pos_iff.mpr hθ
  set u := ‖θ‖⁻¹ • θ
  have hu : ‖u‖ = 1 := by
    simp only [u, norm_smul, norm_inv, norm_norm]; field_simp
  have h1 := h u hu
  have e : θ = ‖θ‖ • u := by simp only [u, smul_smul]; field_simp; simp
  rw [e, map_smul, inner_smul_left, inner_smul_right, norm_smul, norm_norm, hu]
  simp only [conj_trivial]
  nlinarith [sq_nonneg ‖θ‖]

end EthierKurtz.UAux

open EthierKurtz.UAux in
theorem solution (d : ℕ) [NeZero d]
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ha : Measurable a) (hb : Measurable b)
    (hsym : ∀ z u v, inner ℝ (a z u) v = inner ℝ u (a z v))
    (hnonneg : ∀ z u, 0 ≤ inner ℝ u (a z u))
    (hlocal : ∀ C : Set (ℝ≥0 × EuclideanSpace ℝ (Fin d)), IsCompact C →
      ∃ M : ℝ, ∀ z ∈ C, ‖a z‖ ≤ M ∧ ‖b z‖ ≤ M)
    (helliptic : ∀ (x : EuclideanSpace ℝ (Fin d)) (T : ℝ≥0), 0 < T →
      ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ≥0, t ≤ T →
        ∀ θ : EuclideanSpace ℝ (Fin d), ‖θ‖ = 1 →
          ε ≤ inner ℝ θ (a (t, x) θ))
    (hspatial : ∀ (x : EuclideanSpace ℝ (Fin d)) (T : ℝ≥0), 0 < T →
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ y : EuclideanSpace ℝ (Fin d), ‖y - x‖ < δ →
          ∀ t : ℝ≥0, t ≤ T → ‖a (t, y) - a (t, x)‖ < ε)
    (hgrowth : ∃ K : ℝ, ∀ (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)),
      ‖a (t, x)‖ ≤ K * (1 + ‖x‖ ^ 2) ∧
      inner ℝ x (b (t, x)) ≤ K * (1 + ‖x‖ ^ 2))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] :
    ∀ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∀ P : Measure Ω, IsProbabilityMeasure P →
        ∀ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d),
          (∀ w, Continuous (fun t => X t w)) →
          EthierKurtz.SolvesTimeInhomogeneousDiffusion a b μ P X →
          ∀ (Ω' : Type) (m' : MeasurableSpace Ω'),
            letI : MeasurableSpace Ω' := m'
            ∀ Q : Measure Ω', IsProbabilityMeasure Q →
              ∀ Y : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d),
                (∀ w, Continuous (fun t => Y t w)) →
                EthierKurtz.SolvesTimeInhomogeneousDiffusion a b μ Q Y →
                ∀ t : ℝ≥0, Measure.map (X t) P = Measure.map (Y t) Q := by
  refine EthierKurtz.tid_one_dim_unique_of_local_wellposed d a b ha hb hnonneg hlocal hgrowth ?_ μ
  intro x₀ T
  obtain ⟨ε₀, hε₀, hell⟩ := helliptic x₀ (T + 1) (by positivity)
  set c : ℝ := ε₀ / 2 with hcdef
  have hc : 0 < c := by positivity
  obtain ⟨M₀, hM₀⟩ := hlocal (Set.Icc 0 T ×ˢ Metric.closedBall x₀ 1)
    (isCompact_Icc.prod (isCompact_closedBall x₀ 1))
  set M : ℝ := max M₀ 0
  obtain ⟨ε₁, hε₁, hG⟩ := EthierKurtz.tid_one_dim_unique_small_oscillation d c M hc
  obtain ⟨ε₂, hε₂, hE⟩ := EthierKurtz.tid_exists_small_oscillation d c M hc
  set ε : ℝ := min ε₁ ε₂ with hεdef
  have hε : 0 < ε := lt_min hε₁ hε₂
  obtain ⟨δ, hδ, hsp⟩ := hspatial x₀ (T + 1) (by positivity) (min ε c) (lt_min hε hc)
  set r : ℝ := min (δ / 2) (1 / 2) with hr
  have hr0 : 0 < r := lt_min (by positivity) (by norm_num)
  let χ : ContDiffBump x₀ := ⟨r, 2 * r, hr0, by linarith⟩
  have hχ0 : ∀ x, 0 ≤ χ x := fun x => χ.nonneg
  have hχ1 : ∀ x, χ x ≤ 1 := fun x => χ.le_one
  have hχsupp : ∀ x, χ x ≠ 0 → ‖x - x₀‖ < 2 * r := by
    intro x hx
    have : x ∈ Function.support χ := hx
    rw [χ.support_eq, Metric.mem_ball, dist_eq_norm] at this
    exact this
  have h2r : 2 * r ≤ δ := by have := min_le_left (δ / 2) (1 / 2); linarith
  have h2r1 : 2 * r ≤ 1 := by have := min_le_right (δ / 2) (1 / 2); linarith
  have hmeasT : Measurable (fun z : ℝ≥0 × EuclideanSpace ℝ (Fin d) => (min z.1 T, z.2)) :=
    (measurable_fst.min measurable_const).prodMk measurable_snd
  let a' : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    fun z => χ z.2 • a (min z.1 T, z.2) + (1 - χ z.2) • a (min z.1 T, x₀)
  let b' : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun z => χ z.2 • b (min z.1 T, z.2)
  -- key pointwise facts
  have hTT : ∀ t : ℝ≥0, min t T ≤ T + 1 := fun t => (min_le_right _ _).trans le_self_add
  have hosc : ∀ (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)),
      ‖a' (t, x) - a (min t T, x₀)‖ ≤ min ε c := by
    intro t x
    have e : a' (t, x) - a (min t T, x₀) = χ x • (a (min t T, x) - a (min t T, x₀)) := by
      simp only [a']; module
    rw [e, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hχ0 x)]
    by_cases hx : χ x = 0
    · rw [hx, zero_mul]; exact (lt_min hε hc).le
    · have := hsp x ((hχsupp x hx).trans_le h2r) (min t T) (hTT t)
      calc χ x * ‖a (min t T, x) - a (min t T, x₀)‖ ≤ 1 * min ε c :=
            mul_le_mul (hχ1 x) this.le (norm_nonneg _) zero_le_one
        _ = min ε c := one_mul _
  have hellx₀ : ∀ (t : ℝ≥0) θ, ε₀ * ‖θ‖ ^ 2 ≤ inner ℝ θ (a (min t T, x₀) θ) := fun t θ =>
    ell_scale (fun θ hθ => hell (min t T) (hTT t) θ hθ) θ
  have hell' : ∀ z (θ : EuclideanSpace ℝ (Fin d)), c * ‖θ‖ ^ 2 ≤ inner ℝ θ (a' z θ) := by
    intro z θ
    have h1 := hellx₀ z.1 θ
    have h2 : inner ℝ θ ((a' z - a (min z.1 T, x₀)) θ) ≥ -(c * ‖θ‖ ^ 2) := by
      have hb := hosc z.1 z.2
      have : |inner ℝ θ ((a' z - a (min z.1 T, x₀)) θ)| ≤ c * ‖θ‖ ^ 2 := by
        refine (abs_real_inner_le_norm _ _).trans ?_
        calc ‖θ‖ * ‖(a' z - a (min z.1 T, x₀)) θ‖ ≤ ‖θ‖ * (‖a' z - a (min z.1 T, x₀)‖ * ‖θ‖) :=
              mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
          _ ≤ ‖θ‖ * (c * ‖θ‖) := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (hb.trans (min_le_right _ _)) (norm_nonneg _))
              (norm_nonneg _)
          _ = c * ‖θ‖ ^ 2 := by ring
      linarith [neg_abs_le (inner ℝ θ ((a' z - a (min z.1 T, x₀)) θ))]
    have e : inner ℝ θ (a' z θ) = inner ℝ θ (a (min z.1 T, x₀) θ) +
        inner ℝ θ ((a' z - a (min z.1 T, x₀)) θ) := by
      rw [ContinuousLinearMap.sub_apply, inner_sub_right]; ring
    rw [e]; rw [hcdef] at h2 ⊢; linarith
  have hbdd' : ∀ z, ‖a' z‖ ≤ M ∧ ‖b' z‖ ≤ M := by
    intro z
    have hx0 : ‖a (min z.1 T, x₀)‖ ≤ M :=
      ((hM₀ _ ⟨⟨zero_le, min_le_right _ _⟩, Metric.mem_closedBall_self zero_le_one⟩).1).trans
        (le_max_left _ _)
    by_cases hx : χ z.2 = 0
    · have e1 : a' z = a (min z.1 T, x₀) := by simp only [a', hx]; module
      have e2 : b' z = 0 := by simp only [b', hx]; exact zero_smul ℝ _
      rw [e1, e2, norm_zero]
      exact ⟨hx0, le_max_right _ _⟩
    · have hin : (min z.1 T, z.2) ∈ Set.Icc 0 T ×ˢ Metric.closedBall x₀ 1 :=
        ⟨⟨zero_le, min_le_right _ _⟩, by
          rw [Metric.mem_closedBall, dist_eq_norm]; linarith [hχsupp z.2 hx]⟩
      have hxa : ‖a (min z.1 T, z.2)‖ ≤ M := (hM₀ _ hin).1.trans (le_max_left _ _)
      have hxb : ‖b (min z.1 T, z.2)‖ ≤ M := (hM₀ _ hin).2.trans (le_max_left _ _)
      constructor
      · simp only [a']
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hχ0 _),
          abs_of_nonneg (sub_nonneg.mpr (hχ1 _))]
        nlinarith [hχ0 z.2, hχ1 z.2]
      · simp only [b']
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hχ0 _)]
        nlinarith [hχ0 z.2, hχ1 z.2, norm_nonneg (b (min z.1 T, z.2))]
  have ha' : Measurable a' :=
    ((χ.continuous.measurable.comp measurable_snd).smul (ha.comp hmeasT)).add
      (((measurable_const.sub (χ.continuous.measurable.comp measurable_snd))).smul
        (ha.comp ((measurable_fst.min measurable_const).prodMk measurable_const)))
  have hb' : Measurable b' :=
    (χ.continuous.measurable.comp measurable_snd).smul (hb.comp hmeasT)
  have hsym' : ∀ z u v, inner ℝ (a' z u) v = inner ℝ u (a' z v) := by
    intro z u v
    simp only [a', ContinuousLinearMap.add_apply, ContinuousLinearMap.coe_smul', Pi.smul_apply, inner_add_left,
      inner_add_right, inner_smul_left, inner_smul_right, conj_trivial, hsym]
  have hshift : ∀ s : ℝ≥0, Measurable (fun z : ℝ≥0 × EuclideanSpace ℝ (Fin d) => (s + z.1, z.2)) :=
    fun s => (measurable_const.add measurable_fst).prodMk measurable_snd
  have ha0 : ∀ s : ℝ≥0, Measurable (fun t : ℝ≥0 => a (min (s + t) T, x₀)) := fun s =>
    ha.comp ((((measurable_const.add measurable_id).min measurable_const)).prodMk measurable_const)
  refine ⟨r, hr0, a', b', ha', hb', fun z u => ?_, ⟨M, hbdd'⟩, ?_, ?_, ?_⟩
  · have := hell' z u; exact le_trans (by positivity) this
  · intro t x ht hx
    have hχx : χ x = 1 := χ.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, dist_eq_norm]; exact hx.le)
    refine ⟨?_, ?_⟩
    · simp only [a', hχx, min_eq_left ht]; module
    · simp only [b', hχx, min_eq_left ht, one_smul]
  · intro s ν hν
    exact hE (fun z => a' (s + z.1, z.2)) (fun z => b' (s + z.1, z.2)) (ha'.comp (hshift s))
      (hb'.comp (hshift s)) (fun z u v => hsym' _ u v) (fun z θ => hell' _ θ) (fun z => hbdd' _)
      ⟨fun t => a (min (s + t) T, x₀), ha0 s, fun t x =>
        (hosc (s + t) x).trans ((min_le_left _ _).trans (min_le_right _ _))⟩ ν hν
  · intro s ν hν
    exact hG (fun z => a' (s + z.1, z.2)) (fun z => b' (s + z.1, z.2)) (ha'.comp (hshift s))
      (hb'.comp (hshift s)) (fun z u v => hsym' _ u v) (fun z θ => hell' _ θ) (fun z => hbdd' _)
      ⟨fun t => a (min (s + t) T, x₀), ha0 s, fun t x =>
        (hosc (s + t) x).trans ((min_le_left _ _).trans (min_le_left _ _))⟩ ν hν
