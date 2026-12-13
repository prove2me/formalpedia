-- Prove2me | solution 1 for RelaxedPRS.DRSSmooth.prop_B_3
-- status  : ACCEPTED   (prove)
-- author  : @ducloc
-- created : 2026-12-13T16:22:32.607503+00:00
-- url     : https://prove2.me/submissions/c4cdf88d-fd37-437e-8d12-f27442e9d5b3

import Mathlib
import Definitions.hex_98.hex_41.Def_RelaxedPRS_DRSSmooth_Setting
import Theorems.hex_9c.hex_c6.Thm_RelaxedPRS_StrongCvx_lemma_1_1
import Theorems.hex_8e.hex_7f.Thm_RelaxedPRS_DRSSmooth_lemma_B_1

open InnerProductSpace Filter
open scoped InnerProductSpace RealInnerProductSpace
open RelaxedPRS.DRSSmooth

set_option maxHeartbeats 2000000

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

namespace B3aux

/-- Monotonicity of the (convex) subdifferential, from the affine-minorant definition. -/
lemma subgrad_mono {φ : H → EReal} {x y u v : H}
    (hu : u ∈ MoreauProx.Characterization.subgrad φ x)
    (hv : v ∈ MoreauProx.Characterization.subgrad φ y) :
    0 ≤ ⟪u - v, x - y⟫_ℝ := by
  have hxbot : φ x ≠ ⊥ := hu.1
  have hxtop : φ x ≠ ⊤ := hu.2.1
  have hybot : φ y ≠ ⊥ := hv.1
  have hytop : φ y ≠ ⊤ := hv.2.1
  have h1 : (φ x).toReal + ⟪y - x, u⟫_ℝ ≤ (φ y).toReal := by
    have h := hu.2.2 y
    rw [← EReal.coe_toReal hxtop hxbot, ← EReal.coe_toReal hytop hybot, ← EReal.coe_add] at h
    exact EReal.coe_le_coe_iff.mp h
  have h2 : (φ y).toReal + ⟪x - y, v⟫_ℝ ≤ (φ x).toReal := by
    have h := hv.2.2 x
    rw [← EReal.coe_toReal hytop hybot, ← EReal.coe_toReal hxtop hxbot, ← EReal.coe_add] at h
    exact EReal.coe_le_coe_iff.mp h
  have h3 : ⟪y - x, u⟫_ℝ + ⟪x - y, v⟫_ℝ ≤ 0 := by linarith
  rw [show y - x = -(x - y) from (neg_sub x y).symm, inner_neg_left] at h3
  have h4 : ⟪u - v, x - y⟫_ℝ = ⟪x - y, u⟫_ℝ - ⟪x - y, v⟫_ℝ := by
    rw [inner_sub_left]
    rw [real_inner_comm u (x - y), real_inner_comm v (x - y)]
  rw [h4]
  linarith

/-- Firm nonexpansiveness of a proximal map, from proximal subgradients at the two points. -/
lemma prox_firm_of_subgrad {γ : ℝ} (hγ : 0 < γ) {f : H → EReal} {P : H → H} {a b : H}
    (ha : γ⁻¹ • (a - P a) ∈ MoreauProx.Characterization.subgrad f (P a))
    (hb : γ⁻¹ • (b - P b) ∈ MoreauProx.Characterization.subgrad f (P b)) :
    ‖P a - P b‖ ^ 2 ≤ ⟪P a - P b, a - b⟫_ℝ := by
  have hmono := subgrad_mono ha hb
  have hwt : γ⁻¹ • (a - P a) - γ⁻¹ • (b - P b) = γ⁻¹ • ((a - P a) - (b - P b)) := by
    rw [← smul_sub]
  rw [hwt, real_inner_smul_left] at hmono
  have hγinv : (0 : ℝ) < γ⁻¹ := inv_pos.mpr hγ
  have h2 : 0 ≤ ⟪(a - P a) - (b - P b), P a - P b⟫_ℝ := by
    by_contra hc
    push_neg at hc
    have hneg : γ⁻¹ * ⟪(a - P a) - (b - P b), P a - P b⟫_ℝ < 0 :=
      mul_neg_of_pos_of_neg hγinv hc
    linarith
  have hsplit : (a - P a) - (b - P b) = (a - b) - (P a - P b) := by abel
  rw [hsplit, inner_sub_left] at h2
  have hself : ⟪P a - P b, P a - P b⟫_ℝ = ‖P a - P b‖ ^ 2 := real_inner_self_eq_norm_sq _
  have hcomm : ⟪a - b, P a - P b⟫_ℝ = ⟪P a - P b, a - b⟫_ℝ := real_inner_comm _ _
  rw [hcomm] at h2
  linarith [hself]

/-- The reflection `2P - I` of a firmly nonexpansive map is nonexpansive. -/
lemma refl_norm_le {P : H → H} {a b : H}
    (hfirm : ‖P a - P b‖ ^ 2 ≤ ⟪P a - P b, a - b⟫_ℝ) :
    ‖RelaxedPRS.StrongCvx.refl P a - RelaxedPRS.StrongCvx.refl P b‖ ≤ ‖a - b‖ := by
  have hsq : ‖RelaxedPRS.StrongCvx.refl P a - RelaxedPRS.StrongCvx.refl P b‖ ^ 2 ≤ ‖a - b‖ ^ 2 := by
    have hexp : ‖RelaxedPRS.StrongCvx.refl P a - RelaxedPRS.StrongCvx.refl P b‖ ^ 2 =
        4 * ‖P a - P b‖ ^ 2 - 4 * ⟪P a - P b, a - b⟫_ℝ + ‖a - b‖ ^ 2 := by
      have hsub : RelaxedPRS.StrongCvx.refl P a - RelaxedPRS.StrongCvx.refl P b =
          (2 : ℝ) • (P a - P b) - (a - b) := by
        simp only [RelaxedPRS.StrongCvx.refl]
        module
      rw [hsub, norm_sub_sq_real]
      have hnorm : ‖(2 : ℝ) • (P a - P b)‖ ^ 2 = 4 * ‖P a - P b‖ ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, show |(2 : ℝ)| = 2 by norm_num]
        ring
      rw [hnorm, real_inner_smul_left]
      ring
    rw [hexp]
    nlinarith [hfirm]
  have h := sq_le_sq.mp hsq
  rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] at h

/-- The averaged (Krasnoselskii–Mann) step for a nonexpansive map fixing `zs`. -/
lemma tlam_fejer {T : H → H} (hT : ∀ x y : H, ‖T x - T y‖ ≤ ‖x - y‖)
    {zs : H} (hzs : T zs = zs) (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (z : H) :
    ‖((1 - lam) • z + lam • T z) - zs‖ ^ 2 ≤
      ‖z - zs‖ ^ 2 - lam * (1 - lam) * ‖T z - z‖ ^ 2 := by
  set a : H := z - zs with ha
  set b : H := T z - zs with hb
  have hble : ‖b‖ ≤ ‖a‖ := by
    have h := hT z zs
    rw [hzs] at h
    simpa [ha, hb] using h
  have hbsq : ‖b‖ ^ 2 ≤ ‖a‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hble 2
  have hz' : (1 - lam) • z + lam • T z - zs = (1 - lam) • a + lam • b := by
    rw [ha, hb]
    module
  have hba : T z - z = b - a := by
    rw [ha, hb]
    abel
  have e1 : ‖(1 - lam) • a + lam • b‖ ^ 2 =
      ‖a‖ ^ 2 + lam * (2 * ⟪a, b - a⟫_ℝ + lam * ‖b - a‖ ^ 2) := by
    have h : (1 - lam) • a + lam • b = a + lam • (b - a) := by module
    rw [h, norm_add_sq_real, norm_smul, Real.norm_eq_abs, real_inner_smul_right]
    rw [mul_pow, sq_abs]
    ring
  have e2 : 2 * ⟪a, b - a⟫_ℝ + ‖b - a‖ ^ 2 = ‖b‖ ^ 2 - ‖a‖ ^ 2 := by
    rw [norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq a, real_inner_comm a b]
    ring
  have hkey : 2 * ⟪a, b - a⟫_ℝ + lam * ‖b - a‖ ^ 2 ≤ -(1 - lam) * ‖b - a‖ ^ 2 := by
    have h2 : 2 * ⟪a, b - a⟫_ℝ + ‖b - a‖ ^ 2 ≤ 0 := by linarith
    have h3 : (1 - lam) * ‖b - a‖ ^ 2 = ‖b - a‖ ^ 2 - lam * ‖b - a‖ ^ 2 := by ring
    linarith
  have hmain : ‖(1 - lam) • a + lam • b‖ ^ 2 ≤ ‖a‖ ^ 2 - lam * (1 - lam) * ‖b - a‖ ^ 2 := by
    calc ‖(1 - lam) • a + lam • b‖ ^ 2
        = ‖a‖ ^ 2 + lam * (2 * ⟪a, b - a⟫_ℝ + lam * ‖b - a‖ ^ 2) := e1
      _ ≤ ‖a‖ ^ 2 + lam * (-(1 - lam) * ‖b - a‖ ^ 2) := by
          linarith [mul_le_mul_of_nonneg_left hkey h0]
      _ = ‖a‖ ^ 2 - lam * (1 - lam) * ‖b - a‖ ^ 2 := by ring
  simpa only [hz', hba, ← ha] using hmain

/-- Telescoping: a one-step decrease bounds all partial sums. -/
lemma sum_range_le_of_step {a b : ℕ → ℝ} (hstep : ∀ k : ℕ, a (k + 1) + b k ≤ a k) :
    ∀ N : ℕ, ∑ k ∈ Finset.range N, b k ≤ a 0 - a N := by
  intro N
  induction N with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ]
      have h := hstep n
      linarith

/-- A smooth convex real function is proper, closed and convex as an `EReal`-valued map. -/
lemma isProperClosedConvex_gE (g : H → ℝ) (β : ℝ)
    (hg : ThreeOpSplitting.ConvexRates.IsSmoothConvex β g) :
    ThreeOpSplitting.ConvexRates.IsProperClosedConvex (gE g) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    simp [gE]
  · exact ⟨0, by simp [gE]⟩
  · have hc : Continuous (fun x : H => ((g x : ℝ) : EReal)) :=
      continuous_coe_real_ereal.comp hg.2.1.continuous
    exact hc.lowerSemicontinuous
  · have h := hg.1.convex_epigraph
    have hset : {p : H × ℝ | gE g p.1 ≤ (p.2 : EReal)} = {p : H × ℝ | g p.1 ≤ p.2} := by
      ext p
      simp [gE, EReal.coe_le_coe_iff]
    rw [hset]
    simpa using h

end B3aux

open B3aux

/-- Proposition B.3, p. 34, (B.10). -/
theorem solution (f : H → EReal)
    (hf : ThreeOpSplitting.ConvexRates.IsProperClosedConvex f)
    (g : H → ℝ) (β : ℝ) (hβ : 0 < β)
    (hg : ThreeOpSplitting.ConvexRates.IsSmoothConvex β g)
    (γ : ℝ) (hγ : 0 < γ) (Pf Pg : H → H)
    (hPf : ThreeOpSplitting.ConvexRates.IsProx γ f Pf)
    (hPg : ThreeOpSplitting.ConvexRates.IsProx γ (gE g) Pg)
    (z : ℕ → H) (hz : RelaxedPRS.StrongCvx.IsPRSRun Pf Pg (fun _ => 1 / 2) z)
    (zs : H) (hzs : RelaxedPRS.StrongCvx.TPRS Pf Pg zs = zs) :
    Summable (fun i : ℕ =>
      ‖gradient g (RelaxedPRS.StrongCvx.xg Pg (z i)) - gradient g (RelaxedPRS.StrongCvx.xg Pg (z (i + 1)))‖ ^ 2) ∧
    (∑' i : ℕ,
      ‖gradient g (RelaxedPRS.StrongCvx.xg Pg (z i)) - gradient g (RelaxedPRS.StrongCvx.xg Pg (z (i + 1)))‖ ^ 2) ≤
      1 / (γ ^ 2 + β ^ 2) * ‖z 0 - zs‖ ^ 2 := by
  -- `gE g` is proper, closed and convex.
  have hgE : ThreeOpSplitting.ConvexRates.IsProperClosedConvex (gE g) :=
    isProperClosedConvex_gE g β hg
  -- Proximal subgradients from Lemma 1.1.
  have hsubG : ∀ w : H,
      RelaxedPRS.StrongCvx.gtG γ Pg w ∈
        MoreauProx.Characterization.subgrad (gE g) (RelaxedPRS.StrongCvx.xg Pg w) :=
    fun w => (RelaxedPRS.StrongCvx.lemma_1_1 f (gE g) hf hgE γ hγ Pf Pg hPf hPg 0 w).1
  have hsubF : ∀ w : H,
      RelaxedPRS.StrongCvx.gtF γ Pf Pg w ∈
        MoreauProx.Characterization.subgrad f (RelaxedPRS.StrongCvx.xf Pf Pg w) :=
    fun w => (RelaxedPRS.StrongCvx.lemma_1_1 f (gE g) hf hgE γ hγ Pf Pg hPf hPg 0 w).2.1
  -- `Pg` is firmly nonexpansive.
  have hPg_firm : ∀ x y : H, ‖Pg x - Pg y‖ ^ 2 ≤ ⟪Pg x - Pg y, x - y⟫_ℝ := by
    intro x y
    refine prox_firm_of_subgrad hγ (f := gE g) (P := Pg) (a := x) (b := y) ?_ ?_
    · simpa [RelaxedPRS.StrongCvx.gtG, RelaxedPRS.StrongCvx.xg] using hsubG x
    · simpa [RelaxedPRS.StrongCvx.gtG, RelaxedPRS.StrongCvx.xg] using hsubG y
  -- `refl Pg` is nonexpansive.
  have hreflPg : ∀ x y : H,
      ‖RelaxedPRS.StrongCvx.refl Pg x - RelaxedPRS.StrongCvx.refl Pg y‖ ≤ ‖x - y‖ :=
    fun x y => refl_norm_le (hPg_firm x y)
  -- `Pf` is firmly nonexpansive on the range of `refl Pg`.
  have hPf_firm : ∀ x y : H,
      ‖RelaxedPRS.StrongCvx.xf Pf Pg x - RelaxedPRS.StrongCvx.xf Pf Pg y‖ ^ 2 ≤
        ⟪RelaxedPRS.StrongCvx.xf Pf Pg x - RelaxedPRS.StrongCvx.xf Pf Pg y,
          RelaxedPRS.StrongCvx.refl Pg x - RelaxedPRS.StrongCvx.refl Pg y⟫_ℝ := by
    intro x y
    refine prox_firm_of_subgrad hγ (f := f) (P := Pf)
      (a := RelaxedPRS.StrongCvx.refl Pg x) (b := RelaxedPRS.StrongCvx.refl Pg y) ?_ ?_
    · simpa [RelaxedPRS.StrongCvx.gtF, RelaxedPRS.StrongCvx.xf] using hsubF x
    · simpa [RelaxedPRS.StrongCvx.gtF, RelaxedPRS.StrongCvx.xf] using hsubF y
  -- `TPRS` is nonexpansive.
  have hT : ∀ x y : H,
      ‖RelaxedPRS.StrongCvx.TPRS Pf Pg x - RelaxedPRS.StrongCvx.TPRS Pf Pg y‖ ≤ ‖x - y‖ := by
    intro x y
    have h1 : ‖RelaxedPRS.StrongCvx.refl Pf (RelaxedPRS.StrongCvx.refl Pg x) -
        RelaxedPRS.StrongCvx.refl Pf (RelaxedPRS.StrongCvx.refl Pg y)‖ ≤
        ‖RelaxedPRS.StrongCvx.refl Pg x - RelaxedPRS.StrongCvx.refl Pg y‖ :=
      refl_norm_le (hPf_firm x y)
    exact le_trans h1 (hreflPg x y)
  -- The one-step Fejér inequality.
  have hstep : ∀ k : ℕ, ‖z (k + 1) - zs‖ ^ 2 + ‖z (k + 1) - z k‖ ^ 2 ≤ ‖z k - zs‖ ^ 2 := by
    intro k
    have hfej := tlam_fejer hT hzs (1 / 2 : ℝ) (by norm_num) (by norm_num) (z k)
    have hzk : z (k + 1) =
        (1 - 1 / 2 : ℝ) • z k + (1 / 2 : ℝ) • RelaxedPRS.StrongCvx.TPRS Pf Pg (z k) := hz k
    have hconst : (1 / 2 : ℝ) * (1 - 1 / 2) = 1 / 4 := by norm_num
    rw [hconst] at hfej
    have hdiff : ‖z (k + 1) - z k‖ ^ 2 =
        (1 / 4) * ‖RelaxedPRS.StrongCvx.TPRS Pf Pg (z k) - z k‖ ^ 2 := by
      rw [hzk]
      have hsplit : (1 - 1 / 2 : ℝ) • z k + (1 / 2 : ℝ) • RelaxedPRS.StrongCvx.TPRS Pf Pg (z k) - z k
          = (1 / 2 : ℝ) • (RelaxedPRS.StrongCvx.TPRS Pf Pg (z k) - z k) := by module
      rw [hsplit, norm_smul, Real.norm_eq_abs, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]
      rw [mul_pow]
      norm_num
    rw [← hzk] at hfej
    rw [hdiff]
    linarith
  -- Telescoping bounds.
  have hb_nonneg : ∀ k : ℕ, 0 ≤ ‖z (k + 1) - z k‖ ^ 2 := fun k => sq_nonneg _
  have hb_partial : ∀ N : ℕ, ∑ k ∈ Finset.range N, ‖z (k + 1) - z k‖ ^ 2 ≤ ‖z 0 - zs‖ ^ 2 := by
    intro N
    have h1 := sum_range_le_of_step
      (a := fun k : ℕ => ‖z k - zs‖ ^ 2)
      (b := fun k : ℕ => ‖z (k + 1) - z k‖ ^ 2) hstep N
    have h2 : 0 ≤ ‖z N - zs‖ ^ 2 := sq_nonneg _
    linarith
  -- The gradient differences, bounded by Lemma B.1.
  have hcb : ∀ i : ℕ,
      ‖gradient g (RelaxedPRS.StrongCvx.xg Pg (z i)) -
          gradient g (RelaxedPRS.StrongCvx.xg Pg (z (i + 1)))‖ ^ 2 ≤
        1 / (γ ^ 2 + β ^ 2) * ‖z (i + 1) - z i‖ ^ 2 := by
    intro i
    have h := RelaxedPRS.DRSSmooth.lemma_B_1 g β hβ hg γ hγ Pg hPg (z i) (z (i + 1))
    rw [norm_sub_rev (z i) (z (i + 1))] at h
    simpa [RelaxedPRS.StrongCvx.xg] using h
  have hKnn : (0 : ℝ) ≤ 1 / (γ ^ 2 + β ^ 2) := by positivity
  have hc_partial : ∀ N : ℕ,
      ∑ i ∈ Finset.range N,
          ‖gradient g (RelaxedPRS.StrongCvx.xg Pg (z i)) -
            gradient g (RelaxedPRS.StrongCvx.xg Pg (z (i + 1)))‖ ^ 2 ≤
        1 / (γ ^ 2 + β ^ 2) * ‖z 0 - zs‖ ^ 2 := by
    intro N
    have h1 : ∑ i ∈ Finset.range N,
          ‖gradient g (RelaxedPRS.StrongCvx.xg Pg (z i)) -
            gradient g (RelaxedPRS.StrongCvx.xg Pg (z (i + 1)))‖ ^ 2 ≤
        ∑ i ∈ Finset.range N, 1 / (γ ^ 2 + β ^ 2) * ‖z (i + 1) - z i‖ ^ 2 :=
      Finset.sum_le_sum (fun i _ => hcb i)
    have h2 : ∑ i ∈ Finset.range N, 1 / (γ ^ 2 + β ^ 2) * ‖z (i + 1) - z i‖ ^ 2 =
        1 / (γ ^ 2 + β ^ 2) * ∑ i ∈ Finset.range N, ‖z (i + 1) - z i‖ ^ 2 :=
      (Finset.mul_sum _ _ _).symm
    have h3 : 1 / (γ ^ 2 + β ^ 2) * ∑ i ∈ Finset.range N, ‖z (i + 1) - z i‖ ^ 2 ≤
        1 / (γ ^ 2 + β ^ 2) * ‖z 0 - zs‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (hb_partial N) hKnn
    linarith
  exact ⟨summable_of_sum_range_le (fun i => sq_nonneg _) hc_partial,
    Real.tsum_le_of_sum_range_le (fun i => sq_nonneg _) hc_partial⟩
