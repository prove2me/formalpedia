-- Prove2me | solution 1 for CarbonPricingTraffic.theorem_4_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:30:13.879235+00:00
-- url     : https://prove2.me/submissions/0a4fb63d-43da-4448-96c8-9101623c9bf5

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Theorems.hex_87.hex_fb.Thm_CarbonPricingTraffic_theorem_3_1


namespace CarbonPricingTraffic.Aux

open Inst

lemma feasible_closed (N : Inst) : IsClosed N.feasible := by
  have h1 : IsClosed {x : N.Flow | ∀ ip, 0 ≤ x ip} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun ip => isClosed_le continuous_const (continuous_apply ip)
  have h2 : IsClosed {x : N.Flow | ∀ i, ∑ p : N.P i, x ⟨i, p⟩ = N.d i} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_eq
      (continuous_finsetSum _ fun p _ => continuous_apply _) continuous_const
  exact h1.inter h2

lemma feasible_le (N : Inst) {x : N.Flow} (hx : x ∈ N.feasible) (ip : N.Path) :
    x ip ≤ N.d ip.1 := by
  obtain ⟨i, p⟩ := ip
  rw [← hx.2 i]
  exact Finset.single_le_sum (f := fun q : N.P i => x ⟨i, q⟩) (fun q _ => hx.1 ⟨i, q⟩)
    (Finset.mem_univ p)

lemma feasible_compact (N : Inst) : IsCompact N.feasible := by
  refine (isCompact_Icc (a := (0 : N.Flow)) (b := fun ip => N.d ip.1)).of_isClosed_subset
    (feasible_closed N) fun x hx => ⟨fun ip => hx.1 ip, fun ip => feasible_le N hx ip⟩

lemma feasible_nonempty (N : Inst) : N.feasible.Nonempty := by
  classical
  let p0 : ∀ i, N.P i := fun i => Classical.arbitrary _
  refine ⟨fun ip => if ip.2 = p0 ip.1 then N.d ip.1 else 0, fun ip => ?_, fun i => ?_⟩
  · dsimp only; split_ifs
    · exact (N.d_pos _).le
    · exact le_refl _
  · simp

lemma feasible_convex (N : Inst) : Convex ℝ N.feasible := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun ip => ?_, fun i => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hx.1 ip)) (mul_nonneg hb (hy.1 ip))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hx.2 i, hy.2 i]
    rw [← add_mul, hab, one_mul]

/-- linear functionals are continuous -/
lemma continuous_lin {N : Inst} (c : N.Flow) : Continuous fun x : N.Flow => ∑ ip, c ip * x ip :=
  continuous_finsetSum _ fun ip _ => continuous_const.mul (continuous_apply ip)

/-- a pairing of converging sequences converges -/
lemma tendsto_pair {κ : Type} [Fintype κ] {c x : ℕ → κ → ℝ} {c₀ x₀ : κ → ℝ}
    (hc : Filter.Tendsto c Filter.atTop (nhds c₀)) (hx : Filter.Tendsto x Filter.atTop (nhds x₀)) :
    Filter.Tendsto (fun n => ∑ ip, c n ip * x n ip) Filter.atTop (nhds (∑ ip, c₀ ip * x₀ ip)) :=
  tendsto_finsetSum _ fun ip _ =>
    ((continuous_apply ip).tendsto _ |>.comp hc).mul ((continuous_apply ip).tendsto _ |>.comp hx)

/-- composition with a function continuous on `F` -/
lemma tendsto_on {N : Inst} {f : N.Flow → N.Flow} (hf : ContinuousOn f N.feasible)
    {x : ℕ → N.Flow} {x₀ : N.Flow} (hxF : ∀ n, x n ∈ N.feasible) (hx₀ : x₀ ∈ N.feasible)
    (hx : Filter.Tendsto x Filter.atTop (nhds x₀)) :
    Filter.Tendsto (fun n => f (x n)) Filter.atTop (nhds (f x₀)) :=
  (hf x₀ hx₀).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hx, Filter.Eventually.of_forall hxF⟩)

end CarbonPricingTraffic.Aux

namespace CarbonPricingTraffic.Aux2

open Inst

/-- Lemma 3.1 (one direction): a minimizer of `⟨c, ·⟩` over `F` uses only cheapest paths. -/
lemma vi_wardrop (N : Inst) (c : N.Flow) (x : N.Flow) (hx : x ∈ N.feasible)
    (hmin : ∀ z ∈ N.feasible, ∑ ip, c ip * x ip ≤ ∑ ip, c ip * z ip)
    (i : N.I) (p q : N.P i) (hp : 0 < x ⟨i, p⟩) : c ⟨i, p⟩ ≤ c ⟨i, q⟩ := by
  classical
  by_cases hpq : p = q
  · subst hpq; exact le_refl _
  set t := x ⟨i, p⟩
  let δ : N.Flow := Pi.single (⟨i, q⟩ : N.Path) 1 - Pi.single (⟨i, p⟩ : N.Path) 1
  let z : N.Flow := x + t • δ
  have hne : (⟨i, q⟩ : N.Path) ≠ ⟨i, p⟩ := fun h => hpq (sigma_mk_injective h).symm
  have hzF : z ∈ N.feasible := by
    refine ⟨fun k => ?_, fun i' => ?_⟩
    · simp only [z, δ, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      by_cases hk1 : k = ⟨i, q⟩
      · subst hk1; simp [Pi.single_apply, hne]; linarith [hx.1 ⟨i, q⟩]
      · by_cases hk2 : k = ⟨i, p⟩
        · subst hk2; simp [hne.symm, t]
        · simp [Pi.single_apply, hk1, hk2]; exact hx.1 k
    · simp only [z, δ, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_sub,
        Finset.sum_add_distrib, Finset.sum_sub_distrib, hx.2 i']
      have h : ∀ r : N.P i, ∑ p' : N.P i', t * ((Pi.single (⟨i, r⟩ : N.Path) (1 : ℝ) : N.Flow) ⟨i', p'⟩) =
          if i' = i then t else 0 := by
        intro r
        by_cases hi : i' = i
        · subst hi; simp [Pi.single_apply, sigma_mk_injective.eq_iff]
        · simp [Pi.single_apply, hi]
      rw [h q, h p]; ring
  have := hmin z hzF
  have hcz : ∑ ip, c ip * z ip = ∑ ip, c ip * x ip + t * (c ⟨i, q⟩ - c ⟨i, p⟩) := by
    simp only [z, δ, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_add,
      Finset.sum_add_distrib, mul_sub, Finset.sum_sub_distrib]
    simp [Pi.single_apply, mul_comm]
  rw [hcz] at this
  by_contra hc
  push Not at hc
  have := mul_neg_of_pos_of_neg hp (sub_neg.2 hc)
  linarith

end CarbonPricingTraffic.Aux2

namespace CarbonPricingTraffic.Pot

open Filter Topology Set
open Classical

variable {ι : Type} [Fintype ι]
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

lemma grad_apply (Φ : (ι → ℝ) → ℝ) (c : ι → ℝ) (x : ι → ℝ)
    (h : ∀ a, fderivWithin ℝ Φ (Set.Ici 0) x (Pi.single a 1) = c a) (d : ι → ℝ) :
    fderivWithin ℝ Φ (Set.Ici 0) x d = ∑ a, c a * d a := by
  have : d = ∑ a, d a • (Pi.single a (1:ℝ) : ι → ℝ) := by
    ext k; simp [Pi.single_apply]
  conv_lhs => rw [this]
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, h, smul_eq_mul, mul_comm]

lemma line_mem {x z : ι → ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ x + t • (z - x) := by
  intro k
  have h1 := hx k; have h2 := hz k
  simp only [Pi.zero_apply] at h1 h2
  simp only [Pi.zero_apply, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  nlinarith

lemma slope_tendsto (Φ : (ι → ℝ) → ℝ) (hd : DifferentiableOn ℝ Φ (Set.Ici 0)) {x z : ι → ℝ}
    (hx : 0 ≤ x) (hz : 0 ≤ z) :
    Tendsto (fun t => (Φ (x + t • (z - x)) - Φ x) / t) (𝓝[>] 0)
      (𝓝 (fderivWithin ℝ Φ (Set.Ici 0) x (z - x))) := by
  have hF : HasFDerivWithinAt Φ (fderivWithin ℝ Φ (Ici 0) x) (Ici 0) x :=
    (hd x hx).hasFDerivWithinAt
  have hl : HasDerivWithinAt (fun t : ℝ => x + t • (z - x)) (z - x) (Icc 0 1) 0 := by
    have := ((hasDerivAt_id (0:ℝ)).smul_const (z - x)).const_add x
    simpa using this.hasDerivWithinAt
  have hmaps : MapsTo (fun t : ℝ => x + t • (z - x)) (Icc 0 1) (Ici 0) :=
    fun t ht => line_mem hx hz ht.1 ht.2
  have hc := hF.comp_hasDerivWithinAt_of_eq 0 hl hmaps (by simp)
  rw [hasDerivWithinAt_iff_tendsto_slope] at hc
  have e : Icc (0:ℝ) 1 \ {0} = Ioc 0 1 := by
    ext t; simp only [Set.mem_sdiff, mem_Icc, mem_singleton_iff, mem_Ioc]
    constructor
    · rintro ⟨⟨h0, h1⟩, hne⟩; exact ⟨lt_of_le_of_ne h0 (Ne.symm hne), h1⟩
    · rintro ⟨h0, h1⟩; exact ⟨⟨h0.le, h1⟩, h0.ne'⟩
  rw [e, nhdsWithin_Ioc_eq_nhdsGT one_pos] at hc
  refine hc.congr' (Eventually.of_forall fun t => ?_)
  simp [slope_def_field, Function.comp]

end CarbonPricingTraffic.Pot

namespace CarbonPricingTraffic.Pot2

open Filter Topology Set CarbonPricingTraffic.Pot CarbonPricingTraffic.Aux

variable {N : Inst}

lemma feas_nonneg {x : N.Flow} (hx : x ∈ N.feasible) : (0 : N.Flow) ≤ x := fun ip => hx.1 ip

lemma line_feas {x z : N.Flow} (hx : x ∈ N.feasible) (hz : z ∈ N.feasible) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : x + t • (z - x) ∈ N.feasible := by
  have := feasible_convex N hx hz (sub_nonneg.2 ht1) ht0 (by ring)
  convert this using 1
  ext k; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring

lemma pot_slope {Φ : N.Flow → ℝ} {c : N.Flow → N.Flow} (hΦ : HasPotentialOn N.feasible Φ c)
    {x z : N.Flow} (hx : x ∈ N.feasible) (hz : z ∈ N.feasible) :
    Tendsto (fun t => (Φ (x + t • (z - x)) - Φ x) / t) (𝓝[>] 0)
      (𝓝 (∑ ip, c x ip * (z ip - x ip))) := by
  have := slope_tendsto Φ hΦ.1 (feas_nonneg hx) (feas_nonneg hz)
  rwa [grad_apply Φ (c x) x (hΦ.2 x hx)] at this

lemma ev_Ioc : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioc (0:ℝ) 1 := Ioc_mem_nhdsGT one_pos

lemma pot_grad_le {Φ : N.Flow → ℝ} {c : N.Flow → N.Flow} (hΦ : IsConvexPotential N.feasible Φ c)
    {x z : N.Flow} (hx : x ∈ N.feasible) (hz : z ∈ N.feasible) :
    ∑ ip, c x ip * (z ip - x ip) ≤ Φ z - Φ x := by
  refine le_of_tendsto (pot_slope hΦ.1 hx hz) ?_
  filter_upwards [ev_Ioc] with t ht
  rw [div_le_iff₀ ht.1]
  have hc := hΦ.2.2 (x := x) (y := z) (feas_nonneg hx) (feas_nonneg hz)
    (sub_nonneg.2 ht.2) ht.1.le (by ring)
  have e : (1 - t) • x + t • z = x + t • (z - x) := by
    ext k; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
  rw [e] at hc
  simp only [smul_eq_mul] at hc
  nlinarith

lemma pot_affine {Φ : N.Flow → ℝ} {c : N.Flow → N.Flow} (hΦ : HasPotentialOn N.feasible Φ c)
    (haff : IsAffineOnOrthant Φ) {x z : N.Flow} (hx : x ∈ N.feasible) (hz : z ∈ N.feasible) :
    ∑ ip, c x ip * (z ip - x ip) = Φ z - Φ x := by
  obtain ⟨a, b, hab⟩ := haff
  refine tendsto_nhds_unique (pot_slope hΦ hx hz) (tendsto_const_nhds.congr' ?_)
  filter_upwards [ev_Ioc] with t ht
  have hl : x + t • (z - x) ∈ Ici (0 : N.Flow) :=
    feas_nonneg (line_feas hx hz ht.1.le ht.2)
  rw [hab _ hl, hab _ (feas_nonneg hx), hab _ (feas_nonneg hz)]
  have e : ∑ k, a k * (x + t • (z - x)) k = ∑ k, a k * x k + t * (∑ k, a k * z k - ∑ k, a k * x k) := by
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_add,
      Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    congr 1; exact Finset.sum_congr rfl fun k _ => by ring
  rw [e, eq_div_iff ht.1.ne']; ring

lemma pot_contOn {Φ : N.Flow → ℝ} {c : N.Flow → N.Flow} (hΦ : HasPotentialOn N.feasible Φ c) :
    ContinuousOn Φ N.feasible :=
  hΦ.1.continuousOn.mono fun x hx => feas_nonneg hx

end CarbonPricingTraffic.Pot2
namespace CarbonPricingTraffic.Aux3

lemma lin_comb {κ : Type} [Fintype κ] (c u v : κ → ℝ) (a b : ℝ) :
    ∑ k, c k * (a * u k + b * v k) = a * ∑ k, c k * u k + b * ∑ k, c k * v k := by
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring

lemma sum_update_mul {κ : Type} [Fintype κ] [DecidableEq κ] (f a : κ → ℝ) (j : κ) (v : ℝ) :
    ∑ k, Function.update f j v k * a k = ∑ k, f k * a k + (v - f j) * a j := by
  have : ∀ k, Function.update f j v k * a k = f k * a k + (if k = j then (v - f j) * a j else 0) := by
    intro k
    by_cases hk : k = j
    · subst hk; simp; ring
    · simp [hk]
  simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

lemma pricedCost_pair {N : Inst} {J : Type} [Fintype J] (τ : N.Flow → N.Flow)
    (g : J → N.Flow → N.Flow) (price : J → ℝ) (x z : N.Flow) :
    ∑ ip, Inst.pricedCost τ g price x ip * z ip =
      ∑ ip, τ x ip * z ip + ∑ j, price j * ∑ ip, g j x ip * z ip := by
  simp only [Inst.pricedCost, add_mul, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun ip _ => by ring

end CarbonPricingTraffic.Aux3

namespace CarbonPricingTraffic.Aux4

open Inst

lemma wardrop_vi {N : Inst} (c x : N.Flow) (hx : x ∈ N.feasible)
    (hw : ∀ (i : N.I) (p q : N.P i), 0 < x ⟨i, p⟩ → c ⟨i, p⟩ ≤ c ⟨i, q⟩)
    (z : N.Flow) (hz : z ∈ N.feasible) : ∑ ip, c ip * x ip ≤ ∑ ip, c ip * z ip := by
  let μ : N.I → ℝ := fun i => Finset.univ.inf' Finset.univ_nonempty (fun p : N.P i => c ⟨i, p⟩)
  have hμle : ∀ ip : N.Path, μ ip.1 ≤ c ip := fun ip =>
    Finset.inf'_le (fun p : N.P ip.1 => c ⟨ip.1, p⟩) (Finset.mem_univ ip.2)
  have hμeq : ∀ ip : N.Path, c ip * x ip = μ ip.1 * x ip := by
    intro ⟨i, p⟩
    rcases (hx.1 ⟨i, p⟩).lt_or_eq with h | h
    · have h1 : c ⟨i, p⟩ ≤ μ i := Finset.le_inf' _ _ (fun q _ => hw i p q h)
      rw [le_antisymm h1 (hμle ⟨i, p⟩)]
    · rw [← h]; simp
  have hsum : ∀ w : N.Flow, w ∈ N.feasible → ∑ ip, μ ip.1 * w ip = ∑ i, μ i * N.d i := by
    intro w hw
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hw.2 i, Finset.mul_sum]
  calc ∑ ip, c ip * x ip = ∑ ip, μ ip.1 * x ip := Finset.sum_congr rfl fun ip _ => hμeq ip
    _ = ∑ ip, μ ip.1 * z ip := by rw [hsum x hx, hsum z hz]
    _ ≤ ∑ ip, c ip * z ip :=
      Finset.sum_le_sum fun ip _ => mul_le_mul_of_nonneg_right (hμle ip) (hz.1 ip)

lemma sum_sub_mul {κ : Type} [Fintype κ] (c u v : κ → ℝ) :
    ∑ k, c k * (u k - v k) = ∑ k, c k * u k - ∑ k, c k * v k := by
  simp only [mul_sub, Finset.sum_sub_distrib]

end CarbonPricingTraffic.Aux4

open CarbonPricingTraffic CarbonPricingTraffic.Aux CarbonPricingTraffic.Aux2
  CarbonPricingTraffic.Aux3 CarbonPricingTraffic.Aux4 CarbonPricingTraffic.Pot2 Filter Topology in
theorem solution (N : Inst) {J : Type} [Fintype J] (τ : N.Flow → N.Flow)
    (g : J → N.Flow → N.Flow) (Φ : N.Flow → ℝ) (Ψ : J → N.Flow → ℝ)
    (hΦ : IsConvexPotential N.feasible Φ τ) (hΨ : ∀ j, IsConvexPotential N.feasible (Ψ j) (g j))
    (hg : ∀ j, ∀ x ∈ N.feasible, ∀ ip, 0 ≤ g j x ip)
    (α β : J → ℝ) (hα : ∀ j, 0 < α j)
    (hG : ∀ j, ∀ x ∈ N.feasible, Inst.totalExt g j x ≤ α j * Ψ j x + β j)
    (B : J → ℝ) (hB : ∀ j, 0 ≤ B j)
    (hP : (N.feasibleP (fun j x => α j * Ψ j x + β j) B).Nonempty) :
    (∀ price : J → ℝ, N.IsKKTMultiplier Φ (fun j x => α j * Ψ j x + β j) B price →
      (∃ x, N.IsOptimalP Φ (fun j x => α j * Ψ j x + β j) B x) ∧
      ∀ x, N.IsOptimalP Φ (fun j x => α j * Ψ j x + β j) B x →
        x ∈ N.WE τ g (fun j => α j * price j) ∧ N.Respects g B x) ∧
    (∀ xs ∈ N.feasibleP (fun j x => α j * Ψ j x + β j) B,
      (N.IsOptimalP Φ (fun j x => α j * Ψ j x + β j) B xs ∧
          ∃ price, N.IsKKTMultiplier Φ (fun j x => α j * Ψ j x + β j) B price) ↔
        N.SolvesLP7 τ g (fun j x => α j * Ψ j x + β j) B xs) ∧
    ((∃ x ∈ N.feasibleP (fun j x => α j * Ψ j x + β j) B,
        ∀ j, ¬ IsAffineOnOrthant (Ψ j) → α j * Ψ j x + β j < B j) →
      ∃ price, N.IsKKTMultiplier Φ (fun j x => α j * Ψ j x + β j) B price) := by
  classical
  set h : J → N.Flow → ℝ := fun j x => α j * Ψ j x + β j with hhdef
  set FP := N.feasibleP h B with hFPdef
  have hΦc : ContinuousOn Φ N.feasible := pot_contOn hΦ.1
  have hΨc : ∀ j, ContinuousOn (Ψ j) N.feasible := fun j => pot_contOn (hΨ j).1
  have hhc : ∀ j, ContinuousOn (h j) N.feasible := fun j =>
    (continuousOn_const.mul (hΨc j)).add continuousOn_const
  -- compactness of the feasible set of (P) and existence of an optimum
  have hFPcomp : IsCompact FP := by
    have hcl : IsClosed FP := by
      have : FP = N.feasible ∩ ⋂ j, (N.feasible ∩ h j ⁻¹' Set.Iic (B j)) := by
        ext x; simp only [hFPdef, Inst.feasibleP, Set.mem_setOf_eq, Set.mem_inter_iff,
          Set.mem_iInter, Set.mem_preimage, Set.mem_Iic]
        constructor
        · rintro ⟨hx, hj⟩; exact ⟨hx, fun j => ⟨hx, hj j⟩⟩
        · rintro ⟨hx, hj⟩; exact ⟨hx, fun j => (hj j).2⟩
      rw [this]
      exact (feasible_closed N).inter (isClosed_iInter fun j =>
        (hhc j).preimage_isClosed_of_isClosed (feasible_closed N) isClosed_Iic)
    exact (feasible_compact N).of_isClosed_subset hcl fun x hx => hx.1
  have hopt_ex : ∃ x, N.IsOptimalP Φ h B x := by
    obtain ⟨x, hx, hmin⟩ := hFPcomp.exists_isMinOn hP (hΦc.mono fun x hx => hx.1)
    exact ⟨x, hx, fun y hy => hmin hy⟩
  have hval : ∀ x, N.IsOptimalP Φ h B x → N.valueP Φ h B = Φ x := fun x hx =>
    (show IsLeast (Φ '' FP) (Φ x) from ⟨⟨x, hx.1, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; exact hx.2 y hy⟩).csInf_eq
  -- the Lagrangian
  have hLdiff : ∀ (price : J → ℝ) (x y : N.Flow), N.lagrangian Φ h B price y - N.lagrangian Φ h B price x =
      (Φ y - Φ x) + ∑ j, price j * α j * (Ψ j y - Ψ j x) := by
    intro price x y
    simp only [Inst.lagrangian, hhdef]
    rw [add_sub_add_comm, ← Finset.sum_sub_distrib]
    congr 1; exact Finset.sum_congr rfl fun j _ => by ring
  have hLc : ∀ price : J → ℝ, ContinuousOn (N.lagrangian Φ h B price) N.feasible := fun price =>
    hΦc.add (continuousOn_finset_sum _ fun j _ => continuousOn_const.mul
      ((hhc j).sub continuousOn_const))
  have hLbdd : ∀ price : J → ℝ, BddBelow (N.lagrangian Φ h B price '' N.feasible) := fun price =>
    (feasible_compact N).bddBelow_image (hLc price)
  -- KKT multiplier + optimum ⇒ the optimum minimizes the Lagrangian; complementarity
  have hKKTmin : ∀ price x, N.IsKKTMultiplier Φ h B price → N.IsOptimalP Φ h B x →
      (∀ z ∈ N.feasible, N.lagrangian Φ h B price x ≤ N.lagrangian Φ h B price z) ∧
      ∀ j, price j * (h j x - B j) = 0 := by
    intro price x hK hx
    have hle : ∑ j, price j * (h j x - B j) ≤ 0 :=
      Finset.sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (hK.1 j) (sub_nonpos.2 (hx.1.2 j))
    have hinf : ∀ z ∈ N.feasible, Φ x ≤ N.lagrangian Φ h B price z := by
      intro z hz
      rw [← hval x hx, ← hK.2]
      exact csInf_le (hLbdd price) ⟨z, hz, rfl⟩
    have hLx := hinf x hx.1.1
    simp only [Inst.lagrangian] at hLx
    refine ⟨fun z hz => ?_, fun j => ?_⟩
    · have := hinf z hz; simp only [Inst.lagrangian] at this ⊢; linarith
    · have h0 : ∑ j, price j * (h j x - B j) = 0 := by linarith
      exact (Finset.sum_eq_zero_iff_of_nonpos fun j _ =>
        mul_nonpos_of_nonneg_of_nonpos (hK.1 j) (sub_nonpos.2 (hx.1.2 j))).1 h0 j (Finset.mem_univ j)
  -- first-order condition for a minimizer of the Lagrangian
  have hFO : ∀ (price : J → ℝ) (x : N.Flow), x ∈ N.feasible →
      (∀ z ∈ N.feasible, N.lagrangian Φ h B price x ≤ N.lagrangian Φ h B price z) →
      ∀ z ∈ N.feasible, 0 ≤ ∑ ip, τ x ip * (z ip - x ip) +
        ∑ j, price j * α j * ∑ ip, g j x ip * (z ip - x ip) := by
    intro price x hx hmin z hz
    have ht : Tendsto (fun t => (Φ (x + t • (z - x)) - Φ x) / t +
        ∑ j, price j * α j * ((Ψ j (x + t • (z - x)) - Ψ j x) / t)) (𝓝[>] 0)
        (𝓝 (∑ ip, τ x ip * (z ip - x ip) + ∑ j, price j * α j * ∑ ip, g j x ip * (z ip - x ip))) :=
      (pot_slope hΦ.1 hx hz).add (tendsto_finsetSum _ fun j _ =>
        (pot_slope (hΨ j).1 hx hz).const_mul _)
    refine ge_of_tendsto ht ?_
    filter_upwards [ev_Ioc] with t htt
    have hm := hmin _ (line_feas hx hz htt.1.le htt.2)
    rw [← sub_nonneg, hLdiff] at hm
    have e : (Φ (x + t • (z - x)) - Φ x) / t +
        ∑ j, price j * α j * ((Ψ j (x + t • (z - x)) - Ψ j x) / t) =
        ((Φ (x + t • (z - x)) - Φ x) + ∑ j, price j * α j * (Ψ j (x + t • (z - x)) - Ψ j x)) / t := by
      rw [add_div, Finset.sum_div]
      congr 1; exact Finset.sum_congr rfl fun j _ => by ring
    rw [e]; exact div_nonneg hm htt.1.le
  have hdir : ∀ (x z : N.Flow) (q : J → ℝ),
      ∑ ip, Inst.pricedCost τ g q x ip * z ip - ∑ ip, Inst.pricedCost τ g q x ip * x ip =
        ∑ ip, τ x ip * (z ip - x ip) + ∑ j, q j * ∑ ip, g j x ip * (z ip - x ip) := by
    intro x z q
    rw [pricedCost_pair, pricedCost_pair, sum_sub_mul]
    simp only [sum_sub_mul, mul_sub, Finset.sum_sub_distrib]
    ring
  have hswap : ∀ (price : J → ℝ) (x z : N.Flow),
      ∑ j, price j * α j * ∑ ip, g j x ip * (z ip - x ip) =
        ∑ j, (α j * price j) * ∑ ip, g j x ip * (z ip - x ip) :=
    fun price x z => Finset.sum_congr rfl fun j _ => by ring
  -- part (ii)
  have part2 : ∀ xs ∈ FP, (N.IsOptimalP Φ h B xs ∧ ∃ price, N.IsKKTMultiplier Φ h B price) ↔
      N.SolvesLP7 τ g h B xs := by
    intro xs hxs
    constructor
    · rintro ⟨hopt, price, hK⟩
      obtain ⟨hmin, hcomp⟩ := hKKTmin price xs hK hopt
      refine ⟨hxs.1, fun x hx hact => ?_⟩
      have hfo := hFO price xs hxs.1 hmin x hx
      have hneg : ∑ j, price j * α j * ∑ ip, g j xs ip * (x ip - xs ip) ≤ 0 := by
        refine Finset.sum_nonpos fun j _ => ?_
        by_cases hp : price j = 0
        · simp [hp]
        · have hj : h j xs = B j := by
            have := hcomp j
            rcases mul_eq_zero.1 this with h1 | h1
            · exact absurd h1 hp
            · linarith
          exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hK.1 j) (hα j).le) (hact j hj)
      rw [sum_sub_mul] at hfo
      linarith
    · intro hLP7
      let g' : J → N.Flow → N.Flow := fun j x ip => if h j xs = B j then g j x ip else 0
      have hLP1 : N.SolvesLP1 τ g' xs := by
        refine ⟨hxs.1, fun x hx hxj => hLP7.2 x hx fun j hj => ?_⟩
        have := hxj j
        simp only [g', hj, if_true, Inst.totalExt] at this
        rw [sum_sub_mul]; linarith
      obtain ⟨lam, hlam0, hWE⟩ := (theorem_3_1 N τ g' xs hxs.1).2 hLP1
      let price : J → ℝ := fun j => if h j xs = B j then lam j / α j else 0
      have hprice0 : ∀ j, 0 ≤ price j := by
        intro j; simp only [price]; split_ifs
        · exact div_nonneg (hlam0 j) (hα j).le
        · exact le_refl _
      have hc : Inst.pricedCost τ g' lam xs = Inst.pricedCost τ g (fun j => α j * price j) xs := by
        funext ip
        simp only [Inst.pricedCost]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [g', price]
        split_ifs
        · field_simp [(hα j).ne']
        · simp
      have hVI := wardrop_vi _ xs hxs.1 hWE.2
      rw [hc] at hVI
      have hLmin : ∀ z ∈ N.feasible, N.lagrangian Φ h B price xs ≤ N.lagrangian Φ h B price z := by
        intro z hz
        rw [← sub_nonneg, hLdiff]
        have h1 := pot_grad_le hΦ hxs.1 hz
        have h2 : ∀ j, price j * α j * ∑ ip, g j xs ip * (z ip - xs ip) ≤
            price j * α j * (Ψ j z - Ψ j xs) := fun j =>
          mul_le_mul_of_nonneg_left (pot_grad_le (hΨ j) hxs.1 hz)
            (mul_nonneg (hprice0 j) (hα j).le)
        have h3 := hVI z hz
        have e := hdir xs z (fun j => α j * price j)
        rw [← hswap] at e
        linarith [Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h2 j]
      have hLxs : N.lagrangian Φ h B price xs = Φ xs := by
        simp only [Inst.lagrangian, add_eq_left]
        refine Finset.sum_eq_zero fun j _ => ?_
        by_cases hj : h j xs = B j
        · rw [hj, sub_self, mul_zero]
        · simp [price, hj]
      have hLle : ∀ y ∈ FP, N.lagrangian Φ h B price y ≤ Φ y := by
        intro y hy
        simp only [Inst.lagrangian]
        have : ∑ j, price j * (h j y - B j) ≤ 0 := Finset.sum_nonpos fun j _ =>
          mul_nonpos_of_nonneg_of_nonpos (hprice0 j) (sub_nonpos.2 (hy.2 j))
        linarith
      have hoptxs : N.IsOptimalP Φ h B xs :=
        ⟨hxs, fun y hy => by
          have := hLmin y hy.1; have := hLle y hy; linarith⟩
      refine ⟨hoptxs, price, hprice0, ?_⟩
      rw [hval xs hoptxs]
      refine (show IsLeast (N.lagrangian Φ h B price '' N.feasible) (Φ xs) from
        ⟨⟨xs, hxs.1, hLxs⟩, ?_⟩).csInf_eq
      rintro _ ⟨z, hz, rfl⟩
      rw [← hLxs]; exact hLmin z hz
  refine ⟨fun price hK => ⟨hopt_ex, fun x hx => ⟨⟨hx.1.1, fun i p q hp =>
      vi_wardrop N _ x hx.1.1 (fun z hz => ?_) i p q hp⟩,
      fun j => (hG j x hx.1.1).trans (hx.1.2 j)⟩⟩, part2, ?_⟩
  · have hfo := hFO price x hx.1.1 (hKKTmin price x hK hx).1 z hz
    have e := hdir x z (fun j => α j * price j)
    rw [hswap] at hfo
    linarith
  · rintro ⟨s, hs, hslater⟩
    obtain ⟨xo, hxo⟩ := hopt_ex
    refine ((part2 xo hxo.1).2 ⟨hxo.1.1, fun x hx hact => ?_⟩).2
    by_contra hlt
    push Not at hlt
    have hxoF := hxo.1.1
    set a := ∑ ip, τ xo ip * (x ip - xo ip) with ha
    set b := ∑ ip, τ xo ip * (s ip - xo ip) with hb
    have ha0 : a < 0 := by rw [ha, sum_sub_mul]; linarith
    have hden : 0 < |b| - a := by linarith [abs_nonneg b]
    set ε := -a / (2 * (|b| - a)) with hε
    have hε0 : 0 < ε := div_pos (by linarith) (by linarith)
    have hε1 : ε ≤ 1 / 2 := by
      rw [hε, div_le_iff₀ (by linarith)]; nlinarith [abs_nonneg b]
    set z : N.Flow := (1 - ε) • x + ε • s with hz
    have hzF : z ∈ N.feasible := feasible_convex N hx hs.1 (by linarith) hε0.le (by ring)
    have hsplit : ∀ c : N.Flow, ∑ ip, c ip * (z ip - xo ip) =
        (1 - ε) * ∑ ip, c ip * (x ip - xo ip) + ε * ∑ ip, c ip * (s ip - xo ip) := by
      intro c
      simp only [hz, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun ip _ => by ring
    have hτd : ∑ ip, τ xo ip * (z ip - xo ip) < 0 := by
      rw [hsplit, ← ha, ← hb]
      have : ε * b ≤ ε * |b| := mul_le_mul_of_nonneg_left (le_abs_self b) hε0.le
      have : ε * (|b| - a) = -a / 2 := by
        rw [hε]; field_simp
      nlinarith
    -- each budget constraint holds near `xo` along the segment towards `z`
    have hev : ∀ j, ∀ᶠ t in 𝓝[>] (0:ℝ), h j (xo + t • (z - xo)) ≤ B j := by
      intro j
      rcases (hxo.1.2 j).lt_or_eq with hin | hact'
      · -- inactive constraint: continuity
        have hcont : Tendsto (fun t => Ψ j (xo + t • (z - xo))) (𝓝[>] (0:ℝ)) (𝓝 (Ψ j xo)) := by
          have h1 := (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id (x := 𝓝 (0:ℝ)))).mul
            (pot_slope (hΨ j).1 hxoF hzF)
          rw [zero_mul] at h1
          have h2 := h1.add_const (Ψ j xo)
          rw [zero_add] at h2
          refine h2.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with t ht
          have ht0 : t ≠ 0 := (Set.mem_Ioi.1 ht).ne'
          simp only [id]; rw [mul_div_assoc', mul_div_cancel_left₀ _ ht0]; ring
        have := ((hcont.const_mul (α j)).add_const (β j)).eventually (gt_mem_nhds hin)
        filter_upwards [this] with t ht using ht.le
      · by_cases haff : IsAffineOnOrthant (Ψ j)
        · -- affine active constraint
          have hsx : ∑ ip, g j xo ip * (s ip - xo ip) ≤ 0 := by
            rw [pot_affine (hΨ j).1 haff hxoF hs.1]
            have h1 := hs.2 j
            have : α j * Ψ j s ≤ α j * Ψ j xo := by
              simp only [hhdef] at h1 hact'; linarith
            linarith [le_of_mul_le_mul_left this (hα j)]
          have hd : ∑ ip, g j xo ip * (z ip - xo ip) ≤ 0 := by
            rw [hsplit]
            have := hact j hact'
            nlinarith
          filter_upwards [ev_Ioc] with t ht
          have hl := pot_affine (hΨ j).1 haff hxoF (line_feas hxoF hzF ht.1.le ht.2)
          have e : ∑ ip, g j xo ip * ((xo + t • (z - xo)) ip - xo ip) =
              t * ∑ ip, g j xo ip * (z ip - xo ip) := by
            simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun ip _ => by ring
          rw [e] at hl
          have : Ψ j (xo + t • (z - xo)) ≤ Ψ j xo := by nlinarith [ht.1]
          simp only [hhdef] at hact' ⊢
          nlinarith [hα j]
        · -- non-affine active constraint: Slater point
          have hsl := hslater j haff
          have hsx : ∑ ip, g j xo ip * (s ip - xo ip) < 0 := by
            have h1 := pot_grad_le (hΨ j) hxoF hs.1
            have : α j * Ψ j s < α j * Ψ j xo := by
              simp only [hhdef] at hact'; linarith
            linarith [lt_of_mul_lt_mul_left this (hα j).le]
          have hd : ∑ ip, g j xo ip * (z ip - xo ip) < 0 := by
            rw [hsplit]
            have := hact j hact'
            nlinarith
          have := (pot_slope (hΨ j).1 hxoF hzF).eventually (gt_mem_nhds hd)
          filter_upwards [this, ev_Ioc] with t ht ht'
          have : Ψ j (xo + t • (z - xo)) - Ψ j xo < 0 := by
            have := (div_lt_iff₀ ht'.1).1 ht; linarith
          simp only [hhdef] at hact' ⊢
          nlinarith [hα j]
    have hΦev := (pot_slope hΦ.1 hxoF hzF).eventually (gt_mem_nhds hτd)
    obtain ⟨t, ht1, ht2, ht3⟩ := ((eventually_all.2 hev).and (ev_Ioc.and hΦev)).exists
    have hyF := line_feas hxoF hzF ht2.1.le ht2.2
    have hopt := hxo.2 _ ⟨hyF, ht1⟩
    have : Φ (xo + t • (z - xo)) - Φ xo < 0 := by
      have := (div_lt_iff₀ ht2.1).1 ht3; linarith
    linarith
