-- Prove2me | solution 1 for CarbonPricingTraffic.theorem_4_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:59:57.209481+00:00
-- url     : https://prove2.me/submissions/012a7c49-a412-4010-8d05-cc8c9e5146e1

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Definitions.hex_c5.hex_db.Def_CarbonPricingTraffic_Smoothness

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

namespace CarbonPricingTraffic.WEM

open Filter Topology CarbonPricingTraffic.Aux CarbonPricingTraffic.Aux2 CarbonPricingTraffic.Aux3
  CarbonPricingTraffic.Aux4 CarbonPricingTraffic.Pot2

variable {N : Inst}

/-- Proposition 4.1 for several classes: `WE(λ)` is the set of minimizers of `Φ + ∑ λ_j Ψ_j`. -/
lemma we_iff_min_multi {J : Type} [Fintype J] {τ : N.Flow → N.Flow} {g : J → N.Flow → N.Flow}
    {Φ : N.Flow → ℝ} {Ψ : J → N.Flow → ℝ} (hΦ : IsConvexPotential N.feasible Φ τ)
    (hΨ : ∀ j, IsConvexPotential N.feasible (Ψ j) (g j)) (lam : J → ℝ) (hlam : ∀ j, 0 ≤ lam j)
    (x : N.Flow) :
    x ∈ N.WE τ g lam ↔ x ∈ N.feasible ∧ ∀ z ∈ N.feasible,
      Φ x + ∑ j, lam j * Ψ j x ≤ Φ z + ∑ j, lam j * Ψ j z := by
  constructor
  · intro hx
    refine ⟨hx.1, fun z hz => ?_⟩
    have hv := wardrop_vi _ x hx.1 hx.2 z hz
    rw [pricedCost_pair, pricedCost_pair] at hv
    have hg := pot_grad_le hΦ hx.1 hz
    rw [sum_sub_mul] at hg
    have hgj : ∑ j, lam j * (∑ ip, g j x ip * z ip - ∑ ip, g j x ip * x ip) ≤
        ∑ j, lam j * (Ψ j z - Ψ j x) := Finset.sum_le_sum fun j _ => by
      have := pot_grad_le (hΨ j) hx.1 hz
      rw [sum_sub_mul] at this
      exact mul_le_mul_of_nonneg_left this (hlam j)
    simp only [mul_sub, Finset.sum_sub_distrib] at hgj
    linarith
  · rintro ⟨hx, hmin⟩
    refine ⟨hx, fun i p q hp => vi_wardrop N _ x hx (fun z hz => ?_) i p q hp⟩
    have hlim : Tendsto (fun s => (Φ (x + s • (z - x)) - Φ x) / s +
        ∑ j, lam j * ((Ψ j (x + s • (z - x)) - Ψ j x) / s)) (𝓝[>] 0)
        (𝓝 (∑ ip, τ x ip * (z ip - x ip) + ∑ j, lam j * ∑ ip, g j x ip * (z ip - x ip))) :=
      (pot_slope hΦ.1 hx hz).add (tendsto_finsetSum _ fun j _ =>
        tendsto_const_nhds.mul (pot_slope (hΨ j).1 hx hz))
    have hge : 0 ≤ ∑ ip, τ x ip * (z ip - x ip) + ∑ j, lam j * ∑ ip, g j x ip * (z ip - x ip) := by
      refine ge_of_tendsto hlim ?_
      filter_upwards [ev_Ioc] with s hs
      have hm := hmin _ (line_feas hx hz hs.1.le hs.2)
      have hs0 : s ≠ 0 := hs.1.ne'
      have e : ((Φ (x + s • (z - x)) - Φ x) / s +
          ∑ j, lam j * ((Ψ j (x + s • (z - x)) - Ψ j x) / s)) * s =
          (Φ (x + s • (z - x)) + ∑ j, lam j * Ψ j (x + s • (z - x))) -
            (Φ x + ∑ j, lam j * Ψ j x) := by
        rw [add_mul, Finset.sum_mul]
        have : ∀ j, lam j * ((Ψ j (x + s • (z - x)) - Ψ j x) / s) * s =
            lam j * Ψ j (x + s • (z - x)) - lam j * Ψ j x := fun j => by
          rw [mul_assoc, div_mul_cancel₀ _ hs0]; ring
        simp only [this, Finset.sum_sub_distrib]
        rw [div_mul_cancel₀ _ hs0]; ring
      have h0 : 0 * s ≤ ((Φ (x + s • (z - x)) - Φ x) / s +
          ∑ j, lam j * ((Ψ j (x + s • (z - x)) - Ψ j x) / s)) * s := by
        rw [e, zero_mul]; linarith
      exact le_of_mul_le_mul_right h0 hs.1
    have hpc := pricedCost_pair τ g lam x (z - x)
    simp only [Pi.sub_apply] at hpc
    rw [← hpc] at hge
    simp only [mul_sub, Finset.sum_sub_distrib] at hge
    linarith

end CarbonPricingTraffic.WEM

open CarbonPricingTraffic CarbonPricingTraffic.Aux CarbonPricingTraffic.Aux2 CarbonPricingTraffic.Aux3
  CarbonPricingTraffic.Aux4 CarbonPricingTraffic.Pot2 CarbonPricingTraffic.WEM in
theorem solution (N : Inst) {J : Type} [Fintype J] (τ : N.Flow → N.Flow)
    (g : J → N.Flow → N.Flow) (Φ : N.Flow → ℝ) (Ψ : J → N.Flow → ℝ)
    (hΦ : IsConvexPotential N.feasible Φ τ) (hΨ : ∀ j, IsConvexPotential N.feasible (Ψ j) (g j))
    (α β : J → ℝ) (hsmooth : ∀ j, IsSmooth N (g j) (α j) (β j))
    (B : J → ℝ) (hB : ∀ j, 0 ≤ B j) (y : N.Flow) (hy : y ∈ N.feasible)
    (hyB : N.StrictlyRespects g B y) (ρ : ℝ)
    (hρ : ∑ j, Inst.totalExt g j y / B j < ρ) :
    (∀ j, 0 ≤ (sSup ((fun x => ∑ ip, τ y ip * (y ip - x ip)) '' N.feasible) + 1) /
        ((ρ - ∑ k, Inst.totalExt g k y / B k) * α j * B j)) ∧
    (N.WE τ g (fun j => (sSup ((fun x => ∑ ip, τ y ip * (y ip - x ip)) '' N.feasible) + 1) /
        ((ρ - ∑ k, Inst.totalExt g k y / B k) * α j * B j))).Nonempty ∧
    (∀ x ∈ N.WE τ g (fun j => (sSup ((fun x => ∑ ip, τ y ip * (y ip - x ip)) '' N.feasible) + 1) /
        ((ρ - ∑ k, Inst.totalExt g k y / B k) * α j * B j)),
      N.Respects g (fun j => ρ * (α j / (1 - β j)) * B j) x) ∧
    N.WE τ g (fun j => (sSup ((fun x => ∑ ip, τ y ip * (y ip - x ip)) '' N.feasible) + 1) /
        ((ρ - ∑ k, Inst.totalExt g k y / B k) * α j * B j)) =
      {x | x ∈ N.feasible ∧ ∀ z ∈ N.feasible,
        Φ x + ∑ j, (sSup ((fun x => ∑ ip, τ y ip * (y ip - x ip)) '' N.feasible) + 1) /
            ((ρ - ∑ k, Inst.totalExt g k y / B k) * α j * B j) * Ψ j x ≤
          Φ z + ∑ j, (sSup ((fun x => ∑ ip, τ y ip * (y ip - x ip)) '' N.feasible) + 1) /
            ((ρ - ∑ k, Inst.totalExt g k y / B k) * α j * B j) * Ψ j z} := by
  set D := sSup ((fun x => ∑ ip, τ y ip * (y ip - x ip)) '' N.feasible) with hDdef
  set U := ∑ k, Inst.totalExt g k y / B k with hUdef
  set lam : J → ℝ := fun j => (D + 1) / ((ρ - U) * α j * B j) with hlamdef
  have hgap_cont : Continuous fun x : N.Flow => ∑ ip, τ y ip * (y ip - x ip) :=
    continuous_finsetSum _ fun ip _ => continuous_const.mul (continuous_const.sub (continuous_apply ip))
  have hbdd := ((feasible_compact N).image_of_continuousOn hgap_cont.continuousOn).bddAbove
  have hDge : ∀ x ∈ N.feasible, ∑ ip, τ y ip * (y ip - x ip) ≤ D := fun x hx =>
    le_csSup hbdd ⟨x, hx, rfl⟩
  have hD0 : 0 ≤ D := by have := hDge y hy; simpa using this
  have hGnn : ∀ j, ∀ x ∈ N.feasible, 0 ≤ Inst.totalExt g j x := fun j x hx =>
    Finset.sum_nonneg fun ip _ => mul_nonneg ((hsmooth j).2.2.2.1 x hx ip) (hx.1 ip)
  have hBpos : ∀ j, 0 < B j := fun j => lt_of_le_of_lt (hGnn j y hy) (hyB j)
  have hρU : 0 < ρ - U := sub_pos.2 hρ
  have hα : ∀ j, 0 < α j := fun j => (hsmooth j).1
  have hβ : ∀ j, 0 < 1 - β j := fun j => sub_pos.2 (hsmooth j).2.2.1
  have hlam : ∀ j, 0 < lam j := fun j =>
    div_pos (by linarith) (mul_pos (mul_pos hρU (hα j)) (hBpos j))
  have hchar := fun x => we_iff_min_multi hΦ hΨ lam (fun j => (hlam j).le) x
  have hset : N.WE τ g lam = {x | x ∈ N.feasible ∧ ∀ z ∈ N.feasible,
      Φ x + ∑ j, lam j * Ψ j x ≤ Φ z + ∑ j, lam j * Ψ j z} := by
    ext x; exact hchar x
  refine ⟨fun j => (hlam j).le, ?_, fun x hx j => ?_, hset⟩
  · have hc : ContinuousOn (fun x => Φ x + ∑ j, lam j * Ψ j x) N.feasible :=
      (pot_contOn hΦ.1).add (continuousOn_finsetSum _ fun j _ =>
        continuousOn_const.mul (pot_contOn (hΨ j).1))
    obtain ⟨x, hx, hmin⟩ := (feasible_compact N).exists_isMinOn (feasible_nonempty N) hc
    exact ⟨x, (hchar x).2 ⟨hx, fun z hz => hmin hz⟩⟩
  · -- the variational inequality at `y`
    have hxF := hx.1
    have hv := wardrop_vi _ x hxF hx.2 y hy
    rw [pricedCost_pair, pricedCost_pair] at hv
    -- monotonicity of `τ`: `⟨τ(x), y - x⟩ ≤ ⟨τ(y), y - x⟩ ≤ D`
    have h1 := pot_grad_le hΦ hxF hy
    have h2 := pot_grad_le hΦ hy hxF
    have hmono : ∑ ip, τ x ip * (y ip - x ip) ≤ D := by
      have e : ∑ ip, τ y ip * (x ip - y ip) = -∑ ip, τ y ip * (y ip - x ip) := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [e] at h2
      linarith [hDge x hxF]
    -- smoothness, summed with weights `λ_j`
    have hsm : ∀ k, lam k * ∑ ip, g k x ip * y ip ≤
        lam k * (α k * Inst.totalExt g k y + β k * Inst.totalExt g k x) := fun k =>
      mul_le_mul_of_nonneg_left ((hsmooth k).2.2.2.2 x hxF y hy) (hlam k).le
    have hsum : ∑ k, lam k * (1 - β k) * Inst.totalExt g k x ≤
        D + ∑ k, lam k * α k * Inst.totalExt g k y := by
      have hs := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hsm k
      rw [sum_sub_mul] at hmono
      have e1 : ∑ k, lam k * (1 - β k) * Inst.totalExt g k x =
          ∑ k, lam k * Inst.totalExt g k x - ∑ k, lam k * (β k * Inst.totalExt g k x) := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
      have e2 : ∑ k, lam k * (α k * Inst.totalExt g k y + β k * Inst.totalExt g k x) =
          ∑ k, lam k * α k * Inst.totalExt g k y + ∑ k, lam k * (β k * Inst.totalExt g k x) := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [e2] at hs
      rw [e1]
      simp only [Inst.totalExt] at hs hv ⊢
      linarith
    -- rescale by `c = (D+1)/(ρ-U)`
    set c := (D + 1) / (ρ - U) with hcdef
    have hc : 0 < c := div_pos (by linarith) hρU
    have hlamc : ∀ k, lam k = c / (α k * B k) := fun k => by
      simp only [hlamdef, hcdef]; field_simp [(hα k).ne', (hBpos k).ne', hρU.ne']
    have hterm : ∀ k, lam k * (1 - β k) * Inst.totalExt g k x =
        c * ((1 - β k) / (α k * B k) * Inst.totalExt g k x) := fun k => by
      rw [hlamc]; field_simp
    have hterm2 : ∀ k, lam k * α k * Inst.totalExt g k y = c * (Inst.totalExt g k y / B k) :=
      fun k => by rw [hlamc]; field_simp [(hα k).ne']
    simp only [hterm, hterm2, ← Finset.mul_sum] at hsum
    -- `D / c ≤ ρ - U`
    have hDc : D ≤ c * (ρ - U) := by
      rw [hcdef, div_mul_cancel₀ _ hρU.ne']; linarith
    have hall : ∑ k, (1 - β k) / (α k * B k) * Inst.totalExt g k x ≤ ρ := by
      have : c * ∑ k, (1 - β k) / (α k * B k) * Inst.totalExt g k x ≤ c * ρ := by
        rw [← hUdef] at hsum; nlinarith
      exact le_of_mul_le_mul_left this hc
    have hj : (1 - β j) / (α j * B j) * Inst.totalExt g j x ≤ ρ :=
      le_trans (Finset.single_le_sum (f := fun k => (1 - β k) / (α k * B k) * Inst.totalExt g k x)
        (fun k _ => mul_nonneg (div_nonneg (hβ k).le (mul_pos (hα k) (hBpos k)).le)
          (hGnn k x hxF)) (Finset.mem_univ j)) hall
    show Inst.totalExt g j x ≤ ρ * (α j / (1 - β j)) * B j
    rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos (hα j) (hBpos j))] at hj
    have e : ρ * (α j / (1 - β j)) * B j = ρ * (α j * B j) / (1 - β j) := by
      field_simp
    rw [e, le_div_iff₀ (hβ j)]
    linarith
