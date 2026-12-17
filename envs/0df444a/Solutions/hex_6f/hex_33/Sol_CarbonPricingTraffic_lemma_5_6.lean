-- Prove2me | solution 1 for CarbonPricingTraffic.lemma_5_6
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:42:33.886058+00:00
-- url     : https://prove2.me/submissions/7d9950b5-1a09-49d8-ac1d-8fa971df9cf4

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Definitions.hex_72.hex_da.Def_CarbonPricingTraffic_CreditScheme
import Theorems.hex_71.hex_0e.Thm_CarbonPricingTraffic_theorem_4_1
import Theorems.hex_99.hex_5d.Thm_CarbonPricingTraffic_lemma_4_1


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
namespace CarbonPricingTraffic.Cor41

open Classical

/-- A linear function `x ↦ ⟨a, x⟩` is a convex potential of the constant field `a`. -/
lemma linear_potential {N : Inst} (a : N.Flow) :
    IsConvexPotential N.feasible (fun x => ∑ ip, a ip * x ip) (fun _ => a) := by
  let L : N.Flow →L[ℝ] ℝ := ∑ ip, a ip • (ContinuousLinearMap.proj ip : N.Flow →L[ℝ] ℝ)
  have hL : ∀ x, L x = ∑ ip, a ip * x ip := by
    intro x; simp [L]
  have hLf : (fun x : N.Flow => ∑ ip, a ip * x ip) = L := funext fun x => (hL x).symm
  have hint : (interior (Set.Ici (0 : N.Flow))).Nonempty := by
    refine ⟨fun _ => 1, mem_interior.2 ⟨Set.pi Set.univ fun _ => Set.Ioi 0, ?_, ?_, ?_⟩⟩
    · intro y hy ip; exact le_of_lt (hy ip (Set.mem_univ _))
    · exact isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioi
    · intro ip _; simp
  have huniq : UniqueDiffOn ℝ (Set.Ici (0 : N.Flow)) := uniqueDiffOn_convex (convex_Ici 0) hint
  refine ⟨⟨?_, fun x hx k => ?_⟩, ?_⟩
  · rw [hLf]; exact L.differentiable.differentiableOn
  · rw [hLf, (L.hasFDerivAt.hasFDerivWithinAt).fderivWithin (huniq x (fun ip => hx.1 ip)), hL]
    simp [Pi.single_apply]
  · rw [hLf]; exact L.convexOn (convex_Ici 0)

end CarbonPricingTraffic.Cor41

namespace CarbonPricingTraffic.L56

open Filter Topology CarbonPricingTraffic.Aux CarbonPricingTraffic.Aux2 CarbonPricingTraffic.Aux4
  CarbonPricingTraffic.Pot2

variable {N : Inst}

lemma pc_single (τ : N.Flow → N.Flow) (g0 : N.Path → ℝ) (t : ℝ) (x z : N.Flow) :
    ∑ ip, Inst.pricedCost τ (N.single g0) (fun _ => t) x ip * z ip =
      ∑ ip, τ x ip * z ip + t * N.G1 g0 z := by
  simp only [Inst.pricedCost, Inst.single, Inst.G1, Finset.univ_unique, Finset.sum_singleton,
    add_mul, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1; exact Finset.sum_congr rfl fun ip _ => by ring

/-- Wardrop equilibria are the minimizers of `Φ + t G` over `F` (Proposition 4.1). -/
lemma we_iff_min {τ : N.Flow → N.Flow} {Φ : N.Flow → ℝ} (hΦ : IsConvexPotential N.feasible Φ τ)
    (g0 : N.Path → ℝ) (t : ℝ) (x : N.Flow) :
    x ∈ N.WE1 τ g0 t ↔ x ∈ N.feasible ∧ ∀ z ∈ N.feasible, Φ x + t * N.G1 g0 x ≤ Φ z + t * N.G1 g0 z := by
  constructor
  · intro hx
    refine ⟨hx.1, fun z hz => ?_⟩
    have hv := wardrop_vi _ x hx.1 hx.2 z hz
    rw [pc_single, pc_single] at hv
    have hg := pot_grad_le hΦ hx.1 hz
    rw [sum_sub_mul] at hg
    linarith
  · rintro ⟨hx, hmin⟩
    refine ⟨hx, fun i p q hp => vi_wardrop N _ x hx (fun z hz => ?_) i p q hp⟩
    rw [pc_single, pc_single]
    have hlim := (pot_slope hΦ.1 hx hz).add_const (t * (N.G1 g0 z - N.G1 g0 x))
    have hge : 0 ≤ ∑ ip, τ x ip * (z ip - x ip) + t * (N.G1 g0 z - N.G1 g0 x) := by
      refine ge_of_tendsto hlim ?_
      filter_upwards [ev_Ioc] with s hs
      have hm := hmin _ (line_feas hx hz hs.1.le hs.2)
      have hG : N.G1 g0 (x + s • (z - x)) = N.G1 g0 x + s * (N.G1 g0 z - N.G1 g0 x) := by
        simp only [Inst.G1, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_add,
          Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
        congr 1; exact Finset.sum_congr rfl fun ip _ => by ring
      rw [hG] at hm
      have : 0 ≤ (Φ (x + s • (z - x)) - Φ x) / s + t * (N.G1 g0 z - N.G1 g0 x) := by
        rw [div_add' _ _ _ hs.1.ne']
        exact div_nonneg (by nlinarith) hs.1.le
      exact this
    rw [sum_sub_mul] at hge
    linarith

lemma G1_cont (g0 : N.Path → ℝ) : Continuous (N.G1 g0) := continuous_lin g0

/-- Equilibria exist for every price. -/
lemma we_nonempty {τ : N.Flow → N.Flow} {Φ : N.Flow → ℝ} (hΦ : IsConvexPotential N.feasible Φ τ)
    (g0 : N.Path → ℝ) (t : ℝ) : (N.WE1 τ g0 t).Nonempty := by
  obtain ⟨x, hx, hmin⟩ := (feasible_compact N).exists_isMinOn (feasible_nonempty N)
    ((pot_contOn hΦ.1).add (continuousOn_const.mul (G1_cont g0).continuousOn))
  exact ⟨x, (we_iff_min hΦ g0 t x).2 ⟨hx, fun z hz => hmin hz⟩⟩

/-- `WE(t)` is convex. -/
lemma we_convex {τ : N.Flow → N.Flow} {Φ : N.Flow → ℝ} (hΦ : IsConvexPotential N.feasible Φ τ)
    (g0 : N.Path → ℝ) (t : ℝ) : Convex ℝ (N.WE1 τ g0 t) := by
  intro x hx y hy a b ha hb hab
  rw [we_iff_min hΦ] at hx hy ⊢
  have hF := feasible_convex N hx.1 hy.1 ha hb hab
  refine ⟨hF, fun z hz => ?_⟩
  have hcv := hΦ.2.2 (x := x) (y := y) (feas_nonneg hx.1) (feas_nonneg hy.1) ha hb hab
  have hG : N.G1 g0 (a • x + b • y) = a * N.G1 g0 x + b * N.G1 g0 y := by
    simp only [Inst.G1, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
      Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun ip _ => by ring
  simp only [smul_eq_mul] at hcv
  rw [hG]
  have h1 := mul_le_mul_of_nonneg_left (hx.2 z hz) ha
  have h2 := mul_le_mul_of_nonneg_left (hy.2 z hz) hb
  have : a * (Φ z + t * N.G1 g0 z) + b * (Φ z + t * N.G1 g0 z) = Φ z + t * N.G1 g0 z := by
    rw [← add_mul, hab, one_mul]
  nlinarith

/-- Claim 5.1: `{t ≥ 0 | ∃ x ∈ WE(t), G(x) ∈ S}` is closed for closed `S`. -/
lemma claim_5_1 {τ : N.Flow → N.Flow} {Φ : N.Flow → ℝ} (hΦ : IsConvexPotential N.feasible Φ τ)
    (g0 : N.Path → ℝ) (S : Set ℝ) (hS : IsClosed S) :
    IsClosed {t : ℝ | 0 ≤ t ∧ ∃ x ∈ N.WE1 τ g0 t, N.G1 g0 x ∈ S} := by
  refine isClosed_of_closure_subset fun t ht => ?_
  obtain ⟨u, hu, hut⟩ := mem_closure_iff_seq_limit.1 ht
  choose hu0 x hxWE hxS using hu
  have hxF : ∀ n, x n ∈ N.feasible := fun n => (hxWE n).1
  obtain ⟨x₀, hx₀F, φ, hφ, hxt⟩ := (feasible_compact N).tendsto_subseq hxF
  have hut' := hut.comp hφ.tendsto_atTop
  have hΦc := pot_contOn hΦ.1
  refine ⟨ge_of_tendsto' hut fun n => hu0 n, x₀, (we_iff_min hΦ g0 t x₀).2 ⟨hx₀F, fun z hz => ?_⟩,
    hS.mem_of_tendsto (((G1_cont g0).tendsto _).comp hxt)
      (Eventually.of_forall fun n => hxS (φ n))⟩
  have hl : Tendsto (fun n => Φ (x (φ n)) + u (φ n) * N.G1 g0 (x (φ n))) atTop
      (𝓝 (Φ x₀ + t * N.G1 g0 x₀)) :=
    ((hΦc x₀ hx₀F).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hxt,
      Eventually.of_forall fun n => hxF (φ n)⟩)).add
      (hut'.mul (((G1_cont g0).tendsto _).comp hxt))
  have hr : Tendsto (fun n => Φ z + u (φ n) * N.G1 g0 z) atTop (𝓝 (Φ z + t * N.G1 g0 z)) :=
    tendsto_const_nhds.add (hut'.mul tendsto_const_nhds)
  exact le_of_tendsto_of_tendsto' hl hr fun n => ((we_iff_min hΦ g0 _ _).1 (hxWE (φ n))).2 z hz

end CarbonPricingTraffic.L56

namespace CarbonPricingTraffic.L56b

open Filter Topology CarbonPricingTraffic.L56

/-- By Theorem 4.1, a feasible budget is implementable: some price admits an equilibrium
respecting it. -/
lemma implementable {N : Inst} {τ : N.Flow → N.Flow} {Φ : N.Flow → ℝ}
    (hΦ : IsConvexPotential N.feasible Φ τ) (g0 : N.Path → ℝ) (hg0 : ∀ ip, 0 ≤ g0 ip)
    (B : ℝ) (hB : 0 ≤ B) (hfeas : ∃ x ∈ N.feasible, N.G1 g0 x ≤ B) :
    ∃ t, 0 ≤ t ∧ ∃ x ∈ N.WE1 τ g0 t, N.G1 g0 x ≤ B := by
  have hpot : ∀ j : Unit, IsConvexPotential N.feasible (fun x => N.G1 g0 x) (N.single g0 j) :=
    fun _ => CarbonPricingTraffic.Cor41.linear_potential g0
  have h41 := theorem_4_1 N (J := Unit) τ (N.single g0) Φ (fun _ => N.G1 g0) hΦ hpot
    (fun _ _ _ ip => hg0 ip) (fun _ => 1) (fun _ => 0) (fun _ => one_pos)
    (fun _ x _ => by simp [Inst.totalExt, Inst.single, Inst.G1]) (fun _ => B) (fun _ => hB)
    (by obtain ⟨x, hx, hxB⟩ := hfeas; exact ⟨x, hx, fun _ => by simpa using hxB⟩)
  obtain ⟨price, hprice⟩ := h41.2.2 (by
    obtain ⟨x, hx, hxB⟩ := hfeas
    exact ⟨x, ⟨hx, fun _ => by simpa using hxB⟩, fun _ hna =>
      (hna ⟨g0, 0, fun y _ => by simp [Inst.G1]⟩).elim⟩)
  obtain ⟨⟨x, hxopt⟩, hall⟩ := h41.1 price hprice
  obtain ⟨hxWE, hxR⟩ := hall x hxopt
  refine ⟨price (), hprice.1 (), x, ?_, ?_⟩
  · have : (fun j : Unit => 1 * price j) = fun _ => price () := by
      funext j; cases j; simp
    rw [this] at hxWE; exact hxWE
  · simpa [Inst.totalExt, Inst.single, Inst.G1] using hxR ()

end CarbonPricingTraffic.L56b

open CarbonPricingTraffic CarbonPricingTraffic.L56 CarbonPricingTraffic.L56b in
theorem solution (N : Inst) (τ : N.Flow → N.Flow) (Φ : N.Flow → ℝ)
    (hΦ : IsConvexPotential N.feasible Φ τ) (g0 : N.Path → ℝ) (hg0 : ∀ ip, 0 ≤ g0 ip)
    (B : ℝ) (hB : 0 ≤ B) (hfeas : ∃ x ∈ N.feasible, N.G1 g0 x ≤ B) :
    ∃ tLow : ℝ, IsLeast {t : ℝ | 0 ≤ t ∧ ∃ x ∈ N.WE1 τ g0 t, N.G1 g0 x ≤ B} tLow ∧
      ∀ t : ℝ, 0 ≤ t →
        (N.IsMarketEqPrice τ g0 B t ↔
          tLow ≤ t ∧ (t : EReal) ≤
            sSup ((fun s : ℝ => (s : EReal)) ''
              {s : ℝ | 0 ≤ s ∧ ∃ x ∈ N.WE1 τ g0 s, B ≤ N.G1 g0 x} ∪ {0})) := by
  set L := {t : ℝ | 0 ≤ t ∧ ∃ x ∈ N.WE1 τ g0 t, N.G1 g0 x ≤ B} with hLdef
  set U := {s : ℝ | 0 ≤ s ∧ ∃ x ∈ N.WE1 τ g0 s, B ≤ N.G1 g0 x} with hUdef
  have hLc : IsClosed L := claim_5_1 hΦ g0 (Set.Iic B) isClosed_Iic
  have hUc : IsClosed U := claim_5_1 hΦ g0 (Set.Ici B) isClosed_Ici
  have hLne : L.Nonempty := by
    obtain ⟨t, ht, x, hx, hxB⟩ := implementable hΦ g0 hg0 B hB hfeas
    exact ⟨t, ht, x, hx, hxB⟩
  have hLbdd : BddBelow L := ⟨0, fun t ht => ht.1⟩
  have hLow : IsLeast L (sInf L) := ⟨hLc.csInf_mem hLne hLbdd, fun t ht => csInf_le hLbdd ht⟩
  refine ⟨sInf L, hLow, fun t ht => ?_⟩
  -- monotonicity (Lemma 4.1)
  have mono := fun t₁ t₂ (h1 : 0 ≤ t₁) (h12 : t₁ < t₂) x₁ x₂ (hx1 : x₁ ∈ N.WE1 τ g0 t₁)
      (hx2 : x₂ ∈ N.WE1 τ g0 t₂) => (lemma_4_1 N τ Φ hΦ g0 hg0 t₁ t₂ h1 h12 x₁ x₂ hx1 hx2).1
  constructor
  · rintro ⟨x, ht0, hxWE, hxB, hcs⟩
    refine ⟨hLow.2 ⟨ht0, x, hxWE, hxB⟩, ?_⟩
    rcases mul_eq_zero.1 hcs with h0 | hG
    · rw [h0]; exact le_sSup (Or.inr rfl)
    · exact le_sSup (Or.inl ⟨t, ⟨ht, x, hxWE, by linarith⟩, rfl⟩)
  · rintro ⟨hlow, hup⟩
    -- an equilibrium at `t` respecting the budget
    obtain ⟨y, hyWE, hyB⟩ : ∃ y ∈ N.WE1 τ g0 t, N.G1 g0 y ≤ B := by
      obtain ⟨_, w, hw, hwB⟩ := hLow.1
      rcases hlow.lt_or_eq with hlt | heq
      · obtain ⟨y, hy⟩ := we_nonempty hΦ g0 t
        exact ⟨y, hy, (mono _ _ hLow.1.1 hlt w y hw hy).trans hwB⟩
      · exact ⟨w, heq ▸ hw, hwB⟩
    rcases ht.eq_or_lt with h0 | hpos
    · exact ⟨y, ht, hyWE, hyB, by rw [← h0]; ring⟩
    -- `t ∈ U`
    have hU : t ∈ U := by
      by_contra hnot
      have habove : ∀ s ∈ U, s < t := by
        intro s hs
        by_contra hst; push Not at hst
        rcases hst.lt_or_eq with hlt | heq
        · obtain ⟨_, w, hw, hwB⟩ := hs
          exact hnot ⟨ht, y, hyWE, hwB.trans (mono _ _ ht hlt y w hyWE hw)⟩
        · exact hnot (heq ▸ hs)
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hUc.isOpen_compl t hnot
      have hsup : sSup ((fun s : ℝ => (s : EReal)) '' U ∪ {0}) ≤ ((max (t - ε) 0 : ℝ) : EReal) := by
        refine sSup_le fun e he => ?_
        rcases he with ⟨s, hs, rfl⟩ | he
        · refine EReal.coe_le_coe_iff.2 (le_max_of_le_left ?_)
          have h1 := habove s hs
          by_contra hlt; push Not at hlt
          exact hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith) hs
        · rw [Set.mem_singleton_iff.1 he]; exact EReal.coe_le_coe_iff.2 (le_max_right _ _)
      have := EReal.coe_le_coe_iff.1 (hup.trans hsup)
      rcases max_cases (t - ε) 0 with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm] at this <;> linarith
    obtain ⟨_, z, hzWE, hzB⟩ := hU
    obtain ⟨x, hxWE, hxG⟩ := (we_convex hΦ g0 t).isPreconnected.intermediate_value hyWE hzWE
      (G1_cont g0).continuousOn ⟨hyB, hzB⟩
    exact ⟨x, ht, hxWE, hxG.le, by rw [hxG]; ring⟩
