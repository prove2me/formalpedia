-- Prove2me | solution 1 for CarbonPricingTraffic.lemma_4_1_value_function
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T03:22:39.000019+00:00
-- url     : https://prove2.me/submissions/e42ac6e0-b766-485e-bffe-80aa76a9a6c6

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Theorems.hex_c7.hex_4b.Thm_CarbonPricingTraffic_proposition_4_1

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

namespace CarbonPricingTraffic.C51

open Filter Topology Set

theorem uniqueDiffOn_orthant {ι : Type} [Fintype ι] : UniqueDiffOn ℝ (Ici (0 : ι → ℝ)) := by
  refine uniqueDiffOn_convex (convex_Ici (0 : ι → ℝ)) ⟨fun _ => 1, ?_⟩
  rw [mem_interior]
  refine ⟨Set.pi Set.univ (fun _ => Ioi 0), fun y hy => ?_,
    isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioi), fun i _ => by simp⟩
  exact fun i => (hy i (Set.mem_univ i)).le

open Classical in
/-- `Φ + t G` is a convex potential of `c^t` (single class, constant externalities, `t ≥ 0`). -/
theorem pot_price (N : Inst) (τ : N.Flow → N.Flow) (Φ : N.Flow → ℝ)
    (hΦ : IsConvexPotential N.feasible Φ τ) (g0 : N.Path → ℝ) (t : ℝ) (ht : 0 ≤ t) :
    IsConvexPotential N.feasible (fun x => Φ x + t * N.G1 g0 x)
      (Inst.pricedCost τ (N.single g0) (fun _ => t)) := by
  obtain ⟨⟨hd, hg⟩, hc⟩ := hΦ
  set L : N.Flow →L[ℝ] ℝ := t • ∑ ip, g0 ip • ContinuousLinearMap.proj ip with hL
  have hlin : ∀ x, HasFDerivAt (fun x : N.Flow => t * N.G1 g0 x) L x := by
    intro x
    have : (fun x : N.Flow => t * N.G1 g0 x) = fun x => L x := by
      funext y
      simp only [hL, Inst.G1, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul]
    rw [this]
    exact L.hasFDerivAt
  refine ⟨⟨hd.add fun x _ => (hlin x).differentiableAt.differentiableWithinAt, fun x hx a => ?_⟩, ?_⟩
  · have hx0 : x ∈ Ici (0 : N.Flow) := hx.1
    have h1 : HasFDerivWithinAt (fun x => Φ x + t * N.G1 g0 x)
        (fderivWithin ℝ Φ (Ici 0) x + L) (Ici 0) x :=
      (hd x hx0).hasFDerivWithinAt.add (hlin x).hasFDerivWithinAt
    rw [h1.fderivWithin (uniqueDiffOn_orthant x hx0), ContinuousLinearMap.add_apply]
    have h2 := hg x hx a
    have h3 : L (Pi.single a 1) = t * g0 a := by
      simp only [hL, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply,
        ContinuousLinearMap.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ a) h
    have hp : Inst.pricedCost τ (N.single g0) (fun _ => t) x a = τ x a + t * g0 a := by
      simp only [Inst.pricedCost, Inst.single, Fintype.univ_unit, Finset.sum_singleton]
    rw [hp]
    convert congrArg₂ (· + ·) h2 h3 using 3
    all_goals (congr 1; exact Subsingleton.elim _ _)
  · refine hc.add ⟨convex_Ici 0, fun x _ y _ a b _ _ hab => le_of_eq ?_⟩
    simp only [Inst.G1, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun ip _ => by ring

end CarbonPricingTraffic.C51

open CarbonPricingTraffic CarbonPricingTraffic.C51 in
theorem solution (N : Inst) (τ : N.Flow → N.Flow) (Φ : N.Flow → ℝ)
    (hΦ : IsConvexPotential N.feasible Φ τ) (g0 : N.Path → ℝ) (hg0 : ∀ ip, 0 ≤ g0 ip) :
    let v : ℝ → ℝ := fun t => sInf ((fun y => Φ y + t * N.G1 g0 y) '' N.feasible)
    ConcaveOn ℝ (Set.Ici 0) v ∧ MonotoneOn v (Set.Ici 0) ∧
      ∀ t, 0 ≤ t → ∀ x ∈ N.WE1 τ g0 t,
        v t = Φ x + t * N.G1 g0 x ∧ ∀ μ, 0 ≤ μ → v μ ≤ v t + (μ - t) * N.G1 g0 x := by
  intro v
  have hFne : N.feasible.Nonempty := CarbonPricingTraffic.Aux.feasible_nonempty N
  have hGc : Continuous fun y : N.Flow => N.G1 g0 y := by
    simp only [Inst.G1]; fun_prop
  have hΦc : ContinuousOn Φ N.feasible :=
    hΦ.1.1.continuousOn.mono fun y hy => (fun ip => hy.1 ip : (0 : N.Flow) ≤ y)
  have hbdd : ∀ t : ℝ, BddBelow ((fun y => Φ y + t * N.G1 g0 y) '' N.feasible) := fun t =>
    (CarbonPricingTraffic.Aux.feasible_compact N).bddBelow_image
      (hΦc.add (continuous_const.mul hGc).continuousOn)
  have hle : ∀ t, ∀ y ∈ N.feasible, v t ≤ Φ y + t * N.G1 g0 y := fun t y hy =>
    csInf_le (hbdd t) ⟨y, hy, rfl⟩
  have hge : ∀ t c, (∀ y ∈ N.feasible, c ≤ Φ y + t * N.G1 g0 y) → c ≤ v t := by
    intro t c hc
    exact le_csInf (hFne.image _) (by rintro _ ⟨y, hy, rfl⟩; exact hc y hy)
  have hGnn : ∀ y ∈ N.feasible, 0 ≤ N.G1 g0 y := fun y hy =>
    Finset.sum_nonneg fun ip _ => mul_nonneg (hg0 ip) (hy.1 ip)
  refine ⟨⟨convex_Ici 0, fun a _ b _ p q hp hq hpq => ?_⟩, fun a ha b hb hab => ?_,
    fun t ht x hx => ?_⟩
  · refine hge _ _ fun y hy => ?_
    have h1 := hle a y hy
    have h2 := hle b y hy
    simp only [smul_eq_mul]
    have e : Φ y + (p * a + q * b) * N.G1 g0 y =
        p * (Φ y + a * N.G1 g0 y) + q * (Φ y + b * N.G1 g0 y) := by
      have hq' : q = 1 - p := by linarith
      subst hq'; ring
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left h1 hp, mul_le_mul_of_nonneg_left h2 hq]
  · refine hge _ _ fun y hy => (hle a y hy).trans ?_
    have := mul_le_mul_of_nonneg_right hab (hGnn y hy)
    linarith
  · have hmin := ((proposition_4_1 N _ _ (pot_price N τ Φ hΦ g0 t ht)).1 x hx.1).1 hx
    have hvt : v t = Φ x + t * N.G1 g0 x :=
      le_antisymm (hle t x hx.1) (hge t _ hmin)
    refine ⟨hvt, fun μ _ => ?_⟩
    have := hle μ x hx.1
    rw [hvt]; linarith
