-- Prove2me | solution 1 for CarbonPricingTraffic.minimal_price_exists
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T18:45:58.249361+00:00
-- url     : https://prove2.me/submissions/e71d6961-980d-47bf-b846-f939cf9affe9

import Mathlib
import Definitions.hex_75.hex_07.Def_CarbonPricingTraffic_PiecewiseAffine
import Theorems.hex_17.hex_8c.Thm_CarbonPricingTraffic_corollary_3_1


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

namespace CarbonPricingTraffic.MinPrice

open PANetwork Filter Topology

variable {N : PANetwork}

theorem load_continuous (e : Fin N.nE) : Continuous fun x : N.PFlow => N.load x e :=
  continuous_finsetSum _ fun ip _ => by
    by_cases h : e ∈ ip.2.1
    · simp only [h, if_true]; exact continuous_apply ip
    · simp only [h, if_false]; exact continuous_const

theorem tau_contOn (hN : N.WellFormed) : ContinuousOn N.tau (N.toInst hN).feasible := by
  refine continuousOn_pi.2 fun ip => ?_
  simp only [PANetwork.tau]
  refine continuousOn_list_sum _ fun e _ => ?_
  refine (hN.2.2.2.2.2.2.1 e).comp (load_continuous e).continuousOn fun x hx => ?_
  show 0 ≤ N.load x e
  exact Finset.sum_nonneg fun ip _ => by split_ifs; exacts [hx.1 _, le_refl _]

theorem pathExt_nonneg (hN : N.WellFormed) (ip : (N.toInst hN).Path) : 0 ≤ N.pathExt ip :=
  List.sum_nonneg fun a ha => by
    obtain ⟨e, -, rfl⟩ := List.mem_map.1 ha
    exact hN.2.2.2.2.2.1 e

end CarbonPricingTraffic.MinPrice

open CarbonPricingTraffic CarbonPricingTraffic.MinPrice PANetwork Filter Topology in
theorem solution (N : PANetwork) (hN : N.WellFormed) (B : ℝ) (hB : 0 ≤ B)
    (hfeas : ∃ x ∈ (N.toInst hN).feasible, N.Gx x ≤ B) :
    ∃ q : ℝ, IsLeast {s : ℝ | 0 ≤ s ∧ ∃ x ∈ N.WEq hN s, N.Gx x ≤ B} q := by
  set T := {s : ℝ | 0 ≤ s ∧ ∃ x ∈ N.WEq hN s, N.Gx x ≤ B} with hT
  have hne : T.Nonempty := by
    obtain ⟨y, hy, hyB⟩ := hfeas
    obtain ⟨-, price, hp0, ⟨x, hx, hxB⟩, -⟩ :=
      (corollary_3_1 (N.toInst hN) N.tau (tau_contOn hN) N.pathExt (pathExt_nonneg hN)).1
        (fun _ => B) ⟨fun _ => hB, y, hy, fun _ => hyB⟩
    have hpr : price = fun _ => price () := funext fun u => by cases u; rfl
    refine ⟨price (), hp0 (), x, ?_, hxB ()⟩
    simp only [PANetwork.WEq, Inst.WE1]
    rw [← hpr]; exact hx
  have hbdd : BddBelow T := ⟨0, fun s hs => hs.1⟩
  have hcl : IsClosed T := by
    refine IsSeqClosed.isClosed fun s t hs hst => ?_
    choose x hx hxB using fun n => (hs n).2
    obtain ⟨x0, hx0, φ, hφ, hlim⟩ :=
      (Aux.feasible_compact (N.toInst hN)).tendsto_subseq fun n => (hx n).1
    have hsφ : Tendsto (fun n => s (φ n)) atTop (𝓝 t) := hst.comp hφ.tendsto_atTop
    have htau := Aux.tendsto_on (tau_contOn hN) (fun n => (hx (φ n)).1) hx0 hlim
    have hc : ∀ ip, Tendsto (fun n => Inst.pricedCost N.tau ((N.toInst hN).single N.pathExt)
        (fun _ => s (φ n)) (x (φ n)) ip) atTop
        (𝓝 (Inst.pricedCost N.tau ((N.toInst hN).single N.pathExt) (fun _ => t) x0 ip)) := by
      intro ip
      simp only [Inst.pricedCost, Inst.single, Finset.univ_unique, Finset.sum_singleton]
      exact (((continuous_apply ip).tendsto _).comp htau).add (hsφ.mul tendsto_const_nhds)
    refine ⟨ge_of_tendsto' hst fun n => (hs n).1, x0, ⟨hx0, fun i p q hp => ?_⟩, ?_⟩
    · have hev : ∀ᶠ n in atTop, 0 < x (φ n) ⟨i, p⟩ :=
        (((continuous_apply _).tendsto _).comp hlim).eventually (eventually_gt_nhds hp)
      exact le_of_tendsto_of_tendsto (hc ⟨i, p⟩) (hc ⟨i, q⟩)
        (hev.mono fun n hn => (hx (φ n)).2 i p q hn)
    · have hG : Tendsto (fun n => N.Gx (x (φ n))) atTop (𝓝 (N.Gx x0)) :=
        ((Aux.continuous_lin (N := N.toInst hN) N.pathExt).tendsto _).comp hlim
      exact le_of_tendsto' hG fun n => hxB (φ n)
  exact ⟨sInf T, hcl.csInf_mem hne hbdd, fun s hs => csInf_le hbdd hs⟩
