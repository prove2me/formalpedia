-- Prove2me | solution 1 for CarbonPricingTraffic.section_5_3_market_prices_closed_general
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:40:02.694976+00:00
-- url     : https://prove2.me/submissions/6a7d1c03-9806-4395-a216-c3c1f194b0ce

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Definitions.hex_c5.hex_db.Def_CarbonPricingTraffic_Smoothness
import Theorems.hex_34.hex_08.Thm_CarbonPricingTraffic_section_3_1_wardrop_closed_graph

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

open CarbonPricingTraffic CarbonPricingTraffic.Aux in
theorem solution (N : Inst) (τ : N.Flow → N.Flow)
    (hτ : ContinuousOn τ N.feasible) (g : N.Flow → N.Flow) (hg : ContinuousOn g N.feasible)
    (B : ℝ) :
    IsClosed {t : ℝ | 0 ≤ t ∧ ∃ x ∈ N.WE τ (fun (_ : Unit) => g) (fun _ => t),
      Inst.totalExt (fun (_ : Unit) => g) () x ≤ B ∧
        t * (Inst.totalExt (fun (_ : Unit) => g) () x - B) = 0} := by
  refine IsSeqClosed.isClosed fun {ts} {t₀} hmem hlim => ?_
  choose hnn xs hxW hxB hxc using hmem
  have hxF : ∀ n, xs n ∈ N.feasible := fun n => (hxW n).1
  obtain ⟨x₀, hx₀F, φ, hφ, hconv⟩ := (feasible_compact N).tendsto_subseq hxF
  have hlimφ : Filter.Tendsto (ts ∘ φ) Filter.atTop (nhds t₀) := hlim.comp hφ.tendsto_atTop
  have hlamφ : Filter.Tendsto (fun n => fun (_ : Unit) => (ts ∘ φ) n) Filter.atTop
      (nhds (fun _ => t₀)) := tendsto_pi_nhds.2 fun _ => hlimφ
  have hW0 : x₀ ∈ N.WE τ (fun (_ : Unit) => g) (fun _ => t₀) :=
    section_3_1_wardrop_closed_graph N τ hτ (fun (_ : Unit) => g) (fun _ => hg)
      (fun n => fun _ => (ts ∘ φ) n) (xs ∘ φ) (fun _ => t₀) x₀ hlamφ hconv (fun n => hxW (φ n))
  have hG : Filter.Tendsto (fun n => Inst.totalExt (fun (_ : Unit) => g) () (xs (φ n)))
      Filter.atTop (nhds (Inst.totalExt (fun (_ : Unit) => g) () x₀)) := by
    unfold Inst.totalExt
    exact tendsto_pair (tendsto_on hg (fun n => hxF (φ n)) hx₀F hconv) hconv
  refine ⟨ge_of_tendsto' hlim hnn, x₀, hW0, le_of_tendsto' hG fun n => hxB (φ n), ?_⟩
  have hprod : Filter.Tendsto (fun n => (ts ∘ φ) n *
      (Inst.totalExt (fun (_ : Unit) => g) () (xs (φ n)) - B)) Filter.atTop
      (nhds (t₀ * (Inst.totalExt (fun (_ : Unit) => g) () x₀ - B))) :=
    hlimφ.mul (hG.sub tendsto_const_nhds)
  exact tendsto_nhds_unique hprod (tendsto_const_nhds.congr fun n => (hxc (φ n)).symm)
