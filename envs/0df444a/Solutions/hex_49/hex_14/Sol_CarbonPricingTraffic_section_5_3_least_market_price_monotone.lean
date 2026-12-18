-- Prove2me | solution 1 for CarbonPricingTraffic.section_5_3_least_market_price_monotone
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T10:02:56.048528+00:00
-- url     : https://prove2.me/submissions/f30bbede-aa51-4514-8fc0-5a7622d42da7

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_72.hex_da.Def_CarbonPricingTraffic_CreditScheme
import Theorems.hex_6b.hex_c4.Thm_CarbonPricingTraffic_section_1_2_smith_monotone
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
    (hτ : ContinuousOn τ N.feasible)
    (hmon : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible, 0 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g0 : N.Path → ℝ) (B t₀ : ℝ) (ht₀ : 0 ≤ t₀) (hB : ∃ x ∈ N.WE1 τ g0 t₀, N.G1 g0 x ≤ B) :
    ∃ ts : ℝ, 0 ≤ ts ∧ ts ≤ t₀ ∧ N.IsMarketEqPrice τ g0 B ts ∧
      (∀ t, N.IsMarketEqPrice τ g0 B t → ts ≤ t) ∧
      (∀ t, 0 ≤ t → t < ts → ∀ x ∈ N.WE1 τ g0 t, B < N.G1 g0 x) := by
  classical
  -- the priced costs: continuity, monotonicity, convex nonempty equilibrium sets
  have hpc : ∀ t : ℝ, ContinuousOn (Inst.pricedCost τ (N.single g0) (fun _ => t)) N.feasible := by
    intro t
    refine continuousOn_pi.2 fun ip => ?_
    have hc : ContinuousOn (fun y : N.Flow => ∑ j : Unit, (fun _ => t) j * N.single g0 j y ip)
        N.feasible := by
      simp only [Inst.single]; exact continuousOn_const
    exact ((continuous_apply ip).comp_continuousOn hτ).add hc
  have hpm : ∀ t : ℝ, ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      0 ≤ ∑ ip, (Inst.pricedCost τ (N.single g0) (fun _ => t) x ip -
        Inst.pricedCost τ (N.single g0) (fun _ => t) y ip) * (x ip - y ip) := by
    intro t x hx y hy
    have e : ∀ ip, Inst.pricedCost τ (N.single g0) (fun _ => t) x ip -
        Inst.pricedCost τ (N.single g0) (fun _ => t) y ip = τ x ip - τ y ip := by
      intro ip; simp [Inst.pricedCost, Inst.single]
    have hsum : ∑ ip, (Inst.pricedCost τ (N.single g0) (fun _ => t) x ip -
        Inst.pricedCost τ (N.single g0) (fun _ => t) y ip) * (x ip - y ip) =
        ∑ ip, (τ x ip - τ y ip) * (x ip - y ip) :=
      Finset.sum_congr rfl fun ip _ => by rw [e ip]
    rw [hsum]; exact hmon x hx y hy
  have hS := fun t => section_1_2_smith_monotone N _ (hpc t) (hpm t)
  have hne : ∀ t : ℝ, (N.WE1 τ g0 t).Nonempty := fun t => (hS t).2.1
  have hcvx : ∀ t : ℝ, Convex ℝ (N.WE1 τ g0 t) := fun t => (hS t).2.2.1
  have hgc : ∀ j, ContinuousOn (N.single g0 j) N.feasible := by
    intro j; show ContinuousOn (fun _ : N.Flow => fun ip => g0 ip) N.feasible
    exact continuousOn_const
  have hgraph : ∀ (ts : ℕ → ℝ) (xs : ℕ → N.Flow) (a : ℝ) (z : N.Flow),
      Filter.Tendsto ts Filter.atTop (nhds a) → Filter.Tendsto xs Filter.atTop (nhds z) →
      (∀ n, xs n ∈ N.WE1 τ g0 (ts n)) → z ∈ N.WE1 τ g0 a := by
    intro ts xs a z hts hxs hW
    exact section_3_1_wardrop_closed_graph N τ hτ (N.single g0) hgc (fun n => fun _ => ts n) xs
      (fun _ => a) z (tendsto_pi_nhds.2 fun _ => hts) hxs hW
  have hGc : Continuous fun y : N.Flow => N.G1 g0 y := continuous_lin g0
  -- the set of implementing prices in [0, t₀]
  set S : Set ℝ := {t | t ∈ Set.Icc 0 t₀ ∧ ∃ x ∈ N.WE1 τ g0 t, N.G1 g0 x ≤ B} with hSdef
  have hSclosed : IsClosed S := by
    refine IsSeqClosed.isClosed fun ts a hmem hlim => ?_
    choose xs hxs hxB using fun n => (hmem n).2
    obtain ⟨z, hzF, φ, hφ, hz⟩ := (feasible_compact N).tendsto_subseq (fun n => (hxs n).1)
    have hz' : z ∈ N.WE1 τ g0 a :=
      hgraph (fun n => ts (φ n)) (fun n => xs (φ n)) a z (hlim.comp hφ.tendsto_atTop) hz
        (fun n => hxs (φ n))
    refine ⟨isClosed_Icc.mem_of_tendsto hlim (Filter.Eventually.of_forall fun n => (hmem n).1),
      z, hz', ?_⟩
    exact le_of_tendsto ((hGc.tendsto z).comp hz) (Filter.Eventually.of_forall fun n => hxB (φ n))
  have hScpt : IsCompact S := isCompact_Icc.of_isClosed_subset hSclosed fun t ht => ht.1
  obtain ⟨x0, hx0, hx0B⟩ := hB
  have ht₀S : t₀ ∈ S := ⟨⟨ht₀, le_rfl⟩, x0, hx0, hx0B⟩
  have hts := hScpt.sInf_mem ⟨t₀, ht₀S⟩
  have hbdd : BddBelow S := hScpt.bddBelow
  set ts := sInf S with hts_def
  have below : ∀ t, 0 ≤ t → t < ts → ∀ x ∈ N.WE1 τ g0 t, B < N.G1 g0 x := by
    intro t ht0 hlt x hx
    by_contra hcon
    push Not at hcon
    have htS : t ∈ S := ⟨⟨ht0, le_trans hlt.le hts.1.2⟩, x, hx, hcon⟩
    exact absurd (csInf_le hbdd htS) (not_le.2 hlt)
  obtain ⟨x, hx, hxB⟩ := hts.2
  have hmarket : N.IsMarketEqPrice τ g0 B ts := by
    rcases hts.1.1.lt_or_eq with hpos | hz
    · -- approach ts from below
      set tn : ℕ → ℝ := fun n => ts - ts / ((n : ℝ) + 2) with htn
      have htn_lt : ∀ n, tn n < ts := fun n => by
        have : 0 < ts / ((n : ℝ) + 2) := div_pos hpos (by positivity)
        simp only [htn]; linarith
      have htn_nonneg : ∀ n, 0 ≤ tn n := fun n => by
        simp only [htn]
        have h2 : ts / ((n : ℝ) + 2) ≤ ts := div_le_self hpos.le (by
          have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          linarith)
        linarith
      have htn_lim : Filter.Tendsto tn Filter.atTop (nhds ts) := by
        have h1 : Filter.Tendsto (fun n : ℕ => ts / ((n : ℝ) + 2)) Filter.atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop
            (Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
        have := (tendsto_const_nhds (x := ts)).sub h1
        simpa using this
      choose ys hys using fun n => hne (tn n)
      obtain ⟨z, hzF, φ, hφ, hz⟩ := (feasible_compact N).tendsto_subseq (fun n => (hys n).1)
      have hz' : z ∈ N.WE1 τ g0 ts :=
        hgraph (fun n => tn (φ n)) (fun n => ys (φ n)) ts z (htn_lim.comp hφ.tendsto_atTop) hz
          (fun n => hys (φ n))
      have hzB : B ≤ N.G1 g0 z :=
        ge_of_tendsto ((hGc.tendsto z).comp hz) (Filter.Eventually.of_forall fun n =>
          (below _ (htn_nonneg _) (htn_lt _) _ (hys (φ n))).le)
      -- intermediate value on the segment [x, z] inside the convex set WE(ts)
      set f : ℝ → ℝ := fun s => N.G1 g0 ((1 - s) • x + s • z) with hf
      have hfc : Continuous f := hGc.comp (by fun_prop)
      have hf0 : f 0 = N.G1 g0 x := by simp [hf]
      have hf1 : f 1 = N.G1 g0 z := by simp [hf]
      obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc zero_le_one hfc.continuousOn
        (show B ∈ Set.Icc (f 0) (f 1) from ⟨by rw [hf0]; exact hxB, by rw [hf1]; exact hzB⟩)
      have hfs' : N.G1 g0 ((1 - s) • x + s • z) = B := hfs
      have hw : (1 - s) • x + s • z ∈ N.WE1 τ g0 ts :=
        hcvx ts hx hz' (by linarith [hs.2]) hs.1 (by ring)
      exact ⟨_, hts.1.1, hw, hfs'.le, by rw [hfs']; ring⟩
    · exact ⟨x, hts.1.1, hx, hxB, by rw [← hz]; ring⟩
  refine ⟨ts, hts.1.1, hts.1.2, hmarket, ?_, below⟩
  rintro t ⟨y, ht0, hy, hyB, -⟩
  rcases le_or_gt t t₀ with hle | hgt
  · exact csInf_le hbdd ⟨⟨ht0, hle⟩, y, hy, hyB⟩
  · exact le_trans hts.1.2 hgt.le
