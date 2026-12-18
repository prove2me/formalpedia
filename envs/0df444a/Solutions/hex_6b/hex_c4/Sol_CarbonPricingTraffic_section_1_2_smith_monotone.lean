-- Prove2me | solution 1 for CarbonPricingTraffic.section_1_2_smith_monotone
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T08:13:55.374794+00:00
-- url     : https://prove2.me/submissions/4c46018f-8207-49fd-a623-7bc894b0815d

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_29.hex_ed.Thm_CarbonPricingTraffic_lemma_3_1
import Theorems.hex_cd.hex_ea.Thm_CarbonPricingTraffic_lemma_3_1_wardrop_existence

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
theorem solution (N : Inst) (c : N.Flow → N.Flow)
    (hc : ContinuousOn c N.feasible)
    (hmon : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible, 0 ≤ ∑ ip, (c x ip - c y ip) * (x ip - y ip)) :
    (∀ x ∈ N.feasible, N.IsWardrop c x ↔ ∀ y ∈ N.feasible, 0 ≤ ∑ ip, c y ip * (y ip - x ip)) ∧
    {x | N.IsWardrop c x}.Nonempty ∧ Convex ℝ {x | N.IsWardrop c x} ∧
    IsCompact {x | N.IsWardrop c x} ∧
    ((∀ x ∈ N.feasible, ∀ y ∈ N.feasible, x ≠ y →
        0 < ∑ ip, (c x ip - c y ip) * (x ip - y ip)) → ∃! x, N.IsWardrop c x) := by
  have hconv := feasible_convex N
  have hvi : ∀ x ∈ N.feasible, N.IsWardrop c x ↔
      ∀ y ∈ N.feasible, 0 ≤ ∑ ip, c x ip * (y ip - x ip) := fun x hx => lemma_3_1 N c x hx
  have hsplit : ∀ x y : N.Flow, ∑ ip, c y ip * (y ip - x ip) =
      ∑ ip, c x ip * (y ip - x ip) + ∑ ip, (c y ip - c x ip) * (y ip - x ip) := by
    intro x y
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  -- Minty
  have hminty : ∀ x ∈ N.feasible, N.IsWardrop c x ↔
      ∀ y ∈ N.feasible, 0 ≤ ∑ ip, c y ip * (y ip - x ip) := by
    intro x hx
    constructor
    · intro hw y hy
      rw [hsplit]
      exact add_nonneg ((hvi x hx).1 hw y hy) (hmon y hy x hx)
    · intro hM
      refine (hvi x hx).2 fun z hz => ?_
      let line : ℝ → N.Flow := fun s => x + s • (z - x)
      have hline : Set.MapsTo line (Set.Icc 0 1) N.feasible := by
        intro s hs
        have e : line s = (1 - s) • x + s • z := by
          ext ip; simp only [line, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
        rw [e]
        exact hconv hx hz (by linarith [hs.2]) hs.1 (by ring)
      have hlc : Continuous line := continuous_const.add (continuous_id.smul continuous_const)
      let f : ℝ → ℝ := fun s => ∑ ip, c (line s) ip * (z ip - x ip)
      have hf : ContinuousOn f (Set.Icc 0 1) := by
        have h1 : ContinuousOn (fun s => c (line s)) (Set.Icc 0 1) := hc.comp hlc.continuousOn hline
        exact continuousOn_finset_sum _ fun ip _ =>
          ((continuous_apply ip).comp_continuousOn h1).mul continuousOn_const
      have hf0 : f 0 = ∑ ip, c x ip * (z ip - x ip) := by
        simp only [f, line, zero_smul, add_zero]
      have hT : Filter.Tendsto f (nhdsWithin 0 (Set.Ioi 0)) (nhds (f 0)) := by
        have := (hf 0 ⟨le_refl _, zero_le_one⟩).tendsto
        refine this.mono_left (nhdsWithin_le_of_mem ?_)
        exact Filter.mem_of_superset (Ioc_mem_nhdsGT one_pos) Set.Ioc_subset_Icc_self
      rw [← hf0]
      refine ge_of_tendsto hT ?_
      filter_upwards [Ioc_mem_nhdsGT (one_pos : (0:ℝ) < 1)] with s hs
      have h := hM (line s) (hline ⟨hs.1.le, hs.2⟩)
      have e : ∑ ip, c (line s) ip * (line s ip - x ip) = s * f s := by
        simp only [f, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ip _ => ?_
        simp only [line, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
      rw [e] at h
      exact nonneg_of_mul_nonneg_right (by linarith) hs.1
  have hset : {x | N.IsWardrop c x} =
      N.feasible ∩ ⋂ y ∈ N.feasible, {x | 0 ≤ ∑ ip, c y ip * (y ip - x ip)} := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · intro hw; exact ⟨hw.1, (hminty x hw.1).1 hw⟩
    · rintro ⟨hx, h⟩; exact (hminty x hx).2 h
  refine ⟨hminty, ?_, ?_, ?_, ?_⟩
  · obtain ⟨x, -, -, hw⟩ := lemma_3_1_wardrop_existence N c hc
    exact ⟨x, hw⟩
  · intro x₁ h₁ x₂ h₂ a b ha hb hab
    have hw : a • x₁ + b • x₂ ∈ N.feasible := hconv h₁.1 h₂.1 ha hb hab
    show N.IsWardrop c (a • x₁ + b • x₂)
    refine (hminty _ hw).2 fun y hy => ?_
    have e1 := (hminty x₁ h₁.1).1 h₁ y hy
    have e2 := (hminty x₂ h₂.1).1 h₂ y hy
    have e : ∑ ip, c y ip * (y ip - (a • x₁ + b • x₂) ip) =
        a * ∑ ip, c y ip * (y ip - x₁ ip) + b * ∑ ip, c y ip * (y ip - x₂ ip) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ip _ => ?_
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination (-(c y ip * y ip)) * hab
    rw [e]
    exact add_nonneg (mul_nonneg ha e1) (mul_nonneg hb e2)
  · rw [hset]
    refine (feasible_compact N).of_isClosed_subset ?_ Set.inter_subset_left
    refine (feasible_closed N).inter (isClosed_biInter fun y _ => isClosed_le continuous_const ?_)
    exact continuous_finsetSum _ fun ip _ =>
      continuous_const.mul (continuous_const.sub (continuous_apply ip))
  · intro hstrict
    obtain ⟨x, -, -, hw⟩ := lemma_3_1_wardrop_existence N c hc
    refine ⟨x, hw, fun y hy => ?_⟩
    by_contra hne
    have h1 := (hvi x hw.1).1 hw y hy.1
    have h2 := (hvi y hy.1).1 hy x hw.1
    have h3 := hstrict y hy.1 x hw.1 hne
    have e : ∑ ip, (c y ip - c x ip) * (y ip - x ip) =
        -(∑ ip, c x ip * (y ip - x ip) + ∑ ip, c y ip * (x ip - y ip)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    linarith
