-- Prove2me | solution 1 for CarbonPricingTraffic.theorem_3_1_potential_pareto
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:44:48.266634+00:00
-- url     : https://prove2.me/submissions/becf627b-e673-43af-9b7c-f612c1179dc5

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


/-- `Φ + t Ψ` is a convex potential of `τ + t g` for `t ≥ 0`. -/
theorem pot_add (N : Inst) (τ : N.Flow → N.Flow) (Φ : N.Flow → ℝ)
    (hΦ : IsConvexPotential N.feasible Φ τ) (g : N.Flow → N.Flow) (Ψ : N.Flow → ℝ)
    (hΨ : IsConvexPotential N.feasible Ψ g) (t : ℝ) (ht : 0 ≤ t) :
    IsConvexPotential N.feasible (fun x => Φ x + t * Ψ x)
      (Inst.pricedCost τ (fun (_ : Unit) => g) (fun _ => t)) := by
  obtain ⟨⟨hdΦ, hgΦ⟩, hcΦ⟩ := hΦ
  obtain ⟨⟨hdΨ, hgΨ⟩, hcΨ⟩ := hΨ
  refine ⟨⟨hdΦ.add (hdΨ.const_mul t), fun x hx a => ?_⟩, ?_⟩
  · have hx0 : x ∈ Ici (0 : N.Flow) := hx.1
    have h1 : HasFDerivWithinAt (fun x => Φ x + t * Ψ x)
        (fderivWithin ℝ Φ (Ici 0) x + t • fderivWithin ℝ Ψ (Ici 0) x) (Ici 0) x :=
      (hdΦ x hx0).hasFDerivWithinAt.add ((hdΨ x hx0).hasFDerivWithinAt.const_mul t)
    rw [h1.fderivWithin (uniqueDiffOn_orthant x hx0), ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, hgΦ x hx a, hgΨ x hx a, smul_eq_mul]
    simp only [Inst.pricedCost, Fintype.univ_unit, Finset.sum_singleton]
  · exact hcΦ.add (hcΨ.smul ht)

end CarbonPricingTraffic.C51

open CarbonPricingTraffic CarbonPricingTraffic.C51 in
theorem solution (N : Inst) (τ : N.Flow → N.Flow) (Φ : N.Flow → ℝ)
    (hΦ : IsConvexPotential N.feasible Φ τ) (g : N.Flow → N.Flow) (Ψ : N.Flow → ℝ)
    (hΨ : IsConvexPotential N.feasible Ψ g) (u : N.Flow) (hu : u ∈ N.feasible) :
    (¬ ∃ y ∈ N.feasible, Φ y < Φ u ∧ Ψ y < Ψ u) ↔
      ((∃ t : ℝ, 0 ≤ t ∧ u ∈ N.WE τ (fun (_ : Unit) => g) (fun _ => t)) ∨
        ∀ y ∈ N.feasible, Ψ u ≤ Ψ y) := by
  have hWE : ∀ t, 0 ≤ t → ∀ z ∈ N.feasible,
      (z ∈ N.WE τ (fun (_ : Unit) => g) (fun _ => t) ↔
        ∀ y ∈ N.feasible, Φ z + t * Ψ z ≤ Φ y + t * Ψ y) := fun t ht z hz =>
    (proposition_4_1 N _ _ (pot_add N τ Φ hΦ g Ψ hΨ t ht)).1 z hz
  constructor
  · intro hpar
    have hsub : N.feasible ⊆ Set.Ici (0 : N.Flow) :=
      fun z hz => (fun ip => hz.1 ip : (0 : N.Flow) ≤ z)
    have hFc := CarbonPricingTraffic.Aux.feasible_convex N
    -- the upward closed image `A` and the open lower orthant `U` at `(Φ u, Ψ u)`
    set A : Set (ℝ × ℝ) := {p | ∃ y ∈ N.feasible, Φ y ≤ p.1 ∧ Ψ y ≤ p.2} with hA
    set U : Set (ℝ × ℝ) := {p | p.1 < Φ u ∧ p.2 < Ψ u} with hU
    have hAc : Convex ℝ A := by
      rintro p ⟨y, hy, hy1, hy2⟩ q ⟨z, hz, hz1, hz2⟩ a b ha hb hab
      refine ⟨a • y + b • z, hFc hy hz ha hb hab, ?_, ?_⟩
      · have := hΦ.2.2 (hsub hy) (hsub hz) ha hb hab
        simp only [smul_eq_mul, Prod.fst_add, Prod.smul_fst] at this ⊢
        nlinarith [mul_le_mul_of_nonneg_left hy1 ha, mul_le_mul_of_nonneg_left hz1 hb]
      · have := hΨ.2.2 (hsub hy) (hsub hz) ha hb hab
        simp only [smul_eq_mul, Prod.snd_add, Prod.smul_snd] at this ⊢
        nlinarith [mul_le_mul_of_nonneg_left hy2 ha, mul_le_mul_of_nonneg_left hz2 hb]
    have hUc : Convex ℝ U := by
      rintro p ⟨hp1, hp2⟩ q ⟨hq1, hq2⟩ a b ha hb hab
      simp only [hU, Set.mem_setOf_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
        Prod.smul_snd, smul_eq_mul]
      have hsplit : ∀ c : ℝ, c = a * c + b * c := fun c => by rw [← add_mul, hab, one_mul]
      constructor
      · have hb1 : b * q.1 ≤ b * Φ u := mul_le_mul_of_nonneg_left hq1.le hb
        rcases ha.lt_or_eq with ha' | ha'
        · have : a * p.1 < a * Φ u := mul_lt_mul_of_pos_left hp1 ha'
          linarith [hsplit (Φ u)]
        · have hb1 : b = 1 := by rw [← ha'] at hab; linarith
          rw [← ha', hb1]; simpa using hq1
      · have hb1 : b * q.2 ≤ b * Ψ u := mul_le_mul_of_nonneg_left hq2.le hb
        rcases ha.lt_or_eq with ha' | ha'
        · have : a * p.2 < a * Ψ u := mul_lt_mul_of_pos_left hp2 ha'
          linarith [hsplit (Ψ u)]
        · have hb1 : b = 1 := by rw [← ha'] at hab; linarith
          rw [← ha', hb1]; simpa using hq2
    have hUo : IsOpen U :=
      (isOpen_lt continuous_fst continuous_const).inter (isOpen_lt continuous_snd continuous_const)
    have hdisj : Disjoint U A := by
      rw [Set.disjoint_left]
      rintro p ⟨hp1, hp2⟩ ⟨y, hy, hy1, hy2⟩
      exact hpar ⟨y, hy, lt_of_le_of_lt hy1 hp1, lt_of_le_of_lt hy2 hp2⟩
    obtain ⟨f, s, hfU, hfA⟩ := geometric_hahn_banach_open hUc hUo hAc hdisj
    set α := f (1, 0) with hα
    set β := f (0, 1) with hβ
    have hf : ∀ a b : ℝ, f (a, b) = α * a + β * b := by
      intro a b
      have : ((a, b) : ℝ × ℝ) = a • ((1 : ℝ), (0 : ℝ)) + b • ((0 : ℝ), (1 : ℝ)) := by
        ext <;> simp
      rw [this, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hα, hβ]
      ring
    have hpA : ∀ y ∈ N.feasible, s ≤ α * Φ y + β * Ψ y := by
      intro y hy
      have := hfA (Φ y, Ψ y) ⟨y, hy, le_rfl, le_rfl⟩
      rwa [hf] at this
    have hU1 : α * (Φ u - 1) + β * (Ψ u - 1) < s := by
      have := hfU (Φ u - 1, Ψ u - 1) ⟨by simp, by simp⟩
      rwa [hf] at this
    have hsu := hpA u hu
    have hαβ : 0 < α + β := by nlinarith
    -- `α ≥ 0` and `β ≥ 0` because `A` is upward closed
    have hα0 : 0 ≤ α := by
      by_contra hneg
      push Not at hneg
      set K := α * Φ u + β * Ψ u - s
      have hK : 0 ≤ K := by simp only [K]; linarith
      have hKα : 0 ≤ (K + 1) / (-α) := div_nonneg (by linarith) (by linarith)
      have hmem : (Φ u + (K + 1) / (-α), Ψ u) ∈ A :=
        ⟨u, hu, by simp only; linarith, le_rfl⟩
      have := hfA _ hmem
      rw [hf] at this
      have hne : α ≠ 0 := hneg.ne
      have e0 : α * ((K + 1) / (-α)) = -(K + 1) := by field_simp
      have e : α * (Φ u + (K + 1) / (-α)) = α * Φ u - (K + 1) := by
        rw [mul_add, e0]; ring
      simp only [K] at e
      linarith
    have hβ0 : 0 ≤ β := by
      by_contra hneg
      push Not at hneg
      set K := α * Φ u + β * Ψ u - s
      have hK : 0 ≤ K := by simp only [K]; linarith
      have hKβ : 0 ≤ (K + 1) / (-β) := div_nonneg (by linarith) (by linarith)
      have hmem : (Φ u, Ψ u + (K + 1) / (-β)) ∈ A :=
        ⟨u, hu, le_rfl, by simp only; linarith⟩
      have := hfA _ hmem
      rw [hf] at this
      have hne : β ≠ 0 := hneg.ne
      have e0 : β * ((K + 1) / (-β)) = -(K + 1) := by field_simp
      have e : β * (Ψ u + (K + 1) / (-β)) = β * Ψ u - (K + 1) := by
        rw [mul_add, e0]; ring
      simp only [K] at e
      linarith
    -- `f(Φ u, Ψ u) ≤ s` since the point is a limit of points of `U`
    have hps : α * Φ u + β * Ψ u ≤ s := by
      by_contra hgt
      push Not at hgt
      set ε := (α * Φ u + β * Ψ u - s) / (α + β)
      have hε : 0 < ε := div_pos (by linarith) hαβ
      have := hfU (Φ u - ε, Ψ u - ε) ⟨by simp [hε], by simp [hε]⟩
      rw [hf] at this
      have e : ε * (α + β) = α * Φ u + β * Ψ u - s := div_mul_cancel₀ _ hαβ.ne'
      nlinarith
    have hmin : ∀ y ∈ N.feasible, α * Φ u + β * Ψ u ≤ α * Φ y + β * Ψ y :=
      fun y hy => hps.trans (hpA y hy)
    rcases hα0.lt_or_eq with hαp | hαz
    · left
      refine ⟨β / α, div_nonneg hβ0 hαp.le, (hWE _ (div_nonneg hβ0 hαp.le) u hu).2 fun y hy => ?_⟩
      have := hmin y hy
      have e1 : Φ u + β / α * Ψ u = (α * Φ u + β * Ψ u) / α := by field_simp
      have e2 : Φ y + β / α * Ψ y = (α * Φ y + β * Ψ y) / α := by field_simp
      rw [e1, e2]
      exact div_le_div_of_nonneg_right this hαp.le
    · right
      intro y hy
      have := hmin y hy
      rw [← hαz] at this
      have hβp : 0 < β := by rw [← hαz] at hαβ; linarith
      simp only [zero_mul, zero_add] at this
      exact le_of_mul_le_mul_left this hβp
  · rintro (⟨t, ht, hut⟩ | hmin) ⟨y, hy, h1, h2⟩
    · have := (hWE t ht u hu).1 hut y hy
      nlinarith [mul_le_mul_of_nonneg_left h2.le ht]
    · exact absurd (hmin y hy) (not_le.2 h2)
