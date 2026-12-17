-- Prove2me | solution 1 for CarbonPricingTraffic.corollary_4_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:38:19.448769+00:00
-- url     : https://prove2.me/submissions/f33af48f-e127-40af-aea7-77d0c09846bb

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Theorems.hex_87.hex_fb.Thm_CarbonPricingTraffic_theorem_3_1
import Theorems.hex_71.hex_0e.Thm_CarbonPricingTraffic_theorem_4_1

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

open CarbonPricingTraffic CarbonPricingTraffic.Cor41 in
theorem solution (N : Inst) {J : Type} [Fintype J] (τ : N.Flow → N.Flow)
    (Φ : N.Flow → ℝ) (hΦ : IsConvexPotential N.feasible Φ τ)
    (g0 : J → N.Path → ℝ) (hg0 : ∀ j ip, 0 ≤ g0 j ip) (B : J → ℝ)
    (hB : N.ParetoMinimal (Inst.constExt g0) B) :
    ∀ x ∈ N.feasible,
      (N.FlowImplementable τ (Inst.constExt g0) x ∧ N.Respects (Inst.constExt g0) B x) ↔
        N.IsOptimalP Φ (fun j y => Inst.totalExt (Inst.constExt g0) j y) B x := by
  classical
  intro x hx
  set Ψ : J → N.Flow → ℝ := fun j y => ∑ ip, g0 j ip * y ip with hΨ
  have hpot : ∀ j, IsConvexPotential N.feasible (Ψ j) (Inst.constExt g0 j) :=
    fun j => linear_potential (g0 j)
  have hh : (fun j y => (fun _ => (1 : ℝ)) j * Ψ j y + (fun _ => (0 : ℝ)) j) =
      (fun j y => Inst.totalExt (Inst.constExt g0) j y) := by
    funext j y; simp [hΨ, Inst.totalExt, Inst.constExt]
  have hP : (N.feasibleP (fun j y => (fun _ => (1 : ℝ)) j * Ψ j y + (fun _ => (0 : ℝ)) j) B).Nonempty := by
    rw [hh]; obtain ⟨y, hy, hr⟩ := hB.1.2; exact ⟨y, hy, hr⟩
  have T41 := theorem_4_1 N τ (Inst.constExt g0) Φ Ψ hΦ hpot (fun j _ _ ip => hg0 j ip)
    (fun _ => 1) (fun _ => 0) (fun _ => one_pos)
    (fun j y _ => by simp [hΨ, Inst.totalExt, Inst.constExt]) B hB.1.1 hP
  rw [hh] at T41
  obtain ⟨T1, T2, T3⟩ := T41
  -- a KKT multiplier exists: all constraints are affine
  obtain ⟨price, hK⟩ := T3 (by
    obtain ⟨y, hy⟩ := hP; rw [hh] at hy
    refine ⟨y, hy, fun j hna => absurd ⟨g0 j, 0, fun z _ => by simp [hΨ]⟩ hna⟩)
  constructor
  · rintro ⟨himpl, hresp⟩
    -- Pareto-minimality forces `G(x) = B`
    have hGB : ∀ j, Inst.totalExt (Inst.constExt g0) j x = B j := by
      have hfeas : N.BudgetFeasible (Inst.constExt g0) (fun j => Inst.totalExt (Inst.constExt g0) j x) :=
        ⟨fun j => Finset.sum_nonneg fun ip _ => mul_nonneg (hg0 j ip) (hx.1 ip), x, hx,
          fun j => le_refl _⟩
      have := hB.2 _ hfeas (fun j => hresp j)
      exact fun j => congrFun this j
    have hLP1 := (theorem_3_1 N τ (Inst.constExt g0) x hx).1 himpl
    have hxP : x ∈ N.feasibleP (fun j y => Inst.totalExt (Inst.constExt g0) j y) B := ⟨hx, hresp⟩
    refine ((T2 x hxP).2 ⟨hx, fun z hz hact => hLP1.2 z hz fun j => ?_⟩).1
    have := hact j (hGB j)
    simp only [Inst.constExt, Inst.totalExt, mul_sub, Finset.sum_sub_distrib] at this ⊢
    linarith
  · intro hopt
    obtain ⟨hWE, hresp⟩ := (T1 price hK).2 x hopt
    exact ⟨⟨fun j => 1 * price j, fun j => by simpa using hK.1 j, hWE⟩, hresp⟩
