-- Prove2me | solution 1 for CarbonPricingTraffic.section_5_3_market_equilibrium_iff_vi
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T09:29:45.802136+00:00
-- url     : https://prove2.me/submissions/fa896ec7-c029-47b6-acef-9b31623d40c3

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Theorems.hex_fd.hex_26.Thm_CarbonPricingTraffic_section_5_3_market_kkt_feasible

namespace CarbonPricingTraffic.MVI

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

end CarbonPricingTraffic.MVI

open CarbonPricingTraffic CarbonPricingTraffic.MVI in
theorem solution (N : Inst) {J : Type} [Fintype J]
    (τ : N.Flow → N.Flow) (g0 : J → N.Path → ℝ) (B : J → ℝ) (x : N.Flow) :
    (∃ price : J → ℝ, (∀ j, 0 ≤ price j) ∧ x ∈ N.WE τ (Inst.constExt g0) price ∧
        N.Respects (Inst.constExt g0) B x ∧
        ∀ j, price j * (Inst.totalExt (Inst.constExt g0) j x - B j) = 0) ↔
      (x ∈ N.feasible ∧ N.Respects (Inst.constExt g0) B x ∧
        ∀ y ∈ N.feasible, N.Respects (Inst.constExt g0) B y →
          ∑ ip, τ x ip * x ip ≤ ∑ ip, τ x ip * y ip) := by
  classical
  set c : N.Flow := τ x with hc
  have hpot := linear_potential (N := N) c
  have hcont : ContinuousOn (fun _ : N.Flow => c) N.feasible := continuousOn_const
  have key : ∀ hB : ∃ y ∈ N.feasible, N.Respects (Inst.constExt g0) B y,
      ((∃ price : J → ℝ, (∀ j, 0 ≤ price j) ∧ x ∈ N.WE (fun _ => c) (Inst.constExt g0) price ∧
        N.Respects (Inst.constExt g0) B x ∧
        ∀ j, price j * (Inst.totalExt (Inst.constExt g0) j x - B j) = 0) ↔
      N.IsOptimalP (fun y => ∑ ip, c ip * y ip)
        (fun j y => Inst.totalExt (Inst.constExt g0) j y) B x) := fun hB =>
    (section_5_3_market_kkt_feasible N (fun _ => c) hcont _ hpot g0 B hB).1 x
  constructor
  · rintro ⟨price, hp, hx, hxB, hcs⟩
    have hopt := (key ⟨x, hx.1, hxB⟩).1 ⟨price, hp, hx, hxB, hcs⟩
    exact ⟨hx.1, hxB, fun y hy hyB => hopt.2 y ⟨hy, hyB⟩⟩
  · rintro ⟨hxF, hxB, hvi⟩
    exact (key ⟨x, hxF, hxB⟩).2 ⟨⟨hxF, hxB⟩, fun y hy => hvi y hy.1 hy.2⟩
