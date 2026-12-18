-- Prove2me | solution 1 for CarbonPricingTraffic.example_4_3_potential
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T03:53:29.077628+00:00
-- url     : https://prove2.me/submissions/16756e6c-3eec-4790-8684-242f86160f95

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Theorems.hex_f3.hex_26.Thm_CarbonPricingTraffic_example_4_3

namespace CarbonPricingTraffic.C51

open Filter Topology Set

theorem uniqueDiffOn_orthant {ι : Type} [Fintype ι] : UniqueDiffOn ℝ (Ici (0 : ι → ℝ)) := by
  refine uniqueDiffOn_convex (convex_Ici (0 : ι → ℝ)) ⟨fun _ => 1, ?_⟩
  rw [mem_interior]
  refine ⟨Set.pi Set.univ (fun _ => Ioi 0), fun y hy => ?_,
    isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioi), fun i _ => by simp⟩
  exact fun i => (hy i (Set.mem_univ i)).le


end CarbonPricingTraffic.C51

open CarbonPricingTraffic in
theorem solution :
    let N : Inst := { I := Unit, P := fun _ => Fin 3, d := fun _ => 2, d_pos := fun _ => two_pos }
    -- paths: 0 = upper (s,v,t), 1 = lower (s,w,t), 2 = zig-zag (s,v,w,t)
    let xsv : N.Flow → ℝ := fun x => x ⟨(), 0⟩ + x ⟨(), 2⟩
    let xwt : N.Flow → ℝ := fun x => x ⟨(), 1⟩ + x ⟨(), 2⟩
    let τ : N.Flow → N.Flow := fun _ ip => if (ip.2 : Fin 3) = 2 then 1 / 4 else 0
    let g : Unit → N.Flow → N.Flow := fun _ x ip =>
      if (ip.2 : Fin 3) = 0 then xsv x + 5 / 2 else
        if (ip.2 : Fin 3) = 1 then 5 / 2 + xwt x else xsv x + xwt x
    let Ψ : N.Flow → ℝ := fun x =>
      xsv x ^ 2 / 2 + xwt x ^ 2 / 2 + 5 / 2 * (x ⟨(), 0⟩ + x ⟨(), 1⟩)
    IsConvexPotential N.feasible Ψ (g ()) ∧
      ∀ t₁ t₂ : ℝ, 0 < t₁ → t₁ < 1 / 6 → 1 / 2 < t₂ →
        ∀ x₁ ∈ N.WE τ g (fun _ => t₁), ∀ x₂ ∈ N.WE τ g (fun _ => t₂),
          Ψ x₁ = 6 ∧ Ψ x₂ = 4 ∧ Inst.totalExt g () x₁ = 7 ∧ Inst.totalExt g () x₂ = 8 := by
  intro N xsv xwt τ g Ψ
  set p0 : N.Flow →L[ℝ] ℝ := ContinuousLinearMap.proj (⟨(), 0⟩ : N.Path) with hp0
  set p1 : N.Flow →L[ℝ] ℝ := ContinuousLinearMap.proj (⟨(), 1⟩ : N.Path) with hp1
  set p2 : N.Flow →L[ℝ] ℝ := ContinuousLinearMap.proj (⟨(), 2⟩ : N.Path) with hp2
  set l1 := p0 + p2 with hl1
  set l2 := p1 + p2 with hl2
  set l3 := p0 + p1 with hl3
  have hΨ : Ψ = fun x => l1 x ^ 2 / 2 + l2 x ^ 2 / 2 + 5 / 2 * l3 x := by
    funext x; simp [Ψ, xsv, xwt, l1, l2, l3, p0, p1, p2]
  have hD : ∀ x, HasFDerivAt Ψ (l1 x • l1 + l2 x • l2 + (5 / 2 : ℝ) • l3) x := by
    intro x
    rw [hΨ]
    have a1 : HasFDerivAt (fun x => l1 x ^ 2 / 2) (l1 x • l1) x := by
      have he : (fun x => l1 x ^ 2 / 2) = fun x => 1 / 2 * l1 x ^ 2 := by funext y; ring
      rw [he]
      refine ((l1.hasFDerivAt (x := x)).pow 2 |>.const_mul (1 / 2 : ℝ)).congr_fderiv ?_
      ext v; simp; ring
    have a2 : HasFDerivAt (fun x => l2 x ^ 2 / 2) (l2 x • l2) x := by
      have he : (fun x => l2 x ^ 2 / 2) = fun x => 1 / 2 * l2 x ^ 2 := by funext y; ring
      rw [he]
      refine ((l2.hasFDerivAt (x := x)).pow 2 |>.const_mul (1 / 2 : ℝ)).congr_fderiv ?_
      ext v; simp; ring
    have a3 : HasFDerivAt (fun x => 5 / 2 * l3 x) ((5 / 2 : ℝ) • l3) x :=
      (l3.hasFDerivAt (x := x)).const_mul (5 / 2)
    exact (a1.add a2).add a3
  obtain ⟨f01, f02, f10, f12, f20, f21⟩ : ((0 : Fin 3) ≠ 1) ∧ ((0 : Fin 3) ≠ 2) ∧ ((1 : Fin 3) ≠ 0) ∧
      ((1 : Fin 3) ≠ 2) ∧ ((2 : Fin 3) ≠ 0) ∧ ((2 : Fin 3) ≠ 1) := by decide
  have hall : ∀ ip : N.Path, ip = ⟨(), 0⟩ ∨ ip = ⟨(), 1⟩ ∨ ip = ⟨(), 2⟩ := by
    rintro ⟨u, p⟩
    have hu : u = () := rfl
    subst hu
    fin_cases p
    · left; rfl
    · right; left; rfl
    · right; right; rfl
  refine ⟨⟨⟨fun x _ => (hD x).differentiableAt.differentiableWithinAt, fun x hx a => ?_⟩, ?_⟩, ?_⟩
  · have hx0 : x ∈ Set.Ici (0 : N.Flow) := fun ip => hx.1 ip
    rw [(hD x).hasFDerivWithinAt.fderivWithin (C51.uniqueDiffOn_orthant x hx0)]
    rcases hall a with rfl | rfl | rfl <;>
      simp [l1, l2, l3, p0, p1, p2, g, xsv, xwt, f01, f02, f10, f12, f20, f21] <;>
      ring
  · rw [hΨ]
    have hsq : ConvexOn ℝ Set.univ (fun r : ℝ => r ^ 2) := even_two.convexOn_pow
    have c1 := hsq.comp_linearMap (l1 : N.Flow →ₗ[ℝ] ℝ)
    have c2 := hsq.comp_linearMap (l2 : N.Flow →ₗ[ℝ] ℝ)
    have c3 : ConvexOn ℝ Set.univ (l3 : N.Flow →ₗ[ℝ] ℝ) := (l3 : N.Flow →ₗ[ℝ] ℝ).convexOn convex_univ
    simp only [Set.preimage_univ] at c1 c2
    have hc := ((c1.smul (by norm_num : (0 : ℝ) ≤ 1 / 2)).add
      (c2.smul (by norm_num : (0 : ℝ) ≤ 1 / 2))).add (c3.smul (by norm_num : (0 : ℝ) ≤ 5 / 2))
    have hc' := hc.subset (Set.subset_univ _) (convex_Ici 0)
    refine hc'.congr (fun x _ => ?_)
    simp only [Pi.add_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul,
      ContinuousLinearMap.coe_coe]
    ring
  · have hex : (∀ t : ℝ, 1 / 2 < t → N.WE τ g (fun _ => t) =
          {(fun ip => if (ip.2 : Fin 3) = 2 then 2 else 0 : N.Flow)} ∧
          Inst.totalExt g () (fun ip => if (ip.2 : Fin 3) = 2 then 2 else 0 : N.Flow) = 8) ∧
        (∀ t : ℝ, 0 < t → t < 1 / 6 → N.WE τ g (fun _ => t) =
          {(fun ip => if (ip.2 : Fin 3) = 2 then 0 else 1 : N.Flow)} ∧
          Inst.totalExt g () (fun ip => if (ip.2 : Fin 3) = 2 then 0 else 1 : N.Flow) = 7) :=
      example_4_3
    intro t₁ t₂ h1 h1' h2 x₁ hx₁ x₂ hx₂
    obtain ⟨hW1, hG1⟩ := hex.2 t₁ h1 h1'
    obtain ⟨hW2, hG2⟩ := hex.1 t₂ h2
    rw [hW1, Set.mem_singleton_iff] at hx₁
    rw [hW2, Set.mem_singleton_iff] at hx₂
    subst hx₁ hx₂
    refine ⟨?_, ?_, hG1, hG2⟩
    · simp [Ψ, xsv, xwt, f20, f21, f02, f12]; norm_num
    · simp [Ψ, xsv, xwt, f20, f21, f02, f12]; norm_num
