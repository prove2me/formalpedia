-- Prove2me | solution 1 for CarbonPricingTraffic.example_4_3_middle_regime
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:36:03.880493+00:00
-- url     : https://prove2.me/submissions/308c8214-8014-4ac9-b100-3f31ad9b14bb

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Theorems.hex_c7.hex_4b.Thm_CarbonPricingTraffic_proposition_4_1
import Theorems.hex_73.hex_e9.Thm_CarbonPricingTraffic_example_4_3_potential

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
theorem solution :
    let N : Inst := { I := Unit, P := fun _ => Fin 3, d := fun _ => 2, d_pos := fun _ => two_pos }
    -- paths: 0 = upper (s,v,t), 1 = lower (s,w,t), 2 = zig-zag (s,v,w,t)
    let xsv : N.Flow → ℝ := fun x => x ⟨(), 0⟩ + x ⟨(), 2⟩
    let xwt : N.Flow → ℝ := fun x => x ⟨(), 1⟩ + x ⟨(), 2⟩
    let τ : N.Flow → N.Flow := fun _ ip => if (ip.2 : Fin 3) = 2 then 1 / 4 else 0
    let g : Unit → N.Flow → N.Flow := fun _ x ip =>
      if (ip.2 : Fin 3) = 0 then xsv x + 5 / 2 else
        if (ip.2 : Fin 3) = 1 then 5 / 2 + xwt x else xsv x + xwt x
    (∀ t : ℝ, 1 / 6 ≤ t → t ≤ 1 / 2 →
      (fun ip => if (ip.2 : Fin 3) = 2 then 3 - 2 * (1 / (4 * t)) else 1 / (4 * t) - 1 / 2 : N.Flow)
          ∈ N.WE τ g (fun _ => t) ∧
        ∀ x ∈ N.WE τ g (fun _ => t),
          Inst.totalExt g () x = 2 * (1 / (4 * t)) ^ 2 - 5 * (1 / (4 * t)) + 10) ∧
      (∀ x ∈ N.WE τ g (fun _ => 1 / 5), Inst.totalExt g () x = 55 / 8) := by
  intro N xsv xwt τ g
  have hpot : IsConvexPotential N.feasible
      (fun x : N.Flow => xsv x ^ 2 / 2 + xwt x ^ 2 / 2 + 5 / 2 * (x ⟨(), 0⟩ + x ⟨(), 1⟩)) (g ()) :=
    example_4_3_potential.1
  have hsum : ∀ f : N.Path → ℝ, ∑ ip, f ip = f ⟨(), 0⟩ + f ⟨(), 1⟩ + f ⟨(), 2⟩ := by
    intro f
    rw [Fintype.sum_sigma, Fintype.sum_unique]
    exact Fin.sum_univ_three (fun p => f ⟨default, p⟩)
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
  -- linear potential of the constant travel times
  set p2 : N.Flow →L[ℝ] ℝ := ContinuousLinearMap.proj (⟨(), 2⟩ : N.Path) with hp2
  have hΦd : ∀ x, HasFDerivAt (fun x : N.Flow => (1 / 4 : ℝ) * p2 x) ((1 / 4 : ℝ) • p2) x :=
    fun x => (p2.hasFDerivAt (x := x)).const_mul (1 / 4 : ℝ)
  have hΦ : IsConvexPotential N.feasible (fun x : N.Flow => (1 / 4 : ℝ) * p2 x) τ := by
    refine ⟨⟨fun x _ => (hΦd x).differentiableAt.differentiableWithinAt, fun x hx a => ?_⟩, ?_⟩
    · have hx0 : x ∈ Set.Ici (0 : N.Flow) := fun ip => hx.1 ip
      rw [(hΦd x).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_orthant x hx0)]
      rcases hall a with rfl | rfl | rfl <;> simp [p2, τ, f02, f12]
    · refine ⟨convex_Ici 0, fun x _ y _ a b _ _ hab => le_of_eq ?_⟩
      simp only [p2, ContinuousLinearMap.proj_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
  have hG : ∀ x : N.Flow, Inst.totalExt g () x =
      xsv x ^ 2 + xwt x ^ 2 + 5 / 2 * (x ⟨(), 0⟩ + x ⟨(), 1⟩) := by
    intro x
    simp only [Inst.totalExt]
    rw [hsum]
    simp [g, xsv, xwt, f10, f20, f21]
    ring
  have hgeq : (fun (_ : Unit) => g ()) = g := by funext u; rfl
  -- equilibria are the minimizers of `Φ + t Ψ`
  have hmin : ∀ t, 0 ≤ t → ∀ z ∈ N.WE τ g (fun _ => t), ∀ y ∈ N.feasible,
      (1 / 4 : ℝ) * p2 z + t * (xsv z ^ 2 / 2 + xwt z ^ 2 / 2 + 5 / 2 * (z ⟨(), 0⟩ + z ⟨(), 1⟩)) ≤
        (1 / 4 : ℝ) * p2 y + t * (xsv y ^ 2 / 2 + xwt y ^ 2 / 2 + 5 / 2 * (y ⟨(), 0⟩ + y ⟨(), 1⟩)) := by
    intro t ht z hz
    have h := (proposition_4_1 N _ _ (pot_add N τ _ hΦ (g ()) _ hpot t ht)).1 z hz.1
    rw [hgeq] at h
    exact h.1 hz
  have main : ∀ t : ℝ, 1 / 6 ≤ t → t ≤ 1 / 2 →
      (fun ip => if (ip.2 : Fin 3) = 2 then 3 - 2 * (1 / (4 * t)) else 1 / (4 * t) - 1 / 2 : N.Flow)
          ∈ N.WE τ g (fun _ => t) ∧
        ∀ x ∈ N.WE τ g (fun _ => t),
          Inst.totalExt g () x = 2 * (1 / (4 * t)) ^ 2 - 5 * (1 / (4 * t)) + 10 := by
    intro t ht1 ht2
    have htpos : 0 < t := by linarith
    set u := 1 / (4 * t) with hu
    have hut : t * u = 1 / 4 := by rw [hu]; field_simp
    have hu1 : 1 / 2 ≤ u := by
      rw [hu, le_div_iff₀ (by positivity)]; linarith
    have hu2 : u ≤ 3 / 2 := by
      rw [hu, div_le_iff₀ (by positivity)]; linarith
    set xm : N.Flow := fun ip => if (ip.2 : Fin 3) = 2 then 3 - 2 * u else u - 1 / 2 with hxm
    have xm0 : xm ⟨(), 0⟩ = u - 1 / 2 := by simp [xm, f02]
    have xm1 : xm ⟨(), 1⟩ = u - 1 / 2 := by simp [xm, f12]
    have xm2 : xm ⟨(), 2⟩ = 3 - 2 * u := by simp [xm]
    have hxmF : xm ∈ N.feasible := by
      refine ⟨fun ip => ?_, fun i => ?_⟩
      · rcases hall ip with rfl | rfl | rfl
        · rw [xm0]; linarith
        · rw [xm1]; linarith
        · rw [xm2]; linarith
      · have hi : i = () := rfl
        subst hi
        change ∑ p : Fin 3, xm ⟨(), p⟩ = 2
        rw [Fin.sum_univ_three]
        change xm ⟨(), 0⟩ + xm ⟨(), 1⟩ + xm ⟨(), 2⟩ = 2
        rw [xm0, xm1, xm2]; ring
    have hcost : ∀ ip, Inst.pricedCost τ g (fun _ => t) xm ip = 5 * t - 1 / 4 := by
      intro ip
      simp only [Inst.pricedCost, Fintype.univ_unit, Finset.sum_singleton]
      rcases hall ip with rfl | rfl | rfl
      · simp only [τ, g, xsv, xwt, f02, f01, if_false, if_true]
        rw [xm0, xm2]; nlinarith
      · simp only [τ, g, xsv, xwt, f12, f10, if_false, if_true]
        rw [xm1, xm2]; nlinarith
      · simp only [τ, g, xsv, xwt, f20, f21, if_false, if_true]
        rw [xm0, xm1, xm2]; nlinarith
    have hxmWE : xm ∈ N.WE τ g (fun _ => t) := by
      refine ⟨hxmF, fun i p q _ => ?_⟩
      rw [hcost, hcost]
    refine ⟨hxmWE, fun x hx => ?_⟩
    have hxF := hx.1
    have hx0 := hxF.1 ⟨(), 0⟩
    have hx1 := hxF.1 ⟨(), 1⟩
    have hx2 := hxF.1 ⟨(), 2⟩
    have hxs : x ⟨(), 0⟩ + x ⟨(), 1⟩ + x ⟨(), 2⟩ = 2 := by
      have := hxF.2 ()
      change ∑ p : Fin 3, x ⟨(), p⟩ = 2 at this
      rw [Fin.sum_univ_three] at this
      exact this
    set mid : N.Flow := fun ip => (x ip + xm ip) / 2 with hmid
    have hmidF : mid ∈ N.feasible := by
      refine ⟨fun ip => ?_, fun i => ?_⟩
      · have := hxF.1 ip; have := hxmF.1 ip
        simp only [mid]; linarith
      · have hi : i = () := rfl
        subst hi
        change ∑ p : Fin 3, mid ⟨(), p⟩ = 2
        rw [Fin.sum_univ_three]
        change (x ⟨(), 0⟩ + xm ⟨(), 0⟩) / 2 + (x ⟨(), 1⟩ + xm ⟨(), 1⟩) / 2 +
          (x ⟨(), 2⟩ + xm ⟨(), 2⟩) / 2 = 2
        rw [xm0, xm1, xm2]; linarith
    set F : N.Flow → ℝ := fun y => (1 / 4 : ℝ) * p2 y +
      t * (xsv y ^ 2 / 2 + xwt y ^ 2 / 2 + 5 / 2 * (y ⟨(), 0⟩ + y ⟨(), 1⟩)) with hF
    have h1 : F x ≤ F xm := hmin t htpos.le x hx xm hxmF
    have h2 : F xm ≤ F mid := hmin t htpos.le xm hxmWE mid hmidF
    set a := x ⟨(), 0⟩ with ha
    set b := x ⟨(), 1⟩ with hb
    set c := x ⟨(), 2⟩ with hc
    set sm := u - 1 / 2 + (3 - 2 * u) with hsm
    have Fx : F x = 1 / 4 * c + t * ((a + c) ^ 2 / 2 + (b + c) ^ 2 / 2 + 5 / 2 * (a + b)) := by
      simp only [F, xsv, xwt, p2, ContinuousLinearMap.proj_apply]
      rfl
    have Fxm : F xm = 1 / 4 * (3 - 2 * u) +
        t * (sm ^ 2 / 2 + sm ^ 2 / 2 + 5 / 2 * ((u - 1 / 2) + (u - 1 / 2))) := by
      simp only [F, xsv, xwt, p2, ContinuousLinearMap.proj_apply, xm0, xm1, xm2]
      rfl
    have Fmid : F mid = 1 / 4 * ((c + (3 - 2 * u)) / 2) +
        t * (((a + (u - 1 / 2)) / 2 + (c + (3 - 2 * u)) / 2) ^ 2 / 2 +
          ((b + (u - 1 / 2)) / 2 + (c + (3 - 2 * u)) / 2) ^ 2 / 2 +
          5 / 2 * ((a + (u - 1 / 2)) / 2 + (b + (u - 1 / 2)) / 2)) := by
      simp only [F, xsv, xwt, p2, ContinuousLinearMap.proj_apply, mid, xm0, xm1, xm2]
      rfl
    have hid : F mid = (F x + F xm) / 2 - t / 8 * ((a + c - sm) ^ 2 + (b + c - sm) ^ 2) := by
      rw [Fmid, Fx, Fxm, hsm]; ring
    have htS : t * ((a + c - sm) ^ 2 + (b + c - sm) ^ 2) ≤ 0 := by linarith
    have hS0 : (a + c - sm) ^ 2 + (b + c - sm) ^ 2 ≤ 0 := by
      by_contra hcon
      push Not at hcon
      have := mul_pos htpos hcon
      linarith
    have hA : (a + c - sm) ^ 2 = 0 :=
      le_antisymm (by linarith [sq_nonneg (b + c - sm)]) (sq_nonneg _)
    have hB : (b + c - sm) ^ 2 = 0 :=
      le_antisymm (by linarith [sq_nonneg (a + c - sm)]) (sq_nonneg _)
    have e1 : a + c = sm := by
      have := (pow_eq_zero_iff (n := 2) (by norm_num)).1 hA; linarith
    have e2 : b + c = sm := by
      have := (pow_eq_zero_iff (n := 2) (by norm_num)).1 hB; linarith
    have hGx : Inst.totalExt g () x = (a + c) ^ 2 + (b + c) ^ 2 + 5 / 2 * (a + b) := by
      rw [hG]
    have hab : a + b = 2 * (u - 1 / 2) := by linarith
    rw [hGx, e1, e2, hab, hsm]; ring
  refine ⟨main, fun x hx => ?_⟩
  have := (main (1 / 5) (by norm_num) (by norm_num)).2 x hx
  rw [this]; norm_num
