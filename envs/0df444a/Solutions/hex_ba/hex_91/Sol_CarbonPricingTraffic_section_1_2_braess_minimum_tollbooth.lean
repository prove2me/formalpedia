-- Prove2me | solution 1 for CarbonPricingTraffic.section_1_2_braess_minimum_tollbooth
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T17:45:00.407991+00:00
-- url     : https://prove2.me/submissions/23307a26-e1cb-4fcd-bd7e-7b7110db0d20

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

open CarbonPricingTraffic in
theorem solution :
    let N : Inst := { I := Unit, P := fun _ => Fin 3, d := fun _ => 1, d_pos := fun _ => one_pos }
    let A : Fin 5 → Fin 3 → ℝ := ![![1, 0, 1], ![1, 0, 0], ![0, 1, 0], ![0, 1, 1], ![0, 0, 1]]
    let ℓ : Fin 5 → ℝ → ℝ := ![fun z => z, fun _ => 1, fun _ => 1, fun z => z, fun _ => 0]
    let load : N.Flow → Fin 5 → ℝ := fun x e => ∑ p : Fin 3, A e p * x ⟨(), p⟩
    let c : (Fin 5 → ℝ) → N.Flow → N.Flow :=
      fun θ x ip => ∑ e : Fin 5, A e ip.2 * (ℓ e (load x e) + θ e)
    let T : N.Flow → ℝ := fun x => ∑ e : Fin 5, ℓ e (load x e) * load x e
    let rev : (Fin 5 → ℝ) → N.Flow → ℝ := fun θ x => ∑ e : Fin 5, θ e * load x e
    let xs : N.Flow := fun ip => if (ip.2 : Fin 3) = 2 then 0 else 1 / 2
    let θmc : Fin 5 → ℝ := ![1 / 2, 0, 0, 1 / 2, 0]
    -- the system optimum: `xs` is the unique minimizer of total travel time
    (xs ∈ N.feasible ∧ T xs = 3 / 2 ∧ ∀ y ∈ N.feasible, T xs ≤ T y ∧ (T y = T xs → y = xs)) ∧
    -- the toll polyhedron of `xs`
    (∀ θ : Fin 5 → ℝ, N.IsWardrop (c θ) xs ↔ θ 0 + θ 1 = θ 2 + θ 3 ∧ θ 1 + 1 / 2 ≤ θ 3 + θ 4) ∧
    -- minimum tollbooths: a toll supported on one edge `k` enforces `xs` iff `k = e₄`, `θ₄ ≥ 1/2`
    (∀ (k : Fin 5) (θ : Fin 5 → ℝ), (∀ e, e ≠ k → θ e = 0) →
      (N.IsWardrop (c θ) xs ↔ k = 4 ∧ 1 / 2 ≤ θ 4)) ∧
    -- such a single toll enforces `xs` as the unique equilibrium and collects no revenue
    (∀ t : ℝ, 1 / 2 ≤ t →
      (∀ x : N.Flow, N.IsWardrop (c (fun e => if e = 4 then t else 0)) x → x = xs) ∧
      rev (fun e => if e = 4 then t else 0) xs = 0) ∧
    -- the marginal-cost tolls `θ_e = x_e ℓ'_e(x_e)` use two tollbooths and collect `1/2`
    (N.IsWardrop (c θmc) xs ∧ rev θmc xs = 1 / 2) := by
  intro N A ℓ load c T rev xs θmc
  have hc : ∀ (θ : Fin 5 → ℝ) (x : N.Flow),
      c θ x ⟨(), 0⟩ = (x ⟨(), 0⟩ + x ⟨(), 2⟩ + θ 0) + (1 + θ 1) ∧
      c θ x ⟨(), 1⟩ = (1 + θ 2) + (x ⟨(), 1⟩ + x ⟨(), 2⟩ + θ 3) ∧
      c θ x ⟨(), 2⟩ = (x ⟨(), 0⟩ + x ⟨(), 2⟩ + θ 0) + θ 4 + (x ⟨(), 1⟩ + x ⟨(), 2⟩ + θ 3) := by
    intro θ x
    refine ⟨?_, ?_, ?_⟩ <;>
    · simp [c, load, A, ℓ, Fin.sum_univ_five, Fin.sum_univ_three] <;> ring
  have hT : ∀ x : N.Flow, T x = (x ⟨(), 0⟩ + x ⟨(), 2⟩) ^ 2 + x ⟨(), 0⟩ + x ⟨(), 1⟩ +
      (x ⟨(), 1⟩ + x ⟨(), 2⟩) ^ 2 := by
    intro x
    simp [T, load, A, ℓ, Fin.sum_univ_five, Fin.sum_univ_three]; ring
  have hrev : ∀ (θ : Fin 5 → ℝ) (x : N.Flow), rev θ x = θ 0 * (x ⟨(), 0⟩ + x ⟨(), 2⟩) +
      θ 1 * x ⟨(), 0⟩ + θ 2 * x ⟨(), 1⟩ + θ 3 * (x ⟨(), 1⟩ + x ⟨(), 2⟩) + θ 4 * x ⟨(), 2⟩ := by
    intro θ x
    simp [rev, load, A, Fin.sum_univ_five, Fin.sum_univ_three]
  have f02 : ¬((0 : Fin 3) = 2) := by decide
  have f12 : ¬((1 : Fin 3) = 2) := by decide
  have e0 : xs ⟨(), 0⟩ = 1 / 2 := by
    show (if (0 : Fin 3) = 2 then (0:ℝ) else 1 / 2) = 1 / 2; rw [if_neg f02]
  have e1 : xs ⟨(), 1⟩ = 1 / 2 := by
    show (if (1 : Fin 3) = 2 then (0:ℝ) else 1 / 2) = 1 / 2; rw [if_neg f12]
  have e2 : xs ⟨(), 2⟩ = 0 := by
    show (if (2 : Fin 3) = 2 then (0:ℝ) else 1 / 2) = 0; rw [if_pos rfl]
  have hfeas : ∀ x : N.Flow, x ∈ N.feasible ↔ 0 ≤ x ⟨(), 0⟩ ∧ 0 ≤ x ⟨(), 1⟩ ∧
      0 ≤ x ⟨(), 2⟩ ∧ x ⟨(), 0⟩ + x ⟨(), 1⟩ + x ⟨(), 2⟩ = 1 := by
    intro x
    constructor
    · rintro ⟨h0, hd⟩
      refine ⟨h0 _, h0 _, h0 _, ?_⟩
      have := hd ()
      rw [Fin.sum_univ_three] at this
      exact this
    · rintro ⟨h0, h1, h2, hs⟩
      refine ⟨fun ip => ?_, fun i => ?_⟩
      · obtain ⟨u, p⟩ := ip
        have hu : u = () := rfl
        subst hu
        fin_cases p
        · exact h0
        · exact h1
        · exact h2
      · show ∑ p : Fin 3, x ⟨i, p⟩ = 1
        rw [Fin.sum_univ_three]; exact hs
  have hext : ∀ x : N.Flow, x ⟨(), 0⟩ = 1 / 2 → x ⟨(), 1⟩ = 1 / 2 → x ⟨(), 2⟩ = 0 → x = xs := by
    intro x h0 h1 h2
    funext ip
    obtain ⟨u, p⟩ := ip
    have hu : u = () := rfl
    subst hu
    fin_cases p
    · show x ⟨(), 0⟩ = xs ⟨(), 0⟩; rw [h0, e0]
    · show x ⟨(), 1⟩ = xs ⟨(), 1⟩; rw [h1, e1]
    · show x ⟨(), 2⟩ = xs ⟨(), 2⟩; rw [h2, e2]
  have xsF : xs ∈ N.feasible := (hfeas xs).2 ⟨by rw [e0]; norm_num, by rw [e1]; norm_num,
    by rw [e2], by rw [e0, e1, e2]; norm_num⟩
  have hW : ∀ θ : Fin 5 → ℝ, N.IsWardrop (c θ) xs ↔ θ 0 + θ 1 = θ 2 + θ 3 ∧
      θ 1 + 1 / 2 ≤ θ 3 + θ 4 := by
    intro θ
    obtain ⟨c0, c1, c2⟩ := hc θ xs
    rw [e0, e2] at c0; rw [e1, e2] at c1; rw [e0, e1, e2] at c2
    constructor
    · intro hx
      have a := hx.2 () 0 1 (by rw [e0]; norm_num)
      have b := hx.2 () 1 0 (by rw [e1]; norm_num)
      have d := hx.2 () 0 2 (by rw [e0]; norm_num)
      rw [c0, c1] at a; rw [c0, c1] at b; rw [c0, c2] at d
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩
      refine ⟨xsF, fun i p q hp => ?_⟩
      have hi : i = () := rfl
      subst hi
      fin_cases p
      · fin_cases q
        · exact le_rfl
        · show c θ xs ⟨(), 0⟩ ≤ c θ xs ⟨(), 1⟩
          rw [c0, c1]; linarith
        · show c θ xs ⟨(), 0⟩ ≤ c θ xs ⟨(), 2⟩
          rw [c0, c2]; linarith
      · fin_cases q
        · show c θ xs ⟨(), 1⟩ ≤ c θ xs ⟨(), 0⟩
          rw [c0, c1]; linarith
        · exact le_rfl
        · show c θ xs ⟨(), 1⟩ ≤ c θ xs ⟨(), 2⟩
          rw [c1, c2]; linarith
      · exfalso
        change 0 < xs ⟨(), 2⟩ at hp
        rw [e2] at hp; exact lt_irrefl 0 hp
  refine ⟨⟨xsF, ?_, fun y hy => ?_⟩, hW, ?_, ?_, ?_⟩
  · rw [hT, e0, e1, e2]; norm_num
  · obtain ⟨h0, h1, h2, hs⟩ := (hfeas y).1 hy
    have key : T y = 3 / 2 + (y ⟨(), 2⟩ ^ 2 + (y ⟨(), 0⟩ - y ⟨(), 1⟩) ^ 2) / 2 := by
      rw [hT]
      have : y ⟨(), 2⟩ = 1 - y ⟨(), 0⟩ - y ⟨(), 1⟩ := by linarith
      rw [this]; ring
    have hTs : T xs = 3 / 2 := by rw [hT, e0, e1, e2]; norm_num
    refine ⟨?_, fun hTy => ?_⟩
    · rw [hTs, key]; nlinarith [sq_nonneg (y ⟨(), 2⟩), sq_nonneg (y ⟨(), 0⟩ - y ⟨(), 1⟩)]
    · rw [hTs, key] at hTy
      have hz : y ⟨(), 2⟩ ^ 2 + (y ⟨(), 0⟩ - y ⟨(), 1⟩) ^ 2 = 0 := by linarith
      have a : y ⟨(), 2⟩ = 0 := by nlinarith [sq_nonneg (y ⟨(), 2⟩), sq_nonneg (y ⟨(), 0⟩ - y ⟨(), 1⟩)]
      have b : y ⟨(), 0⟩ = y ⟨(), 1⟩ := by
        nlinarith [sq_nonneg (y ⟨(), 2⟩), sq_nonneg (y ⟨(), 0⟩ - y ⟨(), 1⟩)]
      exact hext y (by linarith) (by linarith) a
  · intro k θ hθ
    rw [hW θ]
    fin_cases k
    · have z1 := hθ 1 (by decide); have z2 := hθ 2 (by decide)
      have z3 := hθ 3 (by decide); have z4 := hθ 4 (by decide)
      constructor
      · rintro ⟨a, b⟩; exfalso; linarith
      · rintro ⟨hk, _⟩; exact absurd hk (by decide)
    · have z0 := hθ 0 (by decide); have z2 := hθ 2 (by decide)
      have z3 := hθ 3 (by decide); have z4 := hθ 4 (by decide)
      constructor
      · rintro ⟨a, b⟩; exfalso; linarith
      · rintro ⟨hk, _⟩; exact absurd hk (by decide)
    · have z0 := hθ 0 (by decide); have z1 := hθ 1 (by decide)
      have z3 := hθ 3 (by decide); have z4 := hθ 4 (by decide)
      constructor
      · rintro ⟨a, b⟩; exfalso; linarith
      · rintro ⟨hk, _⟩; exact absurd hk (by decide)
    · have z0 := hθ 0 (by decide); have z1 := hθ 1 (by decide)
      have z2 := hθ 2 (by decide); have z4 := hθ 4 (by decide)
      constructor
      · rintro ⟨a, b⟩; exfalso; linarith
      · rintro ⟨hk, _⟩; exact absurd hk (by decide)
    · have z0 := hθ 0 (by decide); have z1 := hθ 1 (by decide)
      have z2 := hθ 2 (by decide); have z3 := hθ 3 (by decide)
      constructor
      · rintro ⟨a, b⟩; exact ⟨rfl, by linarith⟩
      · rintro ⟨_, b⟩; exact ⟨by linarith, by linarith⟩
  · intro t ht
    have v0 : (if (0 : Fin 5) = 4 then t else 0) = 0 := by simp
    have v1 : (if (1 : Fin 5) = 4 then t else 0) = 0 := by simp
    have v2 : (if (2 : Fin 5) = 4 then t else 0) = 0 := by simp
    have v3 : (if (3 : Fin 5) = 4 then t else 0) = 0 := by simp
    have v4 : (if (4 : Fin 5) = 4 then t else 0) = t := by simp
    refine ⟨fun x hx => ?_, ?_⟩
    · obtain ⟨h0, h1, h2, hs⟩ := (hfeas x).1 hx.1
      obtain ⟨c0, c1, c2⟩ := hc (fun e : Fin 5 => if e = 4 then t else 0) x
      simp only [v0, v1, v2, v3] at c0 c1 c2
      rw [if_pos trivial] at c2
      have x2 : x ⟨(), 2⟩ = 0 := by
        by_contra hne
        have hp := lt_of_le_of_ne h2 (Ne.symm hne)
        have a := hx.2 () 2 0 hp
        have b := hx.2 () 2 1 hp
        rw [c2, c0] at a; rw [c2, c1] at b
        linarith
      have x0 : x ⟨(), 0⟩ ≤ 1 / 2 := by
        by_contra hne
        push Not at hne
        have a := hx.2 () 0 1 (by linarith)
        rw [c0, c1] at a
        linarith
      have x1 : x ⟨(), 1⟩ ≤ 1 / 2 := by
        by_contra hne
        push Not at hne
        have a := hx.2 () 1 0 (by linarith)
        rw [c0, c1] at a
        linarith
      exact hext x (by linarith) (by linarith) x2
    · rw [hrev]; simp only [v0, v1, v2, v3]; rw [if_pos trivial, e0, e1, e2]; ring
  · have m0 : θmc 0 = 1 / 2 := rfl
    have m1 : θmc 1 = 0 := rfl
    have m2 : θmc 2 = 0 := rfl
    have m3 : θmc 3 = 1 / 2 := rfl
    have m4 : θmc 4 = 0 := rfl
    refine ⟨(hW θmc).2 ⟨by rw [m0, m1, m2, m3]; norm_num, by rw [m1, m3, m4]; norm_num⟩, ?_⟩
    rw [hrev, m0, m1, m2, m3, m4, e0, e1, e2]; norm_num
