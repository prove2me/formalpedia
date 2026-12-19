-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_affine_nonsymmetric_reciprocity_fails
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T21:36:18.578193+00:00
-- url     : https://prove2.me/submissions/ab5050ad-fcbf-4247-873f-6df63ccb1ded

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

set_option maxHeartbeats 1000000 in
open CarbonPricingTraffic in
theorem solution :
    let N : Inst := { I := Fin 2, P := fun _ => Fin 2, d := fun _ => 1, d_pos := fun _ => one_pos }
    let A : N.Path → N.Path → ℝ := fun p q =>
      (if p = q then 1 else 0) + (if p.1 = 0 ∧ p.2 = 0 ∧ q.1 = 1 ∧ q.2 = 0 then 1 else 0)
    let τ : N.Flow → N.Flow := fun x p => ∑ q, A p q * x q
    let g0 : Fin 2 → N.Path → ℝ := fun j ip => if ip.1 = j ∧ ip.2 = 0 then 1 else 0
    let x₀ : N.Flow := fun ip => ![![1 / 4, 3 / 4], ![1 / 2, 1 / 2]] ip.1 ip.2
    let x₁ : N.Flow := fun ip => ![![5 / 16, 11 / 16], ![3 / 8, 5 / 8]] ip.1 ip.2
    let x₂ : N.Flow := fun ip => ![![1 / 8, 7 / 8], ![1 / 2, 1 / 2]] ip.1 ip.2
    let c : (Fin 2 → ℝ) → N.Flow → N.Flow := fun l => Inst.pricedCost τ (Inst.constExt g0) l
    (∀ z : N.Flow, z ≠ 0 → 0 < ∑ p, z p * ∑ q, A p q * z q) ∧
    x₀ ∈ N.WE τ (Inst.constExt g0) 0 ∧ x₁ ∈ N.WE τ (Inst.constExt g0) ![0, 1 / 4] ∧
    x₂ ∈ N.WE τ (Inst.constExt g0) ![1 / 4, 0] ∧
    (∀ ip : N.Path, ∀ q : N.P ip.1, c 0 x₀ ip = c 0 x₀ ⟨ip.1, q⟩ ∧
      c ![0, 1 / 4] x₁ ip = c ![0, 1 / 4] x₁ ⟨ip.1, q⟩ ∧
      c ![1 / 4, 0] x₂ ip = c ![1 / 4, 0] x₂ ⟨ip.1, q⟩) ∧
    Inst.totalExt (Inst.constExt g0) 0 x₁ - Inst.totalExt (Inst.constExt g0) 0 x₀ = 1 / 16 ∧
    Inst.totalExt (Inst.constExt g0) 1 x₂ - Inst.totalExt (Inst.constExt g0) 1 x₀ = 0 := by
  intro N A τ g0 x₀ x₁ x₂ c
  have hsum : ∀ f : N.Path → ℝ, ∑ p, f p =
      f ⟨0, 0⟩ + f ⟨0, 1⟩ + (f ⟨1, 0⟩ + f ⟨1, 1⟩) := by
    intro f
    rw [Fintype.sum_sigma, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  have hsumP : ∀ (i : N.I) (f : Fin 2 → ℝ), ∑ p : N.P i, f p = f 0 + f 1 :=
    fun _ f => Fin.sum_univ_two f
  have hτ : ∀ (x : N.Flow) (ip : N.Path), τ x ip =
      x ip + (if ip.1 = 0 ∧ ip.2 = 0 then x ⟨1, 0⟩ else 0) := by
    rintro x ⟨i, p⟩
    simp only [τ, A, hsum]
    fin_cases i <;> fin_cases p <;> simp <;> ring
  have hc : ∀ (l : Fin 2 → ℝ) (x : N.Flow) (ip : N.Path), c l x ip =
      x ip + (if ip.1 = 0 ∧ ip.2 = 0 then x ⟨1, 0⟩ else 0) +
        (if ip.2 = 0 then l ip.1 else 0) := by
    rintro l x ⟨i, p⟩
    simp only [c, Inst.pricedCost, hτ, Inst.constExt, g0, Fin.sum_univ_two]
    fin_cases i <;> fin_cases p <;> simp
  have hG : ∀ (j : Fin 2) (x : N.Flow), Inst.totalExt (Inst.constExt g0) j x = x ⟨j, 0⟩ := by
    intro j x
    simp only [Inst.totalExt, Inst.constExt, g0, hsum]
    fin_cases j <;> simp
  have hWE : ∀ (l : Fin 2 → ℝ) (x : N.Flow), (∀ ip, 0 ≤ x ip) →
      (∀ i : N.I, x ⟨i, 0⟩ + x ⟨i, 1⟩ = 1) →
      (∀ (ip : N.Path) (q : N.P ip.1), c l x ip = c l x ⟨ip.1, q⟩) →
      x ∈ N.WE τ (Inst.constExt g0) l := by
    intro l x hnn hd heq
    refine ⟨⟨hnn, fun i => ?_⟩, fun i p q _ => le_of_eq (heq ⟨i, p⟩ q)⟩
    rw [hsumP]; exact hd i
  have hall : ∀ (l : Fin 2 → ℝ) (x : N.Flow),
      (∀ ip : N.Path, ∀ q : N.P ip.1, c l x ip = c l x ⟨ip.1, q⟩) ↔
      (c l x ⟨0, 0⟩ = c l x ⟨0, 1⟩ ∧ c l x ⟨1, 0⟩ = c l x ⟨1, 1⟩) := by
    intro l x
    constructor
    · intro h; exact ⟨h ⟨0, 0⟩ 1, h ⟨1, 0⟩ 1⟩
    · rintro ⟨h0, h1⟩ ⟨i, p⟩ q
      fin_cases i <;> fin_cases p <;> fin_cases q <;> simp_all
  have e0 : c 0 x₀ ⟨0, 0⟩ = c 0 x₀ ⟨0, 1⟩ ∧ c 0 x₀ ⟨1, 0⟩ = c 0 x₀ ⟨1, 1⟩ := by
    simp only [hc]; simp [x₀]; norm_num
  have e1 : c ![0, 1 / 4] x₁ ⟨0, 0⟩ = c ![0, 1 / 4] x₁ ⟨0, 1⟩ ∧
      c ![0, 1 / 4] x₁ ⟨1, 0⟩ = c ![0, 1 / 4] x₁ ⟨1, 1⟩ := by
    simp only [hc]; simp [x₁]; norm_num
  have e2 : c ![1 / 4, 0] x₂ ⟨0, 0⟩ = c ![1 / 4, 0] x₂ ⟨0, 1⟩ ∧
      c ![1 / 4, 0] x₂ ⟨1, 0⟩ = c ![1 / 4, 0] x₂ ⟨1, 1⟩ := by
    simp only [hc]; simp [x₂]; norm_num
  have hpath : ∀ ip : N.Path, ip = ⟨0, 0⟩ ∨ ip = ⟨0, 1⟩ ∨ ip = ⟨1, 0⟩ ∨ ip = ⟨1, 1⟩ := by
    rintro ⟨i, p⟩; fin_cases i <;> fin_cases p <;> simp
  have hnn : ∀ (M : Fin 2 → Fin 2 → ℝ), (∀ i p, 0 ≤ M i p) → ∀ ip : N.Path, 0 ≤ M ip.1 ip.2 :=
    fun M h ip => h _ _
  refine ⟨fun z hz => ?_, ?_, ?_, ?_, fun ip q => ⟨(hall _ _).2 e0 ip q, (hall _ _).2 e1 ip q,
    (hall _ _).2 e2 ip q⟩, ?_, ?_⟩
  · have hq : ∑ p, z p * ∑ q, A p q * z q =
        (z ⟨0, 0⟩ + z ⟨1, 0⟩ / 2) ^ 2 + 3 / 4 * z ⟨1, 0⟩ ^ 2 + z ⟨0, 1⟩ ^ 2 + z ⟨1, 1⟩ ^ 2 := by
      have : ∀ p, ∑ q, A p q * z q = τ z p := fun p => rfl
      simp only [this, hτ, hsum]
      simp
      ring
    rw [hq]
    by_contra hle
    push Not at hle
    have s0 := sq_nonneg (z ⟨0, 0⟩ + z ⟨1, 0⟩ / 2)
    have s1 := sq_nonneg (z ⟨1, 0⟩)
    have s2 := sq_nonneg (z ⟨0, 1⟩)
    have s3 := sq_nonneg (z ⟨1, 1⟩)
    have h1 : z ⟨1, 0⟩ = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (by linarith)
    have h2 : z ⟨0, 1⟩ = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (by linarith)
    have h3 : z ⟨1, 1⟩ = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (by linarith)
    have hsq : (z ⟨0, 0⟩ + z ⟨1, 0⟩ / 2) ^ 2 = 0 := by linarith only [hle, s0, s1, s2, s3]
    have h0' : z ⟨0, 0⟩ + z ⟨1, 0⟩ / 2 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hsq
    have h0 : z ⟨0, 0⟩ = 0 := by linarith only [h0', h1]
    apply hz
    funext ip
    rcases hpath ip with rfl | rfl | rfl | rfl <;> assumption
  · refine hWE _ _ (fun ip => ?_) (fun i => ?_) ((hall _ _).2 e0)
    · have hm : ∀ i p : Fin 2, (0 : ℝ) ≤ (![![1 / 4, 3 / 4], ![1 / 2, 1 / 2]] : Fin 2 → Fin 2 → ℝ) i p := by
        intro i p; fin_cases i <;> fin_cases p <;> simp <;> norm_num
      exact hm ip.1 ip.2
    · have hm : ∀ i : Fin 2, (![![1 / 4, 3 / 4], ![1 / 2, 1 / 2]] : Fin 2 → Fin 2 → ℝ) i 0 +
          (![![1 / 4, 3 / 4], ![1 / 2, 1 / 2]] : Fin 2 → Fin 2 → ℝ) i 1 = 1 := by
        intro i; fin_cases i <;> simp <;> norm_num
      exact hm i
  · refine hWE _ _ (fun ip => ?_) (fun i => ?_) ((hall _ _).2 e1)
    · have hm : ∀ i p : Fin 2, (0 : ℝ) ≤ (![![5 / 16, 11 / 16], ![3 / 8, 5 / 8]] : Fin 2 → Fin 2 → ℝ) i p := by
        intro i p; fin_cases i <;> fin_cases p <;> simp <;> norm_num
      exact hm ip.1 ip.2
    · have hm : ∀ i : Fin 2, (![![5 / 16, 11 / 16], ![3 / 8, 5 / 8]] : Fin 2 → Fin 2 → ℝ) i 0 +
          (![![5 / 16, 11 / 16], ![3 / 8, 5 / 8]] : Fin 2 → Fin 2 → ℝ) i 1 = 1 := by
        intro i; fin_cases i <;> simp <;> norm_num
      exact hm i
  · refine hWE _ _ (fun ip => ?_) (fun i => ?_) ((hall _ _).2 e2)
    · have hm : ∀ i p : Fin 2, (0 : ℝ) ≤ (![![1 / 8, 7 / 8], ![1 / 2, 1 / 2]] : Fin 2 → Fin 2 → ℝ) i p := by
        intro i p; fin_cases i <;> fin_cases p <;> simp <;> norm_num
      exact hm ip.1 ip.2
    · have hm : ∀ i : Fin 2, (![![1 / 8, 7 / 8], ![1 / 2, 1 / 2]] : Fin 2 → Fin 2 → ℝ) i 0 +
          (![![1 / 8, 7 / 8], ![1 / 2, 1 / 2]] : Fin 2 → Fin 2 → ℝ) i 1 = 1 := by
        intro i; fin_cases i <;> simp <;> norm_num
      exact hm i
  · rw [hG, hG]
    show (![![5 / 16, 11 / 16], ![3 / 8, 5 / 8]] : Fin 2 → Fin 2 → ℝ) 0 0 -
      (![![1 / 4, 3 / 4], ![1 / 2, 1 / 2]] : Fin 2 → Fin 2 → ℝ) 0 0 = 1 / 16
    norm_num
  · rw [hG, hG]
    show (![![1 / 8, 7 / 8], ![1 / 2, 1 / 2]] : Fin 2 → Fin 2 → ℝ) 1 0 -
      (![![1 / 4, 3 / 4], ![1 / 2, 1 / 2]] : Fin 2 → Fin 2 → ℝ) 1 0 = 0
    norm_num
