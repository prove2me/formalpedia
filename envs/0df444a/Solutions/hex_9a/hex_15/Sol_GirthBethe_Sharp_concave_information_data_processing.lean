-- Prove2me | solution 1 for GirthBethe.Sharp.concave_information_data_processing
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T06:06:35.111067+00:00
-- url     : https://prove2.me/submissions/1db73884-4942-45e2-9c31-9b4e6c5da817

import Mathlib
import Definitions.hex_ed.hex_bf.Def_GirthBethe_Sharp_FiniteInfo

open Finset
namespace GBx_PERM
open Finset GirthBethe.Sharp

variable {Ω α β : Type*} [Fintype Ω]

theorem law_apply (P : Ω → ℝ) (U : Ω → α) (a : α) :
    law P U a = ∑ ω, (by classical exact if U ω = a then P ω else 0) := by
  classical
  unfold law
  rw [Finset.sum_filter]

theorem law_nonneg {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) (U : Ω → α) (a : α) : 0 ≤ law P U a := by
  classical
  unfold law
  exact Finset.sum_nonneg (fun ω _ => hP ω)

theorem law_total [Fintype α] (P : Ω → ℝ) (U : Ω → α) : ∑ a, law P U a = ∑ ω, P ω := by
  classical
  simp only [law_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun ω _ => ?_)
  simp

theorem law_pair_sum_left [Fintype α] (P : Ω → ℝ) (U : Ω → α) (Y : Ω → β) (y : β) :
    ∑ u, law P (fun ω => (U ω, Y ω)) (u, y) = law P Y y := by
  classical
  simp only [law_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun ω _ => ?_)
  by_cases h : Y ω = y
  · simp [h]
  · simp [h]

theorem law_pair_sum_right [Fintype β] (P : Ω → ℝ) (U : Ω → α) (Y : Ω → β) (u : α) :
    ∑ y, law P (fun ω => (U ω, Y ω)) (u, y) = law P U u := by
  classical
  simp only [law_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun ω _ => ?_)
  by_cases h : U ω = u
  · simp [h]
  · simp [h]

theorem law_pair_le {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) (U : Ω → α) (Y : Ω → β) (u : α) (y : β) :
    law P (fun ω => (U ω, Y ω)) (u, y) ≤ law P Y y := by
  classical
  simp only [law_apply]
  refine Finset.sum_le_sum (fun ω _ => ?_)
  by_cases h : Y ω = y
  · by_cases h' : U ω = u
    · simp [h, h']
    · simp [h, h', hP ω]
  · simp [h]

theorem condLaw_num (P : Ω → ℝ) (U : Ω → α) (Y : Ω → β) (u : α) (y : β) :
    (by classical exact ∑ ω with U ω = u ∧ Y ω = y, P ω) = law P (fun ω => (U ω, Y ω)) (u, y) := by
  classical
  unfold law
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext ω; simp

theorem condLaw_of_ne (P : Ω → ℝ) (U : Ω → α) (Y : Ω → β) (y : β) (h : law P Y y ≠ 0) (u : α) :
    condLaw P U Y y u = law P (fun ω => (U ω, Y ω)) (u, y) / law P Y y := by
  classical
  unfold condLaw
  rw [if_neg h]
  congr 1
  exact condLaw_num P U Y u y

theorem condLaw_of_eq (P : Ω → ℝ) (U : Ω → α) (Y : Ω → β) (y : β) (h : law P Y y = 0) :
    condLaw P U Y y = law P U := by
  classical
  unfold condLaw
  rw [if_pos h]

theorem mul_condLaw {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) (U : Ω → α) (Y : Ω → β) (y : β) (u : α) :
    law P Y y * condLaw P U Y y u = law P (fun ω => (U ω, Y ω)) (u, y) := by
  by_cases h : law P Y y = 0
  · rw [h, zero_mul]
    have := law_pair_le hP U Y u y
    have := law_nonneg hP (fun ω => (U ω, Y ω)) (u, y)
    linarith
  · rw [condLaw_of_ne P U Y y h]
    field_simp

theorem law_mem [Fintype α] {P : Ω → ℝ} (hP : P ∈ stdSimplex ℝ Ω) (U : Ω → α) :
    law P U ∈ stdSimplex ℝ α :=
  ⟨fun a => law_nonneg hP.1 U a, by rw [law_total]; exact hP.2⟩

theorem condLaw_mem [Fintype α] [Fintype β] {P : Ω → ℝ} (hP : P ∈ stdSimplex ℝ Ω)
    (U : Ω → α) (Y : Ω → β) (y : β) : condLaw P U Y y ∈ stdSimplex ℝ α := by
  by_cases h : law P Y y = 0
  · rw [condLaw_of_eq P U Y y h]; exact law_mem hP U
  · have hpos : 0 < law P Y y := lt_of_le_of_ne (law_nonneg hP.1 Y y) (Ne.symm h)
    refine ⟨fun a => ?_, ?_⟩
    · rw [condLaw_of_ne P U Y y h]
      exact div_nonneg (law_nonneg hP.1 _ _) hpos.le
    · simp only [condLaw_of_ne P U Y y h]
      rw [← Finset.sum_div, law_pair_sum_left]
      field_simp

/-- `L(U) = ∑_y P(Y=y) L(U|Y=y)`. -/
theorem law_eq_sum_condLaw [Fintype β] {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) (U : Ω → α) (Y : Ω → β) :
    law P U = ∑ y, law P Y y • condLaw P U Y y := by
  funext u
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul, mul_condLaw hP]
  rw [law_pair_sum_right]

end GBx_PERM
namespace GBx_PERM
open Finset GirthBethe.Sharp

variable {Ω α β γ : Type*} [Fintype Ω]

theorem law_le_of_imp {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) {δ ε : Type*} (F : Ω → δ) (G : Ω → ε)
    (x : δ) (y : ε) (h : ∀ ω, F ω = x → G ω = y) : law P F x ≤ law P G y := by
  classical
  simp only [law_apply]
  refine Finset.sum_le_sum (fun ω _ => ?_)
  by_cases hF : F ω = x
  · simp [hF, h ω hF]
  · by_cases hG : G ω = y
    · simp [hF, hG, hP ω]
    · simp [hF, hG]

theorem law_triple_sum [Fintype β] (P : Ω → ℝ) (U : Ω → α) (Y : Ω → β) (Z : Ω → γ) (a : α) (c : γ) :
    ∑ b, law P (fun ω => (U ω, Y ω, Z ω)) (a, b, c) = law P (fun ω => (U ω, Z ω)) (a, c) := by
  classical
  simp only [law_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun ω _ => ?_)
  by_cases hU : U ω = a
  · by_cases hZ : Z ω = c
    · simp [hU, hZ]
    · simp [hU, hZ]
  · simp [hU]

theorem key_markov [Fintype β] {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) (U : Ω → α) (Y : Ω → β)
    (Z : Ω → γ)
    (hMarkov : ∀ a b c,
      law P (fun ω => (U ω, Y ω, Z ω)) (a, b, c) * law P Y b =
        law P (fun ω => (U ω, Y ω)) (a, b) * law P (fun ω => (Y ω, Z ω)) (b, c)) (a : α) (c : γ) :
    law P (fun ω => (U ω, Z ω)) (a, c) =
      ∑ b, law P (fun ω => (Y ω, Z ω)) (b, c) * condLaw P U Y b a := by
  rw [← law_triple_sum P U Y Z a c]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  by_cases hb : law P Y b = 0
  · have h1 : law P (fun ω => (U ω, Y ω, Z ω)) (a, b, c) ≤ law P Y b :=
      law_le_of_imp hP _ _ _ _ (fun ω h => by simp only [Prod.mk.injEq] at h; exact h.2.1)
    have h2 : law P (fun ω => (Y ω, Z ω)) (b, c) ≤ law P Y b :=
      law_le_of_imp hP _ _ _ _ (fun ω h => by simp only [Prod.mk.injEq] at h; exact h.1)
    have h3 := law_nonneg hP (fun ω => (U ω, Y ω, Z ω)) (a, b, c)
    have h4 := law_nonneg hP (fun ω => (Y ω, Z ω)) (b, c)
    have e1 : law P (fun ω => (U ω, Y ω, Z ω)) (a, b, c) = 0 := by linarith
    have e2 : law P (fun ω => (Y ω, Z ω)) (b, c) = 0 := by linarith
    rw [e1, e2, zero_mul]
  · rw [condLaw_of_ne P U Y b hb]
    have := hMarkov a b c
    field_simp
    linarith

end GBx_PERM

open GBx_PERM GirthBethe.Sharp in
theorem solution {Ω α β γ : Type*} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]
    (P : Ω → ℝ) (hP : P ∈ stdSimplex ℝ Ω) (U : Ω → α) (Y : Ω → β) (Z : Ω → γ)
    (Ψ : (α → ℝ) → ℝ) (hΨ : ConcaveOn ℝ (stdSimplex ℝ α) Ψ)
    (hMarkov : ∀ a b c,
      law P (fun ω => (U ω, Y ω, Z ω)) (a, b, c) * law P Y b =
        law P (fun ω => (U ω, Y ω)) (a, b) * law P (fun ω => (Y ω, Z ω)) (b, c)) :
    infoGain Ψ P U Z ≤ infoGain Ψ P U Y ∧ 0 ≤ infoGain Ψ P U Z := by
  have hP0 := hP.1
  constructor
  · -- per-c Jensen
    have hc : ∀ c, ∑ b, law P (fun ω => (Y ω, Z ω)) (b, c) * Ψ (condLaw P U Y b) ≤
        law P Z c * Ψ (condLaw P U Z c) := by
      intro c
      by_cases hz : law P Z c = 0
      · have : ∀ b, law P (fun ω => (Y ω, Z ω)) (b, c) = 0 := by
          intro b
          have h1 := law_le_of_imp hP0 (fun ω => (Y ω, Z ω)) Z (b, c) c
            (fun ω h => by simp only [Prod.mk.injEq] at h; exact h.2)
          have h2 := law_nonneg hP0 (fun ω => (Y ω, Z ω)) (b, c)
          linarith
        simp [this, hz]
      · have hzpos : 0 < law P Z c := lt_of_le_of_ne (law_nonneg hP0 Z c) (Ne.symm hz)
        have hJ := hΨ.le_map_sum (t := Finset.univ)
          (w := fun b => law P (fun ω => (Y ω, Z ω)) (b, c) / law P Z c)
          (p := fun b => condLaw P U Y b)
          (fun b _ => div_nonneg (law_nonneg hP0 _ _) hzpos.le)
          (by rw [← Finset.sum_div, law_pair_sum_left]; field_simp)
          (fun b _ => condLaw_mem hP U Y b)
        have hpt : (∑ b, (law P (fun ω => (Y ω, Z ω)) (b, c) / law P Z c) • condLaw P U Y b) =
            condLaw P U Z c := by
          funext a
          rw [Finset.sum_apply, condLaw_of_ne P U Z c hz, key_markov hP0 U Y Z hMarkov a c,
            Finset.sum_div]
          refine Finset.sum_congr rfl (fun b _ => ?_)
          simp only [Pi.smul_apply, smul_eq_mul]
          ring
        rw [hpt] at hJ
        simp only [smul_eq_mul] at hJ
        have : ∑ b, law P (fun ω => (Y ω, Z ω)) (b, c) * Ψ (condLaw P U Y b) =
            law P Z c * ∑ b, law P (fun ω => (Y ω, Z ω)) (b, c) / law P Z c * Ψ (condLaw P U Y b) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun b _ => ?_)
          field_simp
        rw [this]
        exact mul_le_mul_of_nonneg_left hJ hzpos.le
    have hsum : ∑ b, law P Y b * Ψ (condLaw P U Y b) ≤ ∑ c, law P Z c * Ψ (condLaw P U Z c) := by
      calc ∑ b, law P Y b * Ψ (condLaw P U Y b)
          = ∑ c, ∑ b, law P (fun ω => (Y ω, Z ω)) (b, c) * Ψ (condLaw P U Y b) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun b _ => ?_)
            rw [← Finset.sum_mul, law_pair_sum_right]
        _ ≤ _ := Finset.sum_le_sum (fun c _ => hc c)
    unfold infoGain
    linarith
  · have hJ := hΨ.le_map_sum (t := Finset.univ) (w := fun c => law P Z c)
      (p := fun c => condLaw P U Z c) (fun c _ => law_nonneg hP0 Z c)
      (by rw [law_total]; exact hP.2) (fun c _ => condLaw_mem hP U Z c)
    rw [← law_eq_sum_condLaw hP0 U Z] at hJ
    simp only [smul_eq_mul] at hJ
    unfold infoGain
    linarith
