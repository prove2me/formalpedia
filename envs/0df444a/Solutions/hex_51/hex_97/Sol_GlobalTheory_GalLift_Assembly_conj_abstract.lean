-- Prove2me | solution 1 for GlobalTheory.GalLift.Assembly.conj_abstract
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-09T11:41:59.016592+00:00
-- url     : https://prove2.me/submissions/ef45ff44-1243-4048-a3bc-23d67d05a304

import Mathlib

open MeasureTheory IsDedekindDomain NumberField
open scoped TensorProduct InnerProductSpace
noncomputable section
variable {L : Type} [Field L] {G : Type} [Group G] [Fintype G] {C Y H : Type} [AddCommGroup Y] [Module L Y]
  [AddCommGroup H] [Module ℂ H]
variable {P : Type} [AddCommGroup P] [Module ℂ P]

theorem solution (σ : L →+* ℂ) (J : Y →ₛₗ[σ] H) (ι : C → Y) (act : G → C → C) (chi : G →* Lˣ) (ρ : Representation ℂ G H)
    (h : ∀ g f, J (ι (act g f)) = σ (chi g : L) • ρ g (J (ι f))) (e : G → L) (ev : H →ₗ[ℂ] P) (hev : Function.Injective ev)
    (W : P →ₗ[ℂ] P) (hW : ∀ y, W (ev y) = ev (∑ g, σ (e g) • ρ g y)) {z₀ z : G} (h₀ : z₀ ∈ Subgroup.center G)
    (hz : z ∈ Subgroup.center G) (ze : L) (κ : ℂ) {n : ℕ} (a : Fin n → L) (f : Fin n → C) (θ : P)
    (hθ : κ • θ = ∑ k, σ (a k) • ev (J (ι (act z (f k))))) (T : H) (hT : ev T = W θ) :
    J (∑ g, (e g * (((chi g)⁻¹ : Lˣ) : L)) • ∑ k, (ze * a k) • ι (act g (act z₀ (f k)))) =
      (σ ze * σ (chi z₀ : L) * (σ (chi z : L))⁻¹ * κ) • ρ (z₀ * z⁻¹) T := by
  have read : ∀ (b : Fin n → L) (f : Fin n → C),
      J (∑ g, (e g * (((chi g)⁻¹ : Lˣ) : L)) • ∑ k, b k • ι (act g (f k))) =
        ∑ g, σ (e g) • ρ g (∑ k, σ (b k) • J (ι (f k))) := by
    intro b f
    rw [map_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [map_smulₛₗ, map_sum, map_sum, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hu : σ (((chi g)⁻¹ : Lˣ) : L) * σ (chi g : L) = 1 := by
      rw [← map_mul, Units.inv_mul, map_one]
    rw [map_smulₛₗ, h, map_smul, smul_smul, smul_smul, smul_smul]
    congr 1
    rw [map_mul]
    linear_combination (σ (e g) * σ (b k)) * hu
  have hne : σ (chi z : L) ≠ 0 := ((chi z).isUnit.map σ).ne_zero
  have hcen : z₀ * z⁻¹ ∈ Subgroup.center G := Subgroup.mul_mem _ h₀ (Subgroup.inv_mem _ hz)
  have hcomm : ∀ g x, ρ g (ρ (z₀ * z⁻¹) x) = ρ (z₀ * z⁻¹) (ρ g x) := by
    intro g x
    rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul,
      Subgroup.mem_center_iff.1 hcen g]
  set Y' : H := ∑ k, σ (a k) • J (ι (act z (f k))) with hY'
  have hk : ∀ k, J (ι (act z₀ (f k))) =
      (σ (chi z₀ : L) * (σ (chi z : L))⁻¹) • ρ (z₀ * z⁻¹) (J (ι (act z (f k)))) := by
    intro k
    rw [h z₀, h z, map_smul, smul_smul, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right]
    congr 1
    field_simp
  have hS : ∑ g, σ (e g) • ρ g Y' = κ • T := by
    apply hev
    rw [← hW, map_smul, hT, ← map_smul, hθ]
    simp [hY', map_sum, map_smul]
  have hin : ∑ k, σ (ze * a k) • J (ι (act z₀ (f k))) =
      (σ ze * σ (chi z₀ : L) * (σ (chi z : L))⁻¹) • ρ (z₀ * z⁻¹) Y' := by
    rw [hY', map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hk, map_smul, smul_smul, smul_smul, map_mul]
    congr 1; ring
  rw [read, hin]
  set c := σ ze * σ (chi z₀ : L) * (σ (chi z : L))⁻¹
  calc _ = ∑ g, c • ρ (z₀ * z⁻¹) (σ (e g) • ρ g Y') :=
        Finset.sum_congr rfl fun g _ => by rw [map_smul, hcomm, map_smul, smul_comm]
    _ = c • ρ (z₀ * z⁻¹) (∑ g, σ (e g) • ρ g Y') := by rw [map_sum, Finset.smul_sum]
    _ = _ := by rw [hS, map_smul, smul_smul]
