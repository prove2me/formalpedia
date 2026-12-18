-- Prove2me | solution 1 for WitnessExpansion.lemma_5
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:47:23.955465+00:00
-- url     : https://prove2.me/submissions/16ba6e95-8aa6-4c90-8dda-7d96dbc7fb47

import Mathlib
import Definitions.hex_39.hex_ff.Def_WitnessExpansion_Qubit

set_option autoImplicit false

open Matrix MeasureTheory Filter Topology Asymptotics
open scoped ComplexOrder Kronecker

noncomputable section

open WitnessExpansion
open FermiCap.Gaussian Part4

namespace WL5

set_option maxRecDepth 100000 in
lemma D1 : ∀ lam mu : Part4, ∀ ρ : Equiv.Perm (Fin 4), ∑ ω : Equiv.Perm (Fin 4),
    (if cycleClass ω = mu then chi lam (cycleClass (ω⁻¹ * ρ)) else 0) * (spechtDim lam : ℤ) =
      chi lam (cycleClass ρ) * (classSize mu : ℤ) * chi lam mu := by decide +kernel

set_option maxRecDepth 100000 in
lemma D2 : ∀ ω : Equiv.Perm (Fin 4), ∃ τ : Equiv.Perm (Fin 4), ω = τ * rep (cycleClass ω) * τ⁻¹ := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma D3 : ∀ σ : Equiv.Perm (Fin 4), cycleClass σ⁻¹ = cycleClass σ := by decide +kernel

set_option maxRecDepth 100000 in
lemma D4 : ∀ mu : Part4, (Finset.univ.filter fun ω : Equiv.Perm (Fin 4) => cycleClass ω = mu).card =
    classSize mu := by decide +kernel

variable {D : Type} [Fintype D] [DecidableEq D]

lemma permOp_mul (π σ : Equiv.Perm (Fin 4)) :
    permOp (D := D) π * permOp (D := D) σ = permOp (D := D) (π * σ) := by
  ext x z
  simp only [Matrix.mul_apply, permOp]
  rw [Finset.sum_eq_single (z ∘ σ.symm)]
  · simp only [if_true, mul_one]
    rfl
  · intro y _ hy; simp [hy]
  · simp

lemma permOp_one : permOp (D := D) (1 : Equiv.Perm (Fin 4)) = 1 := by
  ext x z
  simp only [permOp, Matrix.one_apply]
  rfl

lemma f_conj (B : Matrix (Fin 4 → D) (Fin 4 → D) ℂ)
    (hB : ∀ ω : Equiv.Perm (Fin 4), B * permOp (D := D) ω = permOp (D := D) ω * B)
    (τ ω : Equiv.Perm (Fin 4)) :
    (B * permOp (D := D) (τ * ω * τ⁻¹)⁻¹).trace = (B * permOp (D := D) ω⁻¹).trace := by
  have h1 : (τ * ω * τ⁻¹)⁻¹ = τ * ω⁻¹ * τ⁻¹ := by group
  rw [h1, ← permOp_mul, ← permOp_mul]
  have h2 : permOp (D := D) τ⁻¹ * permOp (D := D) τ = 1 := by
    rw [permOp_mul, inv_mul_cancel, permOp_one]
  calc (B * (permOp (D := D) τ * permOp (D := D) ω⁻¹ * permOp (D := D) τ⁻¹)).trace
      = ((B * permOp (D := D) τ * permOp (D := D) ω⁻¹) * permOp (D := D) τ⁻¹).trace := by
        simp only [Matrix.mul_assoc]
    _ = (permOp (D := D) τ⁻¹ * (B * permOp (D := D) τ * permOp (D := D) ω⁻¹)).trace :=
        Matrix.trace_mul_comm _ _
    _ = ((permOp (D := D) τ⁻¹ * permOp (D := D) τ) * B * permOp (D := D) ω⁻¹).trace := by
        rw [hB τ]; simp only [Matrix.mul_assoc]
    _ = (B * permOp (D := D) ω⁻¹).trace := by rw [h2, Matrix.one_mul]

/-- `f(ω) = Tr(B P_{ω⁻¹})` on the class representative. -/
def gB (B : Matrix (Fin 4 → D) (Fin 4 → D) ℂ) (mu : Part4) : ℂ := (B * permOp (D := D) (rep mu)⁻¹).trace

lemma f_class (B : Matrix (Fin 4 → D) (Fin 4 → D) ℂ)
    (hB : ∀ ω : Equiv.Perm (Fin 4), B * permOp (D := D) ω = permOp (D := D) ω * B)
    (ω : Equiv.Perm (Fin 4)) :
    (B * permOp (D := D) ω⁻¹).trace = gB B (cycleClass ω) := by
  obtain ⟨τ, hτ⟩ := D2 ω
  unfold gB
  conv_lhs => rw [hτ]
  exact f_conj B hB τ _

lemma tr_class (B : Matrix (Fin 4 → D) (Fin 4 → D) ℂ)
    (hB : ∀ ω : Equiv.Perm (Fin 4), B * permOp (D := D) ω = permOp (D := D) ω * B)
    (σ : Equiv.Perm (Fin 4)) :
    (B * permOp (D := D) σ).trace = gB B (cycleClass σ) := by
  have := f_class B hB σ⁻¹
  rw [inv_inv, D3] at this
  exact this

lemma central (lam mu : Part4) :
    (∑ ω ∈ Finset.univ.filter (fun ω : Equiv.Perm (Fin 4) => cycleClass ω = mu), permOp (D := D) ω) *
        youngProj (D := D) lam =
      (((classSize mu : ℂ) * (chi lam mu : ℂ)) / (spechtDim lam : ℂ)) • youngProj (D := D) lam := by
  have hd : (spechtDim lam : ℂ) ≠ 0 := by cases lam <;> simp [spechtDim]
  unfold youngProj
  rw [Matrix.mul_smul, Finset.sum_mul]
  have h1 : ∀ ω : Equiv.Perm (Fin 4), permOp (D := D) ω *
      ∑ σ : Equiv.Perm (Fin 4), ((chi lam (cycleClass σ) : ℤ) : ℂ) • permOp (D := D) σ =
      ∑ ρ : Equiv.Perm (Fin 4), ((chi lam (cycleClass (ω⁻¹ * ρ)) : ℤ) : ℂ) • permOp (D := D) ρ := by
    intro ω
    rw [Matrix.mul_sum]
    simp only [Matrix.mul_smul, permOp_mul]
    exact (Equiv.sum_comp (Equiv.mulLeft ω⁻¹) _).symm.trans (by
      apply Finset.sum_congr rfl
      intro ρ _
      simp [mul_inv_cancel_left])
  simp only [h1]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul]
  simp only [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro ρ _
  simp only [smul_smul]
  congr 1
  have h2 := D1 lam mu ρ
  simp only [ite_mul, zero_mul] at h2
  rw [← Finset.sum_filter] at h2
  have h3 : ((∑ ω ∈ Finset.univ.filter (fun ω : Equiv.Perm (Fin 4) => cycleClass ω = mu),
      chi lam (cycleClass (ω⁻¹ * ρ)) * (spechtDim lam : ℤ) : ℤ) : ℂ) =
      ((chi lam (cycleClass ρ) * (classSize mu : ℤ) * chi lam mu : ℤ) : ℂ) := by rw [h2]
  push_cast at h3
  rw [← Finset.sum_mul] at h3
  have hS : (∑ ω ∈ Finset.univ.filter (fun ω : Equiv.Perm (Fin 4) => cycleClass ω = mu),
      ((chi lam (cycleClass (ω⁻¹ * ρ)) : ℤ) : ℂ)) =
      ((chi lam (cycleClass ρ) : ℤ) : ℂ) * (classSize mu : ℂ) * ((chi lam mu : ℤ) : ℂ) / (spechtDim lam : ℂ) := by
    field_simp
    linear_combination h3
  rw [hS]
  field_simp

end WL5

open WL5

theorem solution {D : Type} [Fintype D] [DecidableEq D]
    (B : Matrix (Fin 4 → D) (Fin 4 → D) ℂ) (hB : ∀ ω : Equiv.Perm (Fin 4), B * permOp (D := D) ω = permOp (D := D) ω * B)
    (lam : Part4) (hlam : lam.len ≤ Fintype.card D) :
    ((spechtDim lam : ℂ) / 24) • ∑ ω : Equiv.Perm (Fin 4),
        (B * permOp (D := D) ω⁻¹).trace • (permOp (D := D) ω * youngProj lam) =
      ((spechtDim lam : ℂ))⁻¹ • ((B * youngProj lam).trace • youngProj lam) := by
  have hd : (spechtDim lam : ℂ) ≠ 0 := by cases lam <;> simp [spechtDim]
  have hL : ∑ ω : Equiv.Perm (Fin 4), (B * permOp (D := D) ω⁻¹).trace • (permOp (D := D) ω * youngProj lam) =
      ∑ mu : Part4, (gB B mu * (((classSize mu : ℂ) * (chi lam mu : ℂ)) / (spechtDim lam : ℂ))) •
        youngProj (D := D) lam := by
    rw [← Finset.sum_fiberwise Finset.univ cycleClass]
    apply Finset.sum_congr rfl
    intro mu _
    rw [Finset.sum_congr rfl (fun ω hω => by rw [f_class B hB ω, (Finset.mem_filter.mp hω).2])]
    rw [← Finset.smul_sum, ← Finset.sum_mul, central, smul_smul]
  have hT : (B * youngProj (D := D) lam).trace =
      ((spechtDim lam : ℂ) / 24) * ∑ mu : Part4, ((classSize mu : ℂ) * (chi lam mu : ℂ)) * gB B mu := by
    unfold youngProj
    rw [Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_sum, Matrix.trace_sum, smul_eq_mul]
    congr 1
    simp only [Matrix.mul_smul, Matrix.trace_smul, tr_class B hB, smul_eq_mul]
    rw [← Finset.sum_fiberwise Finset.univ cycleClass]
    apply Finset.sum_congr rfl
    intro mu _
    rw [Finset.sum_congr rfl (fun σ hσ => by rw [(Finset.mem_filter.mp hσ).2]), Finset.sum_const, D4,
      nsmul_eq_mul]
    ring
  rw [hL, hT, ← Finset.sum_smul, smul_smul, smul_smul]
  congr 1
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro mu _
  field_simp
