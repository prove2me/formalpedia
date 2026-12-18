-- Prove2me | solution 1 for SharpQMix.eq_8
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T06:47:05.11648+00:00
-- url     : https://prove2.me/submissions/4eabbfe1-398f-4f2c-be2a-1c4ec8252a28

import Mathlib
import Definitions.hex_a1.hex_b3.Def_SharpQMix_Matrix
import Theorems.hex_2a.hex_f0.Thm_SharpQMix_eq_13

open Matrix MeasureTheory
open scoped ComplexOrder

open SharpQMix

/-- Entrywise expansion of a commutator. -/
private lemma comm_apply_eq {n : Type*} [Fintype n] [DecidableEq n] (X Y : Matrix n n ℂ) (i j : n) :
    comm X Y i j = ∑ k, (X i k * Y k j - Y i k * X k j) := by
  simp [SharpQMix.comm, Matrix.mul_apply, Matrix.sub_apply, Finset.sum_sub_distrib]

/-- **Eq. (8)** from the layer-cake form **Eq. (13)**. -/
theorem solution {n : Type*} [Fintype n] [DecidableEq n] (ρ σ : Matrix n n ℂ) (p : ℝ)
    (hρ : IsDensity ρ) (hσ : IsDensity σ) (hσpos : σ.PosDef) (hp0 : 0 < p) (hp1 : p < 1) :
    ∀ i j : n,
      IntegrableOn
          (fun t : ℝ => ((((1 - p) + p * t : ℝ) : ℂ))⁻¹ * comm σ (layerProj ρ σ t) i j)
          (Set.Ioi 0) ∧
        comm ((p : ℂ) • ρ) (matLog ((p : ℂ) • ρ + ((1 - p : ℝ) : ℂ) • σ)) i j =
          -((p * (1 - p) : ℝ) : ℂ) *
            ∫ t in Set.Ioi (0 : ℝ), ((((1 - p) + p * t : ℝ) : ℂ))⁻¹ * comm σ (layerProj ρ σ t) i j := by
  have h13 := SharpQMix.eq_13 ρ σ p hρ hσ hσpos hp0 hp1
  set f : ℝ → ℂ := fun t => ((((1 - p) + p * t : ℝ) : ℂ))⁻¹ with hf
  set P : ℝ → Matrix n n ℂ := fun t => layerProj ρ σ t with hP
  set q : ℂ := ((1 - p : ℝ) : ℂ) with hq
  set B : Matrix n n ℂ := (p : ℂ) • ρ + q • σ with hB
  set L : Matrix n n ℂ := matLog B with hL
  set L0 : Matrix n n ℂ := matLog (q • σ) with hL0
  -- integrability of the entries of `f t • P t`
  have hint : ∀ k l, IntegrableOn (fun t => f t * P t k l) (Set.Ioi 0) := fun k l => (h13 k l).1
  have hval : ∀ k l, (L - L0) k l = (p : ℂ) * ∫ t in Set.Ioi (0 : ℝ), f t * P t k l :=
    fun k l => (h13 k l).2
  -- the integrand of (8), entrywise, as a finite combination of entries of `f t • P t`
  have hfun : ∀ i j, (fun t => f t * comm σ (P t) i j) =
      fun t => ∑ k, (σ i k * (f t * P t k j) - σ k j * (f t * P t i k)) := by
    intro i j
    funext t
    rw [comm_apply_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    ring
  have hintc : ∀ i j, IntegrableOn (fun t => f t * comm σ (P t) i j) (Set.Ioi 0) := by
    intro i j
    rw [hfun i j]
    refine integrable_finsetSum _ (fun k _ => ?_)
    exact ((hint k j).const_mul (σ i k)).sub ((hint i k).const_mul (σ k j))
  -- the algebraic identity `[pρ, log B] = -q [σ, log B - log (qσ)]`
  have hBc : L * B = B * L := ((Commute.refl B).cfc_real Real.log).eq
  have hL0c : L0 * σ = σ * L0 := (((Commute.refl σ).smul_left q).cfc_real Real.log).eq
  have key : comm ((p : ℂ) • ρ) L = -(q • comm σ (L - L0)) := by
    have e1 : (p : ℂ) • ρ = B - q • σ := by rw [hB]; abel
    rw [e1]
    simp only [SharpQMix.comm, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, hBc, hL0c,
      smul_sub]
    abel
  intro i j
  refine ⟨hintc i j, ?_⟩
  -- compute both sides entrywise
  have lhs : comm ((p : ℂ) • ρ) L i j =
      -(q * ∑ k, (σ i k * ((p : ℂ) * ∫ t in Set.Ioi (0 : ℝ), f t * P t k j) -
        ((p : ℂ) * ∫ t in Set.Ioi (0 : ℝ), f t * P t i k) * σ k j)) := by
    rw [key, Matrix.neg_apply, Matrix.smul_apply, comm_apply_eq, smul_eq_mul]
    congr 2
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [hval k j, hval i k]
  have rhs : (∫ t in Set.Ioi (0 : ℝ), f t * comm σ (P t) i j) =
      ∑ k, (σ i k * (∫ t in Set.Ioi (0 : ℝ), f t * P t k j) -
        σ k j * (∫ t in Set.Ioi (0 : ℝ), f t * P t i k)) := by
    rw [hfun i j]
    rw [integral_finsetSum (s := Finset.univ)
      (f := fun k t => σ i k * (f t * P t k j) - σ k j * (f t * P t i k)) (fun k _ =>
      ((hint k j).const_mul (σ i k)).sub ((hint i k).const_mul (σ k j)))]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [integral_sub ((hint k j).const_mul (σ i k)) ((hint i k).const_mul (σ k j)),
      integral_const_mul, integral_const_mul]
  show comm ((p : ℂ) • ρ) L i j = -((p * (1 - p) : ℝ) : ℂ) * ∫ t in Set.Ioi (0 : ℝ), f t * comm σ (P t) i j
  rw [lhs, rhs, hq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  push_cast
  ring
