-- Prove2me | solution 1 for DistMonogamy.lemma_6
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:26:10.03958+00:00
-- url     : https://prove2.me/submissions/f8e6091c-4896-427b-9eeb-96d67e91f809

import Mathlib
import Definitions.hex_5d.hex_a2.Def_DistMonogamy_Extendible

set_option autoImplicit false

open MatrixMap

open DistMonogamy

private lemma kron_id_right_apply' {A C R : Type*} [Fintype A] [DecidableEq A] [Fintype C]
    [DecidableEq C] [Fintype R] (ℰ : MatrixMap A R ℂ) (X : Matrix (A × C) (A × C) ℂ)
    (r r' : R) (c c' : C) :
    (ℰ ⊗ₖₘ MatrixMap.id C ℂ) X (r, c) (r', c') =
      ∑ a, ∑ a', ℰ (Matrix.single a a' 1) r r' * X (a, c) (a', c') := by
  rw [kron_def]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun a' _ => ?_))
  simp [MatrixMap.id, Matrix.single_apply, ite_and]

private lemma kron_id_left_apply' {A C B : Type*} [Fintype A] [DecidableEq A] [Fintype C]
    [DecidableEq C] [Fintype B] (Φ : MatrixMap C B ℂ) (X : Matrix (A × C) (A × C) ℂ)
    (a a' : A) (b b' : B) :
    (MatrixMap.id A ℂ ⊗ₖₘ Φ) X (a, b) (a', b') =
      ∑ c, ∑ c', Φ (Matrix.single c c' 1) b b' * X (a, c) (a', c') := by
  rw [kron_def]
  simp [MatrixMap.id, Matrix.single_apply, ite_and]

private lemma marginal_kron' {A R ι : Type*} [Fintype A] [DecidableEq A] [Fintype R] [Fintype ι]
    [DecidableEq ι] {b : ι → Type*} [∀ i, Fintype (b i)] [∀ i, DecidableEq (b i)]
    (ℰ : MatrixMap A R ℂ) (S : Finset ι)
    (σ : Matrix (A × ((i : ι) → b i)) (A × ((i : ι) → b i)) ℂ) :
    marginal S ((ℰ ⊗ₖₘ MatrixMap.id ((i : ι) → b i) ℂ) σ) =
      (ℰ ⊗ₖₘ MatrixMap.id ((i : {i // i ∈ S}) → b i) ℂ) (marginal S σ) := by
  ext ⟨r, x⟩ ⟨r', x'⟩
  rw [kron_id_right_apply']
  simp only [marginal, kron_id_right_apply', Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.sum_comm]

private lemma trace_kron_id_right' {A C R : Type*} [Fintype A] [DecidableEq A] [Fintype C]
    [DecidableEq C] [Fintype R] (ℰ : MatrixMap A R ℂ) (X : Matrix (A × C) (A × C) ℂ) :
    ((ℰ ⊗ₖₘ MatrixMap.id C ℂ) X).trace = (ℰ (traceOutRight X)).trace := by
  have hsingle : ∀ (a a' : A) (t : ℂ), Matrix.single a a' t = t • Matrix.single a a' (1 : ℂ) := by
    intro a a' t; rw [Matrix.smul_single, smul_eq_mul, mul_one]
  conv_rhs => rw [Matrix.matrix_eq_sum_single (traceOutRight X)]
  simp only [map_sum, Matrix.trace_sum]
  simp only [hsingle _ _ (traceOutRight X _ _), map_smul, Matrix.trace_smul, smul_eq_mul]
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, kron_id_right_apply', traceOutRight]
  calc ∑ r, ∑ c, ∑ a, ∑ a', ℰ (Matrix.single a a' 1) r r * X (a, c) (a', c)
      = ∑ c, ∑ r, ∑ a, ∑ a', ℰ (Matrix.single a a' 1) r r * X (a, c) (a', c) := Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ r, ∑ a', ℰ (Matrix.single a a' 1) r r * X (a, c) (a', c) :=
        Finset.sum_congr rfl (fun c _ => Finset.sum_comm)
    _ = ∑ a, ∑ c, ∑ r, ∑ a', ℰ (Matrix.single a a' 1) r r * X (a, c) (a', c) := Finset.sum_comm
    _ = ∑ a, ∑ c, ∑ a', ∑ r, ℰ (Matrix.single a a' 1) r r * X (a, c) (a', c) :=
        Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun c _ => Finset.sum_comm))
    _ = ∑ a, ∑ a', ∑ c, ∑ r, ℰ (Matrix.single a a' 1) r r * X (a, c) (a', c) :=
        Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
    _ = ∑ a, ∑ a', (∑ c, X (a, c) (a', c)) * ∑ r, ℰ (Matrix.single a a' 1) r r := by
        refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun a' _ => ?_))
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun c _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun r _ => ?_)
        ring

private lemma traceOutRight_id_kron' {A C B : Type*} [Fintype A] [DecidableEq A] [Fintype C]
    [DecidableEq C] [Fintype B] (Φ : MatrixMap C B ℂ) (hΦ : Φ.IsTracePreserving)
    (Y : Matrix (A × C) (A × C) ℂ) :
    traceOutRight ((MatrixMap.id A ℂ ⊗ₖₘ Φ) Y) = traceOutRight Y := by
  ext a a'
  simp only [traceOutRight, kron_id_left_apply']
  calc ∑ b, ∑ c, ∑ c', Φ (Matrix.single c c' 1) b b * Y (a, c) (a', c')
      = ∑ c, ∑ b, ∑ c', Φ (Matrix.single c c' 1) b b * Y (a, c) (a', c') := Finset.sum_comm
    _ = ∑ c, ∑ c', ∑ b, Φ (Matrix.single c c' 1) b b * Y (a, c) (a', c') :=
        Finset.sum_congr rfl (fun c _ => Finset.sum_comm)
    _ = ∑ c, ∑ c', (Matrix.single c c' (1 : ℂ)).trace * Y (a, c) (a', c') := by
        refine Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun c' _ => ?_))
        rw [← Finset.sum_mul, ← hΦ]
        rfl
    _ = ∑ c, Y (a, c) (a', c) := by
        refine Finset.sum_congr rfl (fun c _ => ?_)
        rw [Finset.sum_eq_single c]
        · simp [Matrix.trace_single_eq_same]
        · intro c' _ hc'
          simp [Matrix.trace_single_eq_of_ne c c' (1 : ℂ) (Ne.symm hc')]
        · simp

private lemma traceOutRight_marginal' {A ι : Type*} [Fintype A] [Fintype ι] [DecidableEq ι]
    {b : ι → Type*} [∀ i, Fintype (b i)] (S : Finset ι)
    (σ : Matrix (A × ((i : ι) → b i)) (A × ((i : ι) → b i)) ℂ) :
    traceOutRight (marginal S σ) = traceOutRight σ := by
  ext a a'
  simp only [traceOutRight, marginal]
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Equiv.piEquivPiSubtypeProd (· ∈ S) b).symm _ _ (fun xy => rfl)

theorem solution (p q : ℕ) (hq : 1 ≤ q) (hqp : q ≤ p) {A B R : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] [Fintype R] [DecidableEq R] (ρ : Matrix (A × B) (A × B) ℂ)
    (hρ : PQExtendible p q ρ) (ℰ : MatrixMap A R ℂ) (hℰ : ℰ.IsCompletelyPositive)
    (htr : (ℰ (traceOutRight ρ)).trace = 1) :
    PQExtendible p q ((ℰ ⊗ₖₘ MatrixMap.id B ℂ) ρ) := by
  obtain ⟨m, σ, hσ, hS⟩ := hρ
  -- some `q`-subset exists, and the `A`-marginal of `σ` is `ρ_A`
  obtain ⟨S₀, -, hS₀⟩ := Finset.exists_subset_card_eq
    (show q ≤ (Finset.univ : Finset (Fin (p + q))).card by simp)
  obtain ⟨R₀, hR₀, hR₀ρ⟩ := hS S₀ hS₀
  have hA : traceOutRight σ = traceOutRight ρ := by
    rw [← hR₀ρ, traceOutRight_id_kron' R₀ hR₀.2, traceOutRight_marginal']
  refine ⟨m, (ℰ ⊗ₖₘ MatrixMap.id ((i : Fin (p + q)) → Fin (m i)) ℂ) σ, ⟨?_, ?_⟩, ?_⟩
  · exact hℰ.of_Fintype ((i : Fin (p + q)) → Fin (m i)) hσ.1
  · rw [trace_kron_id_right', hA, htr]
  · intro S hcard
    obtain ⟨RS, hRS, hRSρ⟩ := hS S hcard
    refine ⟨RS, hRS, ?_⟩
    rw [marginal_kron']
    have e1 : (MatrixMap.id R ℂ ⊗ₖₘ RS) ∘ₗ (ℰ ⊗ₖₘ MatrixMap.id ((i : {i // i ∈ S}) → Fin (m i)) ℂ)
        = (ℰ ⊗ₖₘ MatrixMap.id B ℂ) ∘ₗ (MatrixMap.id A ℂ ⊗ₖₘ RS) := by
      rw [← kron_comp_distrib, ← kron_comp_distrib]
      rfl
    rw [← LinearMap.comp_apply, e1, LinearMap.comp_apply, hRSρ]
