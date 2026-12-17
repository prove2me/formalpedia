-- Prove2me | solution 1 for IncompatRoI.proposition_5
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:47:35.487419+00:00
-- url     : https://prove2.me/submissions/8a7210a3-3ae0-457f-816d-7bc42b98ddc8

import Mathlib
import Definitions.hex_3e.hex_1d.Def_IncompatRoI_Robustness

open scoped Matrix ComplexOrder

open IncompatRoI

/-- The map with Choi operator `C`: `ρ ↦ Σ_{r,r'} ρ_{rr'} C_{(·,r),(·,r')}`. -/
noncomputable def choiInvP5 {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (C : Matrix (B × A) (B × A) ℂ) : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ where
  toFun ρ := Matrix.of fun b b' => ∑ r, ∑ r', ρ r r' * C (b, r) (b', r')
  map_add' ρ σ := by
    ext b b'
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' c ρ := by
    ext b b'
    simp [Finset.mul_sum, mul_assoc]

section P5

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

private lemma choiInvP5_apply (C : Matrix (B × A) (B × A) ℂ) (ρ : Matrix A A ℂ) (b b' : B) :
    choiInvP5 C ρ b b' = ∑ r, ∑ r', ρ r r' * C (b, r) (b', r') := rfl

private lemma choi_choiInvP5 (C : Matrix (B × A) (B × A) ℂ) : choi (choiInvP5 C) = C := by
  ext p q
  simp only [choi, Matrix.of_apply, choiInvP5_apply, Matrix.single_apply]
  simp [ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq']

private lemma choiInvP5_choi (Ψ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) : choiInvP5 (choi Ψ) = Ψ := by
  apply LinearMap.ext
  intro ρ
  ext b b'
  rw [choiInvP5_apply]
  conv_rhs => rw [Matrix.matrix_eq_sum_single ρ]
  simp only [map_sum, Matrix.sum_apply, choi, Matrix.of_apply]
  refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun r' _ => ?_))
  rw [show Matrix.single r r' (ρ r r') = ρ r r' • Matrix.single r r' (1 : ℂ) by
    rw [Matrix.smul_single, smul_eq_mul, mul_one], map_smul, Matrix.smul_apply, smul_eq_mul]

private lemma choi_sum {X : Type} [Fintype X] (I : X → (Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ)) :
    choi (∑ x, I x) = ∑ x, choi (I x) := by
  ext p q
  simp [choi, LinearMap.sum_apply, Matrix.sum_apply]

private lemma choiInvP5_sum {X : Type} [Fintype X] (C : X → Matrix (B × A) (B × A) ℂ) :
    ∑ x, choiInvP5 (C x) = choiInvP5 (∑ x, C x) := by
  apply LinearMap.ext
  intro ρ
  ext b b'
  simp only [LinearMap.sum_apply, Matrix.sum_apply, choiInvP5_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [Finset.sum_comm]

private lemma trace_choiInvP5 (C : Matrix (B × A) (B × A) ℂ) (ρ : Matrix A A ℂ) :
    (choiInvP5 C ρ).trace = ∑ r, ∑ r', ρ r r' * ptraceLeft C r r' := by
  simp only [Matrix.trace, Matrix.diag, choiInvP5_apply, ptraceLeft, Matrix.of_apply,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [Finset.sum_comm]

private lemma choi_psd_of_CP (Ψ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (hΨ : IsCP Ψ) :
    (choi Ψ).PosSemidef := by
  let e := Fintype.equivFin A
  let w : (A × Fin (Fintype.card A)) → ℂ := fun p => if p.1 = e.symm p.2 then 1 else 0
  have hΩ : (Matrix.vecMulVec w (star w)).PosSemidef := Matrix.posSemidef_vecMulVec_self_star w
  have h := hΨ (Fintype.card A) _ hΩ
  have heq : choi Ψ = (ampliate (Fin (Fintype.card A)) Ψ (Matrix.vecMulVec w (star w))).submatrix
      (Prod.map id e) (Prod.map id e) := by
    ext p q
    simp only [Matrix.submatrix_apply, Prod.map, ampliate, choi, Matrix.of_apply, id]
    have hm : Matrix.single p.2 q.2 (1 : ℂ) = Matrix.of fun a a' =>
        Matrix.vecMulVec w (star w) (a, e p.2) (a', e q.2) := by
      ext a a'
      simp only [Matrix.of_apply, Matrix.vecMulVec_apply, w, Matrix.single_apply, Pi.star_apply,
        Equiv.symm_apply_apply]
      by_cases h1 : a = p.2 <;> by_cases h2 : a' = q.2 <;> simp [h1, h2, eq_comm]
    rw [hm]
  rw [heq]
  exact h.submatrix _

/-- Entries of the congruence `K_iᴴ C K_i` used for complete positivity. -/
private lemma congr_entry (C : Matrix (B × A) (B × A) ℂ) {k : ℕ} (u : A × Fin k → ℂ)
    (p q : B × Fin k) :
    ((Matrix.of fun (s : B × A) (t : B × Fin k) => if s.1 = t.1 then star (u (s.2, t.2)) else 0)ᴴ *
        C * (Matrix.of fun (s : B × A) (t : B × Fin k) => if s.1 = t.1 then star (u (s.2, t.2)) else 0))
        p q =
      ∑ r, ∑ r', u (r, p.2) * C (p.1, r) (q.1, r') * star (u (r', q.2)) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Fintype.sum_prod_type]
  simp only [apply_ite star, star_star, star_zero, ite_mul, zero_mul, mul_ite, mul_zero]
  have hin : ∀ (y : B) (z : A), (∑ x2 : B, ∑ x3 : A, if x2 = p.1 then u (x3, p.2) * C (x2, x3) (y, z)
      else 0) = ∑ x3 : A, u (x3, p.2) * C (p.1, x3) (y, z) := by
    intro y z
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, hin, Finset.sum_mul]
  rw [Finset.sum_comm]

private lemma CP_of_psd (C : Matrix (B × A) (B × A) ℂ) (hC : C.PosSemidef) :
    IsCP (choiInvP5 C) := by
  intro k X hX
  obtain ⟨m, v, hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hX
  let K : Fin m → Matrix (B × A) (B × Fin k) ℂ := fun i =>
    Matrix.of fun (s : B × A) (t : B × Fin k) => if s.1 = t.1 then star (v i (s.2, t.2)) else 0
  have heq : ampliate (Fin k) (choiInvP5 C) X = ∑ i, (K i)ᴴ * C * K i := by
    ext p q
    rw [Matrix.sum_apply]
    simp only [K, congr_entry]
    simp only [ampliate, Matrix.of_apply, choiInvP5_apply, hv, Matrix.sum_apply,
      Matrix.vecMulVec_apply, Pi.star_apply, Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun r' _ => Finset.sum_congr rfl (fun i _ => by ring))
  rw [heq]
  exact Matrix.posSemidef_sum _ (fun i _ => hC.conjTranspose_mul_mul_same (K i))

end P5

theorem solution {A B X : Type} [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype B] [DecidableEq B] [Fintype X]
    (Λ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (hΛ : IsChannel Λ)
    (E : X → Matrix A A ℂ) (hE : IsPOVM E) :
    ChannelPOVMCompatible Λ E ↔
      ∃ C : X → Matrix (B × A) (B × A) ℂ,
        (∑ x, C x = choi Λ) ∧ (∀ x, ptraceLeft (C x) = (E x)ᵀ) ∧ ∀ x, (C x).PosSemidef := by
  constructor
  · rintro ⟨I, hCP, hTP, hsum, htr⟩
    refine ⟨fun x => choi (I x), ?_, ?_, fun x => choi_psd_of_CP (I x) (hCP x)⟩
    · rw [← choi_sum, hsum]
    · intro x
      ext r r'
      have h := htr x (Matrix.single r r' 1)
      have h2 : ptraceLeft (choi (I x)) r r' = ((I x) (Matrix.single r r' 1)).trace := rfl
      rw [h2, h, Matrix.transpose_apply]
      simp [Matrix.trace, Matrix.mul_apply, Matrix.single_apply]
      simp only [ite_and]
      simp [Finset.sum_ite_eq]
  · rintro ⟨C, hsum, hptr, hpsd⟩
    have hsumI : ∑ x, choiInvP5 (C x) = Λ := by
      rw [choiInvP5_sum, hsum, choiInvP5_choi]
    refine ⟨fun x => choiInvP5 (C x), fun x => CP_of_psd (C x) (hpsd x), ?_, hsumI, ?_⟩
    · rw [hsumI]; exact hΛ.2
    · intro x ρ
      rw [trace_choiInvP5, hptr x]
      simp only [Matrix.transpose_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun r' _ => by ring))
