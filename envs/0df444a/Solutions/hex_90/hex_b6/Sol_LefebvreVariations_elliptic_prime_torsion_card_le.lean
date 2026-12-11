-- Prove2me | solution 1 for LefebvreVariations.elliptic_prime_torsion_card_le
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-11T13:34:08.037495+00:00
-- url     : https://prove2.me/submissions/ee2466d8-9671-431e-89c8-0459ec14e54f

import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Degree
import Theorems.hex_16.hex_96.Thm_WeierstrassCurve_Affine_Point_nsmul_some_eq_zero_iff_eval_prePsi
import Theorems.hex_1f.hex_34.Thm_WeierstrassCurve_prePsi_ne_zero_of_isElliptic
import Theorems.hex_4a.hex_97.Thm_WeierstrassCurve_Affine_Point_two_smul_some_eq_zero_iff

set_option autoImplicit false

open Polynomial WeierstrassCurve

private lemma card_points_le {K : Type*} [Field K] [DecidableEq K]
    (E : WeierstrassCurve K) (S : Finset E.toAffine.Point) (f : K[X]) (hf : f ≠ 0)
    (width : ℕ) (hwidth : 1 ≤ width)
    (hneg : 2 ≤ width ∨ ∀ P ∈ S, -P = P)
    (hroot : ∀ {x y : K} (h : E.toAffine.Nonsingular x y),
      Affine.Point.some x y h ∈ S → f.IsRoot x) :
    S.card ≤ 1 + width * f.natDegree := by
  let T := S.erase 0
  let xCoord : E.toAffine.Point → K := fun P => P.xRep 0
  have hcoords : T.image xCoord ⊆ f.roots.toFinset := by
    intro x hx
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hx
    have hmem := Finset.mem_erase.mp hP
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hf]
    cases P with
    | zero => exact (hmem.1 rfl).elim
    | some a b hab => exact hroot hab hmem.2
  have hfiber : ∀ x ∈ T.image xCoord, (T.filter fun P => xCoord P = x).card ≤ width := by
    intro x hx
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hx
    let U := T.filter fun P => xCoord P = xCoord Q
    have hpair : ∀ P ∈ U, P = Q ∨ P = -Q := by
      intro P hP
      have hmem := Finset.mem_filter.mp hP
      have hP0 := (Finset.mem_erase.mp hmem.1).1
      have hQ0 := (Finset.mem_erase.mp hQ).1
      cases P with
      | zero => exact (hP0 rfl).elim
      | some a b hab =>
        cases Q with
        | zero => exact (hQ0 rfl).elim
        | some c d hcd => exact Affine.Point.X_eq_iff.mp hmem.2
    rcases hneg with h | h
    · have hsub : U ⊆ {Q, -Q} := by
        intro P hP
        simpa only [Finset.mem_insert, Finset.mem_singleton] using hpair P hP
      exact ((Finset.card_le_card hsub).trans Finset.card_le_two).trans h
    · have hsub : U ⊆ {Q} := by
        intro P hP
        simpa [h Q (Finset.mem_erase.mp hQ).2] using hpair P hP
      exact ((Finset.card_le_card hsub).trans_eq (Finset.card_singleton Q)).trans hwidth
  have hxcard : (T.image xCoord).card ≤ f.natDegree :=
    (Finset.card_le_card hcoords).trans
      ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _))
  calc
    S.card ≤ (insert 0 T).card := Finset.card_le_card fun P hP => by
      by_cases h : P = 0
      · exact Finset.mem_insert.mpr (Or.inl h)
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨h, hP⟩))
    _ = 1 + T.card := by rw [Finset.card_insert_of_notMem (by simp [T]), Nat.add_comm]
    _ ≤ 1 + width * (T.image xCoord).card :=
      Nat.add_le_add_left (Finset.card_le_mul_card_image T width hfiber) 1
    _ ≤ 1 + width * f.natDegree := Nat.add_le_add_left (Nat.mul_le_mul_left width hxcard) 1

private lemma two_division_nonzero {K : Type*} [Field K]
    (E : WeierstrassCurve K) [E.IsElliptic] : E.Ψ₂Sq ≠ 0 := by
  by_cases h4 : (4 : K) = 0
  · have h2 : (2 : K) = 0 := by
      have h : (2 : K) * 2 = 0 := by linear_combination h4
      exact (mul_eq_zero.mp h).elim id id
    intro hz
    have hb₂ : E.b₂ = 0 := by
      simpa [Ψ₂Sq, h4, h2, coeff_C_mul, coeff_X_pow] using
        congrArg (fun f : K[X] => f.coeff 2) hz
    have hb₆ : E.b₆ = 0 := by
      simpa [Ψ₂Sq, h4, h2] using congrArg (fun f : K[X] => f.eval 0) hz
    have h₁sq : E.a₁ * E.a₁ = 0 := by simpa [b₂, h4, pow_two] using hb₂
    have h₃sq : E.a₃ * E.a₃ = 0 := by simpa [b₆, h4, pow_two] using hb₆
    have h₁ := (mul_eq_zero.mp h₁sq).elim id id
    have h₃ := (mul_eq_zero.mp h₃sq).elim id id
    exact E.isUnit_Δ.ne_zero (by simp [Δ, hb₂, hb₆, b₄, h2, h₁, h₃])
  · exact E.Ψ₂Sq_ne_zero h4

theorem solution {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (E : WeierstrassCurve K) [E.IsElliptic] (ℓ : ℕ) (hℓ : ℓ.Prime) :
    Nat.card {P : E.toAffine.Point // ℓ • P = 0} ≤ ℓ ^ 2 := by
  classical
  let pointFintype : Fintype E.toAffine.Point :=
    Fintype.ofEquiv (Option {xy : K × K // E.toAffine.Nonsingular xy.1 xy.2})
      (Affine.nonsingularPointEquiv _).symm
  let S := Finset.univ.filter fun P : E.toAffine.Point => ℓ • P = 0
  have hS : ∀ P ∈ S, ℓ • P = 0 := fun _ hP => (Finset.mem_filter.mp hP).2
  have hcard : Nat.card {P : E.toAffine.Point // ℓ • P = 0} = S.card := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_of_subtype S (fun P => by simp [S])
  rw [hcard]
  rcases hℓ.eq_two_or_odd' with rfl | hodd
  · have h := card_points_le E S E.Ψ₂Sq (two_division_nonzero E) 1 (by decide)
      (Or.inr fun P hP => (eq_neg_of_add_eq_zero_left (by simpa only [two_nsmul] using hS P hP)).symm)
      (fun h hP => (Affine.Point.two_smul_some_eq_zero_iff E h).mp (hS _ hP))
    have hd := E.natDegree_Ψ₂Sq_le
    omega
  · have h := card_points_le E S (E.preΨ' ℓ) (E.prePsi_ne_zero_of_isElliptic hodd) 2
      (by decide) (Or.inl (by decide)) (fun h hP =>
        (Affine.Point.nsmul_some_eq_zero_iff_eval_prePsi E hodd h).mp (hS _ hP))
    have hd := E.natDegree_preΨ'_le ℓ
    rw [if_neg (Nat.not_even_iff_odd.mpr hodd)] at hd
    have hpos : 1 ≤ ℓ ^ 2 := Nat.one_le_pow _ _ hℓ.pos
    omega
