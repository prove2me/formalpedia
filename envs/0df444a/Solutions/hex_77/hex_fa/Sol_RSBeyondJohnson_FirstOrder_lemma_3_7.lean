-- Prove2me | solution 1 for RSBeyondJohnson.FirstOrder.lemma_3_7
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:08:31.853332+00:00
-- url     : https://prove2.me/submissions/2822142d-386b-4f83-be2e-03e5169912c7

import Mathlib
import Definitions.hex_dd.hex_9a.Def_RSListDecodingCapacity_AllRates_Decoding
import Definitions.hex_c0.hex_b0.Def_RSBeyondJohnson_FirstOrder_Interpolation

open Polynomial
namespace RSBeyondJohnson.FirstOrder

private theorem taylorWitness {F : Type*} [Field F] (r : ℕ) (α y : F)
    (P : F[X]) (hPy : P.eval α = y) :
    ∃ E : F[X], X ^ r ∣ E ∧
      C y + (∑ j : Fin r, (-1 : F[X]) ^ ((j : ℕ) + 2) * X ^ ((j : ℕ) + 1) *
        (hasseDeriv ((j : ℕ) + 1) P).comp (C α + X)) + X * E =
        (hasseDeriv 0 P).comp (C α + X) := by
  classical
  let a : F[X] := C α + X
  let p := P.map (C : F →+* F[X])
  let q := taylor a p
  let D := fun j : ℕ => (hasseDeriv j P).comp a
  have hfull : q.eval (-X) = C y := by
    change (taylor a p).eval (-X) = C y
    rw [taylor_eval, show (-X : F[X]) + a = C α by dsimp [a]; ring]
    simpa only [p, eval_map_apply, hPy]
  have hc (j : ℕ) : q.coeff j = D j := by
    have hm : hasseDeriv j p = (hasseDeriv j P).map (C : F →+* F[X]) := by
      apply Polynomial.ext
      intro i
      simp only [p, hasseDeriv_coeff, coeff_map, map_mul, map_natCast]
    change (taylor a p).coeff j = (hasseDeriv j P).comp a
    rw [taylor_coeff, hm, eval_map] <;> rfl
  have htail : (X : F[X]) ^ (r + 1) ∣
      q.eval (-X) - ∑ j ∈ Finset.range (r + 1), q.coeff j * (-X) ^ j := by
    rw [eval_eq_sum_range' (p := q) (n := (r + 1) + (q.natDegree + 1)) (by omega),
      Finset.sum_range_add _ (r + 1) (q.natDegree + 1), add_sub_cancel_left]
    refine Finset.dvd_sum fun i _ => dvd_mul_of_dvd_right ?_ _
    exact pow_dvd_pow_of_dvd_of_le (show (X : F[X]) ∣ -X from ⟨-1, by ring⟩) (by omega)
  rw [hfull, Finset.sum_range_succ'] at htail
  simp only [hc, pow_zero, mul_one] at htail
  obtain ⟨k, hk⟩ := htail
  refine ⟨X ^ r * (-k), ⟨-k, rfl⟩, ?_⟩
  let S := fun j : ℕ => (-1 : F[X]) ^ (j + 2) * X ^ (j + 1) * D (j + 1)
  have hs (j : ℕ) : S j = -(D (j + 1) * (-X) ^ (j + 1)) := by
    dsimp only [S]
    rw [show (-X : F[X]) = (-1) * X by ring, mul_pow,
      pow_succ (-1 : F[X]) (j + 1)]
    ring
  change C y + (∑ j : Fin r, S j) + X * (X ^ r * -k) = D 0
  rw [Fin.sum_univ_eq_sum_range S r]
  simp only [hs, Finset.sum_neg_distrib]
  rw [pow_succ (X : F[X]) r] at hk
  linear_combination hk

theorem _root_.solution {F : Type*} [Field F] (d m : ℕ) (hm : 1 ≤ m) (α y : F)
    (Q : MvPolynomial (Option (Fin (d + 1))) F) (P : F[X]) (hP : P.eval α = y)
    (hQ : localConstraintMap d m α y Q = 0) :
    (X : F[X]) ^ m ∣ (RSListDecodingCapacity.AllRates.hasseJetEval d Q P).comp (X + C α) := by
  classical
  obtain ⟨E, ⟨k, hk⟩, hw⟩ := taylorWitness d α y P hP
  let D (i : ℕ) := (hasseDeriv i P).comp (C α + X)
  let e : MvPolynomial (Option (Fin d)) F →ₐ[F] F[X] :=
    MvPolynomial.aeval (fun v => Option.elim v k (fun i : Fin d => D (i.val + 1)))
  let S := aevalTower e (X : F[X])
  let J : MvPolynomial (Option (Fin (d+1))) F →ₐ[F] F[X] :=
    MvPolynomial.aeval (fun v => Option.elim v X (fun j : Fin (d+1) => hasseDeriv j.val P))
  have heq : S.comp (MvPolynomial.aeval (localSubst d α y)) = (taylorAlgHom α).comp J := by
    apply MvPolynomial.algHom_ext
    intro v
    simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, J, coe_taylorAlgHom, taylor_apply]
    cases v with
    | none => simp [localSubst, S, e, Option.elim, add_comm]
    | some j =>
      by_cases h : j.val = 0
      · simp only [localSubst, h, dif_pos, Option.elim, S, map_add, map_sum, map_mul, map_pow,
          aevalTower_C, aevalTower_X, e, MvPolynomial.aeval_C, MvPolynomial.aeval_X, map_neg, map_one]
        rw [hk, ← mul_assoc, ← pow_succ'] at hw
        simpa [D, taylor_apply, mul_right_comm, add_comm (X : F[X]) (C α)] using hw
      · have he : j.val - 1 + 1 = j.val := by omega
        simp [localSubst, h, S, e, Option.elim, D, he, taylor_apply, add_comm (X : F[X]) (C α)]
  have hdiv : (X : (MvPolynomial (Option (Fin d)) F)[X]) ^ m ∣
      MvPolynomial.aeval (localSubst d α y) Q := by
    apply X_pow_dvd_iff.mpr
    intro i hi
    exact congrFun hQ (⟨i, hi⟩ : Fin m)
  have h := map_dvd S hdiv
  change X ^ m ∣ ((taylorAlgHom α).comp J) Q
  rw [← heq]
  simpa only [AlgHom.comp_apply, map_pow, S, aevalTower_X] using h

end RSBeyondJohnson.FirstOrder
