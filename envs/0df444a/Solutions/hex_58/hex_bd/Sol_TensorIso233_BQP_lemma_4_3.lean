-- Prove2me | solution 1 for TensorIso233.BQP.lemma_4_3
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T11:30:39.710022+00:00
-- url     : https://prove2.me/submissions/ba27bfcf-5a0f-4648-a05c-0ccdbd9a4069

import Definitions.hex_61.hex_59.Def_TensorIso233_BQP_Tensor

open TensorIso233.BQP

namespace P2M_58bddc56

lemma toQ_mul (M N : Mat3) : toQ (M * N) = toQ M * toQ N := by
  unfold toQ
  exact Matrix.map_mul (f := Int.castRingHom ℚ)

lemma toQ_det (M : Mat3) : (toQ M).det = ((M.det : ℤ) : ℚ) := by
  unfold toQ
  rw [show (Int.cast : ℤ → ℚ) = ⇑(Int.castRingHom ℚ) from rfl]
  exact (RingHom.map_det (Int.castRingHom ℚ) M).symm

lemma toQ_inj {M N : Mat3} (h : toQ M = toQ N) : M = N := by
  ext i j
  have := congrFun (congrFun h i) j
  simpa [toQ] using this

lemma act_one (P Q : GL3) (T : Tensor) :
    act 1 P Q T = ((P : Mat3) * T.1 * ((Q⁻¹ : GL3) : Mat3),
      (P : Mat3) * T.2 * ((Q⁻¹ : GL3) : Mat3)) := by
  simp [act]

lemma det_eq (T T' : Tensor) (hf : detForm T = detForm T') : T.1.det = T'.1.det := by
  have key : ∀ S : Tensor, MvPolynomial.eval ![(1 : ℤ), 0] (detForm S) = S.1.det := by
    intro S
    unfold detForm
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp [pencilPoly]
  rw [← key T, ← key T', hf]

lemma main (A B A' B' : Mat3) (hdet : A.det = A'.det) (hA : A.det ≠ 0) :
    (StrictEquiv (A, B) (A', B') ↔
      ∃ P Q : GL3, (P : Mat3) * A = A' * (Q : Mat3) ∧
        toQ (Q : Mat3) * opD (A, B) = opD (A', B') * toQ (Q : Mat3)) ∧
    (StrictEquiv (A, B) (A', B') ↔
      ∃ P Q : GL3, (P : Mat3) * A = A' * (Q : Mat3) ∧
        toQ (Q : Mat3) * opD (A, B) = opD (A', B') * toQ (Q : Mat3) ∧
        toQ (P : Mat3) * opE (A, B) = opE (A', B') * toQ (P : Mat3)) := by
  have hA' : A'.det ≠ 0 := hdet ▸ hA
  have hAu : IsUnit (toQ A).det := by
    rw [toQ_det]; exact isUnit_iff_ne_zero.mpr (by exact_mod_cast hA)
  have hA'u : IsUnit (toQ A').det := by
    rw [toQ_det]; exact isUnit_iff_ne_zero.mpr (by exact_mod_cast hA')
  have hD : opD (A, B) = (toQ A)⁻¹ * toQ B := rfl
  have hD' : opD (A', B') = (toQ A')⁻¹ * toQ B' := rfl
  have hE : opE (A, B) = toQ B * (toQ A)⁻¹ := rfl
  have hE' : opE (A', B') = toQ B' * (toQ A')⁻¹ := rfl
  have key1 : ∀ P Q : Mat3, P * A = A' * Q → (toQ A')⁻¹ * toQ P = toQ Q * (toQ A)⁻¹ := by
    intro P Q h
    have h' : toQ P * toQ A = toQ A' * toQ Q := by rw [← toQ_mul, ← toQ_mul, h]
    calc (toQ A')⁻¹ * toQ P = (toQ A')⁻¹ * toQ P * (toQ A * (toQ A)⁻¹) := by
          rw [Matrix.mul_nonsing_inv _ hAu, Matrix.mul_one]
      _ = (toQ A')⁻¹ * (toQ P * toQ A) * (toQ A)⁻¹ := by simp only [Matrix.mul_assoc]
      _ = (toQ A')⁻¹ * (toQ A' * toQ Q) * (toQ A)⁻¹ := by rw [h']
      _ = toQ Q * (toQ A)⁻¹ := by
          rw [← Matrix.mul_assoc (toQ A')⁻¹, Matrix.nonsing_inv_mul _ hA'u, Matrix.one_mul]
  have fwd : StrictEquiv (A, B) (A', B') → ∃ P Q : GL3, (P : Mat3) * A = A' * (Q : Mat3) ∧
        toQ (Q : Mat3) * opD (A, B) = opD (A', B') * toQ (Q : Mat3) ∧
        toQ (P : Mat3) * opE (A, B) = opE (A', B') * toQ (P : Mat3) := by
    rintro ⟨P, Q, -, hact⟩
    rw [act_one] at hact
    have h1 : (P : Mat3) * A * ((Q⁻¹ : GL3) : Mat3) = A' := congrArg Prod.fst hact
    have h2 : (P : Mat3) * B * ((Q⁻¹ : GL3) : Mat3) = B' := congrArg Prod.snd hact
    have hQ : ((Q⁻¹ : GL3) : Mat3) * (Q : Mat3) = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    have e1 : (P : Mat3) * A = A' * (Q : Mat3) := by
      rw [← h1, Matrix.mul_assoc, hQ, Matrix.mul_one]
    have e2 : (P : Mat3) * B = B' * (Q : Mat3) := by
      rw [← h2, Matrix.mul_assoc, hQ, Matrix.mul_one]
    have k := key1 _ _ e1
    have e2' : toQ (P : Mat3) * toQ B = toQ B' * toQ (Q : Mat3) := by
      rw [← toQ_mul, ← toQ_mul, e2]
    refine ⟨P, Q, e1, ?_, ?_⟩
    · rw [hD, hD']
      calc toQ (Q : Mat3) * ((toQ A)⁻¹ * toQ B)
          = (toQ (Q : Mat3) * (toQ A)⁻¹) * toQ B := by rw [Matrix.mul_assoc]
        _ = ((toQ A')⁻¹ * toQ (P : Mat3)) * toQ B := by rw [k]
        _ = (toQ A')⁻¹ * (toQ (P : Mat3) * toQ B) := by rw [Matrix.mul_assoc]
        _ = (toQ A')⁻¹ * (toQ B' * toQ (Q : Mat3)) := by rw [e2']
        _ = (toQ A')⁻¹ * toQ B' * toQ (Q : Mat3) := by rw [Matrix.mul_assoc]
    · rw [hE, hE']
      calc toQ (P : Mat3) * (toQ B * (toQ A)⁻¹)
          = (toQ (P : Mat3) * toQ B) * (toQ A)⁻¹ := by rw [Matrix.mul_assoc]
        _ = (toQ B' * toQ (Q : Mat3)) * (toQ A)⁻¹ := by rw [e2']
        _ = toQ B' * (toQ (Q : Mat3) * (toQ A)⁻¹) := by rw [Matrix.mul_assoc]
        _ = toQ B' * ((toQ A')⁻¹ * toQ (P : Mat3)) := by rw [k]
        _ = toQ B' * (toQ A')⁻¹ * toQ (P : Mat3) := by rw [Matrix.mul_assoc]
  have bwd : (∃ P Q : GL3, (P : Mat3) * A = A' * (Q : Mat3) ∧
        toQ (Q : Mat3) * opD (A, B) = opD (A', B') * toQ (Q : Mat3)) →
        StrictEquiv (A, B) (A', B') := by
    rintro ⟨P, Q, e1, hDQ⟩
    rw [hD, hD'] at hDQ
    have e1' : toQ (P : Mat3) * toQ A = toQ A' * toQ (Q : Mat3) := by
      rw [← toQ_mul, ← toQ_mul, e1]
    have e2' : toQ (P : Mat3) * toQ B = toQ B' * toQ (Q : Mat3) := by
      calc toQ (P : Mat3) * toQ B = toQ (P : Mat3) * (toQ A * ((toQ A)⁻¹ * toQ B)) := by
            rw [← Matrix.mul_assoc (toQ A), Matrix.mul_nonsing_inv _ hAu, Matrix.one_mul]
        _ = (toQ (P : Mat3) * toQ A) * ((toQ A)⁻¹ * toQ B) := by rw [Matrix.mul_assoc]
        _ = toQ A' * (toQ (Q : Mat3) * ((toQ A)⁻¹ * toQ B)) := by rw [e1', Matrix.mul_assoc]
        _ = toQ A' * ((toQ A')⁻¹ * toQ B' * toQ (Q : Mat3)) := by rw [hDQ]
        _ = toQ B' * toQ (Q : Mat3) := by
            rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hA'u,
              Matrix.one_mul]
    have e2 : (P : Mat3) * B = B' * (Q : Mat3) := by
      apply toQ_inj
      rw [toQ_mul, toQ_mul, e2']
    have hQ : (Q : Mat3) * ((Q⁻¹ : GL3) : Mat3) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    refine ⟨P, Q, ?_, ?_⟩
    · have hdd := congrArg Matrix.det e1
      rw [Matrix.det_mul, Matrix.det_mul, ← hdet, mul_comm A.det] at hdd
      exact mul_right_cancel₀ hA hdd
    · rw [act_one]
      refine Prod.ext ?_ ?_
      · change (P : Mat3) * A * ((Q⁻¹ : GL3) : Mat3) = A'
        rw [e1, Matrix.mul_assoc, hQ, Matrix.mul_one]
      · change (P : Mat3) * B * ((Q⁻¹ : GL3) : Mat3) = B'
        rw [e2, Matrix.mul_assoc, hQ, Matrix.mul_one]
  refine ⟨⟨fun h => ?_, bwd⟩, ⟨fwd, fun ⟨P, Q, e1, hDQ, _⟩ => bwd ⟨P, Q, e1, hDQ⟩⟩⟩
  obtain ⟨P, Q, e1, hDQ, -⟩ := fwd h
  exact ⟨P, Q, e1, hDQ⟩

end P2M_58bddc56

open P2M_58bddc56

theorem solution (T T' : Tensor) (hf : detForm T = detForm T') (hA : T.1.det ≠ 0) :
    (StrictEquiv T T' ↔
      ∃ P Q : GL3, (P : Mat3) * T.1 = T'.1 * (Q : Mat3) ∧
        toQ (Q : Mat3) * opD T = opD T' * toQ (Q : Mat3)) ∧
    (StrictEquiv T T' ↔
      ∃ P Q : GL3, (P : Mat3) * T.1 = T'.1 * (Q : Mat3) ∧
        toQ (Q : Mat3) * opD T = opD T' * toQ (Q : Mat3) ∧
        toQ (P : Mat3) * opE T = opE T' * toQ (P : Mat3)) := by
  have hdet := det_eq T T' hf
  obtain ⟨A, B⟩ := T
  obtain ⟨A', B'⟩ := T'
  exact main A B A' B' hdet hA
