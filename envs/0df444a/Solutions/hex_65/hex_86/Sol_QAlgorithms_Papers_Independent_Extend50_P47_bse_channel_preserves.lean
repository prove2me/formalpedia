-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Extend50.P47.bse_channel_preserves
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:05:44.126439+00:00
-- url     : https://prove2.me/submissions/6cbe6820-331b-4c89-a7aa-d48b3e5ba219

import Definitions.hex_d8.hex_84.Def_QAlgorithms_Papers_Independent_Extend50_P47

noncomputable section

open scoped ComplexConjugate ComplexOrder Matrix MatrixOrder Matrix.Norms.L2Operator
open QAlgorithms
open QAlgorithms.Papers.Independent.Extend50.P47
open QAlgorithms.Papers.Independent.Information100.P60 (Mat)

variable {G S R A B R2 S2 : Type*}
variable [Fintype G] [Group G]
variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

private lemma average_projection (U : G →* Matrix.unitaryGroup A ℂ) :
    let P := symmetryControlAverage (fun g => (U g : Mat A))
    P.IsHermitian ∧ P * P = P := by
  let W : G → Mat A := fun g => U g
  have hsum : ∑ g, (W g)ᴴ = ∑ g, W g := by
    apply Fintype.sum_equiv (Equiv.inv G)
    intro g
    change (U g : Mat A)ᴴ = (U g⁻¹ : Mat A)
    rw [map_inv]
    rfl
  have hfix (g : G) : W g * symmetryControlAverage W = symmetryControlAverage W := by
    unfold symmetryControlAverage
    rw [Matrix.mul_smul, Matrix.mul_sum]
    congr 1
    apply Fintype.sum_equiv (Equiv.mulLeft g)
    intro h
    change (U g : Mat A) * (U h : Mat A) = (U (g * h) : Mat A)
    rw [map_mul]
    rfl
  constructor
  · change (symmetryControlAverage W)ᴴ = symmetryControlAverage W
    unfold symmetryControlAverage
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sum, hsum]
    simp
  · have hn : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    change ((Fintype.card G : ℂ)⁻¹ • ∑ g, W g) * symmetryControlAverage W =
      symmetryControlAverage W
    rw [Matrix.smul_mul, Matrix.sum_mul]
    simp only [hfix, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ,
      smul_smul, inv_mul_cancel₀ hn, one_smul]

omit [DecidableEq B] in
private lemma channel_density {M : Superop A B} (hM : IsChannel M)
    {X : Mat A} (hX : IsDensityMatrix X) : IsDensityMatrix (M X) := by
  obtain ⟨m, E, hE, hm⟩ := hM
  rw [hm]
  unfold krausApply
  refine ⟨Matrix.posSemidef_sum _ fun k _ => hX.1.mul_mul_conjTranspose_same (E k), ?_⟩
  rw [Matrix.trace_sum]
  calc
    _ = ∑ k, ((E k)ᴴ * E k * X).trace :=
      Finset.sum_congr rfl fun k _ => Matrix.trace_mul_cycle _ _ _
    _ = 1 := by
      unfold IsKrausFamily at hE
      rw [← Matrix.trace_sum, ← Matrix.sum_mul, hE, Matrix.one_mul, hX.2]

omit [DecidableEq B] in
private lemma channel_duality {M : Superop A B} (hM : IsChannel M) (X : Mat A) (Y : Mat B) :
    (hsChannelAdjoint M Y * X).trace = (Y * M X).trace := by
  obtain ⟨m, E, _, hm⟩ := hM
  have hsingle (k : Fin m) (i j : A) (a b : B) :
      (E k * Matrix.single i j (1 : ℂ) * (E k)ᴴ) a b = E k a i * conj (E k b j) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single j]
    · simp
    · intro t _ ht
      rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ ht, zero_mul]
    · simp
  have hterm (k : Fin m) (i j : A) :
      ((E k)ᴴ * (Y * E k)) i j =
        ∑ a, ∑ b, conj ((E k * Matrix.single i j (1 : ℂ) * (E k)ᴴ) a b) * Y a b := by
    simp only [hsingle]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.mul_sum,
      starRingEnd_apply, star_mul, star_star]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  have hadj : hsChannelAdjoint M Y = ∑ k, (E k)ᴴ * (Y * E k) := by
    ext i j
    simp only [hsChannelAdjoint, Matrix.of_apply, hm, krausApply, Matrix.sum_apply,
      map_sum, Finset.sum_mul, hterm]
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [hadj, hm, krausApply, Matrix.sum_mul, Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

private lemma trace_product_nonneg {D X : Mat A} (hD : D.PosSemidef) (hX : X.PosSemidef) :
    0 ≤ (D * X).trace := by
  obtain ⟨C, hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hX.nonneg
  rw [hC, Matrix.star_eq_conjTranspose, Matrix.trace_mul_cycle', ← Matrix.mul_assoc]
  exact (hD.mul_mul_conjTranspose_same C).trace_nonneg

private lemma supported_of_trace {Q Y : Mat A} (hQ : Q.IsHermitian) (hQQ : Q * Q = Q)
    (hY : IsDensityMatrix Y) (ht : 1 ≤ (Q * Y).trace) : Y = Q * Y * Q := by
  obtain ⟨C, hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hY.1.nonneg
  rw [Matrix.star_eq_conjTranspose] at hC
  have hcomp : (1 - Q) * (1 - Q) = 1 - Q := by
    rw [sub_mul, one_mul, mul_sub, mul_one, hQQ, sub_self, sub_zero]
  have hz : C * (1 - Q) = 0 := by
    apply Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp
    refine le_antisymm ?_ (Matrix.posSemidef_self_mul_conjTranspose _).trace_nonneg
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hQ.eq,
      ← Matrix.mul_assoc, Matrix.mul_assoc C, hcomp, Matrix.trace_mul_cycle, ← hC,
      Matrix.trace_mul_comm, sub_mul, one_mul, Matrix.trace_sub, hY.2]
    exact sub_nonpos.mpr ht
  rw [mul_sub, mul_one, sub_eq_zero] at hz
  have hleft : Cᴴ = Q * Cᴴ := by
    simpa only [Matrix.conjTranspose_mul, hQ.eq] using congrArg Matrix.conjTranspose hz
  rw [hC, ← Matrix.mul_assoc, ← hleft, Matrix.mul_assoc, ← hz]

private lemma map_bose {P : Mat A} {Q : Mat B} {M : Superop A B}
    (hP : P * P = P) (hQ : Q.IsHermitian ∧ Q * Q = Q)
    (hM : IsChannel M) (hbound : (hsChannelAdjoint M Q - P).PosSemidef)
    {X : Mat A} (hX : Bose P X) : Bose Q (M X) := by
  have hY := channel_density hM hX.1
  refine ⟨hY, supported_of_trace hQ.1 hQ.2 hY ?_⟩
  have hPX : P * X = X := by
    calc
      P * X = P * (P * X * P) := congrArg (P * ·) hX.2
      _ = X := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hP, ← hX.2]
  have ht := trace_product_nonneg hbound hX.1.1
  rw [sub_mul, Matrix.trace_sub, channel_duality hM, hPX, hX.1.2] at ht
  exact sub_nonneg.mp ht

variable [DecidableEq G]
variable [Fintype S] [DecidableEq S] [Nonempty S]
variable [Fintype R] [DecidableEq R] [Nonempty R]
variable [Fintype R2] [DecidableEq R2] [Nonempty R2]
variable [Fintype S2] [DecidableEq S2] [Nonempty S2]

theorem solution [Nonempty S] [Nonempty R] [Nonempty R2] [Nonempty S2] (U : G →* Matrix.unitaryGroup (R × S) ℂ)
    (V : G →* Matrix.unitaryGroup (R2 × S2) ℂ)
    (N : Superop S S2) (hN : BSEChannel (fun g => (U g : Mat (R × S)))
      (fun g => (V g : Mat (R2 × S2))) N)
    (rho : Mat S) (hrho : BSE (fun g => (U g : Mat (R × S))) rho) :
    BSE (fun g => (V g : Mat (R2 × S2))) (N rho) := by
  obtain ⟨hN, M, ⟨hM, hmarg⟩, hbound⟩ := hN
  obtain ⟨hrho, X, hX, htr⟩ := hrho
  refine ⟨channel_density hN hrho, M X,
    map_bose (average_projection U).2 (average_projection V) hM hbound hX, ?_⟩
  rw [hmarg, htr]

end
