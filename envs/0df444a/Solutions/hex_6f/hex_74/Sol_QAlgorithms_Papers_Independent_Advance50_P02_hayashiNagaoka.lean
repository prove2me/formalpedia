-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Advance50.P02.hayashiNagaoka
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T15:25:06.367822+00:00
-- url     : https://prove2.me/submissions/b81a31d8-9aa6-4f0e-b32b-8b26d8c2dbc1

import Definitions.hex_93.hex_da.Def_QAlgorithms_Papers_Independent_Advance50_P02

/-!
Informal proof (Hayashi–Nagaoka 2003, Lemma 2). Let A = S + T, R = A^{-1/2} on the support
(zero on the kernel), P = support projection of A, Q = √A. Functional calculus gives
R A R = P, R A = A R = Q, R Q = P. Then 1 - R S R = (1 - P) + R T R, and with
W = c (R - 1) - 1 one checks
  c • (RHS - LHS) = c² (1 - P) + 2c(1+c) (Q - S) + c(1+c) (R-1) S (R-1) + W T W.
Each term is PSD: P ≤ 1; S ≤ √S ≤ √A since 0 ≤ S ≤ 1, S ≤ A and √ is operator monotone;
the last two are congruences of S and T.
-/

noncomputable section

open Filter

open scoped BigOperators Matrix ComplexOrder ComplexConjugate Matrix.Norms.L2Operator Topology

attribute [local instance] Classical.propDecidable Classical.decEq

open QAlgorithms.Papers.Independent.Information100.P63 (Mat)

open QAlgorithms.Papers.Independent.Information100.P71 (supportPower)

open QAlgorithms.Papers.Independent.Information100.P06 (Below)

open scoped MatrixOrder in
theorem solution {I : Type} [Fintype I] [DecidableEq I] (S T : Mat I) (hS : S.PosSemidef)
    (hSone : Below S 1) (hT : T.PosSemidef) (c : ℝ) (hc : 0 < c) :
    Below (1 - supportPower (S+T) (-(1/2 : ℝ)) * S * supportPower (S+T) (-(1/2 : ℝ)))
      (((1+c : ℝ) : ℂ) • (1-S) + ((2+c+1/c : ℝ) : ℂ) • T) := by
  have hApsd : (S + T).PosSemidef := hS.add hT
  have hspec : ∀ x ∈ spectrum ℝ (S + T), 0 ≤ x := fun x hx =>
    spectrum_nonneg_of_nonneg hApsd.nonneg hx
  have hcont : ∀ g : ℝ → ℝ, ContinuousOn g (spectrum ℝ (S + T)) := fun g =>
    (S + T).finite_real_spectrum.continuousOn g
  set A := S + T with hAdef
  set f : ℝ → ℝ := fun x => if x = 0 then 0 else Real.rpow x (-(1/2 : ℝ)) with hf
  set R := supportPower A (-(1/2 : ℝ)) with hR
  have hRdef : R = cfc f A := rfl
  set P := cfc (fun x : ℝ => if x = 0 then (0 : ℝ) else 1) A with hP
  set Q := cfc Real.sqrt A with hQ
  have hRsa : Rᴴ = R := (cfc_predicate f A : IsSelfAdjoint (cfc f A))
  have hA : A = cfc (fun x : ℝ => x) A := (cfc_id' ℝ A).symm
  have hRA : R * A = Q := by
    rw [hRdef, hQ, show cfc f A * A = cfc f A * cfc (fun x : ℝ => x) A by rw [← hA],
      ← cfc_mul _ _ _ (hcont _) (hcont _)]
    refine cfc_congr fun x hx => ?_
    have hx0 := hspec x hx
    simp only [hf]
    split_ifs with h
    · simp [h]
    · have hxp : 0 < x := lt_of_le_of_ne hx0 (Ne.symm h)
      rw [Real.sqrt_eq_rpow, show Real.rpow x (-(1/2:ℝ)) * x = x ^ (-(1/2:ℝ)) * x ^ (1:ℝ) by
        rw [Real.rpow_one]; rfl, ← Real.rpow_add hxp]
      norm_num
  have hAR : A * R = Q := by
    rw [hRdef, hQ, show A * cfc f A = cfc (fun x : ℝ => x) A * cfc f A by rw [← hA],
      ← cfc_mul _ _ _ (hcont _) (hcont _)]
    refine cfc_congr fun x hx => ?_
    have hx0 := hspec x hx
    simp only [hf]
    split_ifs with h
    · simp [h]
    · have hxp : 0 < x := lt_of_le_of_ne hx0 (Ne.symm h)
      rw [Real.sqrt_eq_rpow, show x * Real.rpow x (-(1/2:ℝ)) = x ^ (1:ℝ) * x ^ (-(1/2:ℝ)) by
        rw [Real.rpow_one]; rfl, ← Real.rpow_add hxp]
      norm_num
  have hRQ : R * Q = P := by
    rw [hRdef, hQ, hP, ← cfc_mul _ _ _ (hcont _) (hcont _)]
    refine cfc_congr fun x hx => ?_
    have hx0 := hspec x hx
    simp only [hf]
    split_ifs with h
    · simp
    · have hxp : 0 < x := lt_of_le_of_ne hx0 (Ne.symm h)
      rw [Real.sqrt_eq_rpow, show Real.rpow x (-(1/2:ℝ)) * x ^ (1/2:ℝ) =
        x ^ (-(1/2:ℝ)) * x ^ (1/2:ℝ) from rfl, ← Real.rpow_add hxp]
      norm_num
  have hRS : R * S = Q - R * T := by rw [← hRA, hAdef, mul_add]; abel
  have hSR : S * R = Q - T * R := by rw [← hAR, hAdef, add_mul]; abel
  have hP1 : (1 - P).PosSemidef :=
    Matrix.le_iff.mp (cfc_le_one _ _ (fun x _ => by split_ifs <;> norm_num))
  have hQS : (Q - S).PosSemidef := by
    have hS1 : S ≤ 1 := Matrix.le_iff.mpr hSone
    have hspecS : ∀ x ∈ spectrum ℝ S, 0 ≤ x ∧ x ≤ 1 := fun x hx =>
      ⟨spectrum_nonneg_of_nonneg hS.nonneg hx,
        (le_algebraMap_iff_spectrum_le (r := (1 : ℝ)) (a := S) hS.isHermitian).mp
          (by simpa using hS1) x hx⟩
    have hsq : ∀ X : Mat I, 0 ≤ X → CFC.sqrt X = cfc Real.sqrt X := fun X hX => by
      rw [CFC.sqrt_eq_real_sqrt X hX, cfcₙ_eq_cfc (hf := Real.continuous_sqrt.continuousOn)
        (hf0 := Real.sqrt_zero)]
    have hSA : S ≤ A := by
      rw [Matrix.le_iff, hAdef, add_sub_cancel_left]; exact hT
    have h1 : S ≤ cfc Real.sqrt S := by
      calc S = cfc (fun x : ℝ => x) S := (cfc_id' ℝ S hS.isHermitian).symm
        _ ≤ cfc Real.sqrt S := cfc_mono fun x hx => by
          obtain ⟨h0, h1⟩ := hspecS x hx
          exact Real.le_sqrt_of_sq_le (by nlinarith)
    refine Matrix.le_iff.mp (h1.trans ?_)
    rw [← hsq S hS.nonneg, hQ, ← hsq A hApsd.nonneg]
    exact CFC.sqrt_le_sqrt S A hSA
  set W : Mat I := (c : ℂ) • (R - 1) - 1 with hW
  have hE : ((c ^ 2 : ℝ) : ℂ) • (1 - P) + ((2 * c * (1 + c) : ℝ) : ℂ) • (Q - S) +
      ((c * (1 + c) : ℝ) : ℂ) • ((R - 1)ᴴ * S * (R - 1)) + Wᴴ * T * W =
      (c : ℂ) • ((((1+c : ℝ) : ℂ) • (1-S) + ((2+c+1/c : ℝ) : ℂ) • T) - (1 - R * S * R)) := by
    have hWsa : Wᴴ = W := by
      simp [hW, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hRsa]
    rw [hWsa, Matrix.conjTranspose_sub, hRsa, Matrix.conjTranspose_one, hW]
    have hinv : (c : ℂ) * (c : ℂ)⁻¹ = 1 := mul_inv_cancel₀ (by exact_mod_cast hc.ne')
    push_cast
    simp only [smul_sub, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, mul_one, one_mul,
      smul_add, mul_assoc]
    rw [hSR]
    simp only [smul_sub, mul_sub, hRQ, hRS]
    linear_combination (norm := module) hinv.symm • T
  have hnn : ∀ r : ℝ, 0 ≤ r → (0 : ℂ) ≤ (r : ℂ) := fun r hr => Complex.zero_le_real.mpr hr
  have hEpos := (((hP1.smul (hnn (c ^ 2) (by positivity))).add
    (hQS.smul (hnn (2 * c * (1 + c)) (by positivity)))).add
    ((hS.conjTranspose_mul_mul_same (R - 1)).smul (hnn (c * (1 + c)) (by positivity)))).add
    (hT.conjTranspose_mul_mul_same W)
  rw [hE] at hEpos
  have h2 := hEpos.smul (hnn c⁻¹ (by positivity))
  rw [smul_smul, show ((c⁻¹ : ℝ) : ℂ) * (c : ℂ) = 1 by
    push_cast; exact inv_mul_cancel₀ (by exact_mod_cast hc.ne'), one_smul] at h2
  exact h2
