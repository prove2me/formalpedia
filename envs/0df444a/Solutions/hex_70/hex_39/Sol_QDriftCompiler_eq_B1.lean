-- Prove2me | solution 1 for QDriftCompiler.eq_B1
-- status  : ACCEPTED   (prove)
-- author  : @entmoot
-- created : 2026-12-11T04:09:33.316831+00:00
-- url     : https://prove2.me/submissions/51b6abb6-01f2-4beb-9731-aae53065b042

import Mathlib
import Definitions.hex_d4.hex_8a.Def_QDriftCompiler_Channels

open scoped Matrix ComplexOrder Kronecker ENNReal Matrix.Norms.L2Operator
open QDriftCompiler QAlgorithms

noncomputable section

theorem solution {d : ℕ} (H : Op d) (hH : H.IsHermitian) (t : ℝ) (ρ : Op d) :
    HasSum (fun n : ℕ => (((t ^ n / (n.factorial : ℝ)) : ℝ) : ℂ) • ((liouvillian H ^ n) ρ))
      (expConj H t ρ) := by
  letI : NormedRing (Op d) := Matrix.instL2OpNormedRing
  letI : NormedAlgebra ℂ (Op d) := Matrix.instL2OpNormedAlgebra
  obtain ⟨Lm, hLm⟩ : ∃ f : Op d → (Op d →L[ℂ] Op d),
      ∀ Y, f Y = (LinearMap.mulLeft ℂ Y).toContinuousLinearMap := ⟨_, fun Y => rfl⟩
  obtain ⟨Rm, hRm⟩ : ∃ f : Op d → (Op d →L[ℂ] Op d),
      ∀ Y, f Y = (LinearMap.mulRight ℂ Y).toContinuousLinearMap := ⟨_, fun Y => rfl⟩
  have hLmA : ∀ Y M, Lm Y M = Y * M := fun Y M => by rw [hLm]; rfl
  have hRmA : ∀ Y M, Rm Y M = M * Y := fun Y M => by rw [hRm]; rfl
  obtain ⟨X, hX⟩ : ∃ X : Op d, X = Complex.I • H := ⟨_, rfl⟩
  have hLmPow : ∀ (Y : Op d) (n : ℕ) (M : Op d), (Lm Y ^ n) M = Y ^ n * M := by
    intro Y n
    induction n with
    | zero => intro M; simp
    | succ n ih =>
      intro M
      rw [pow_succ' (Lm Y), ContinuousLinearMap.mul_apply, hLmA, ih, ← mul_assoc, ← pow_succ']
  have hRmPow : ∀ (Y : Op d) (n : ℕ) (M : Op d), (Rm Y ^ n) M = M * Y ^ n := by
    intro Y n
    induction n with
    | zero => intro M; simp
    | succ n ih =>
      intro M
      rw [pow_succ' (Rm Y), ContinuousLinearMap.mul_apply, hRmA, ih, mul_assoc, pow_succ Y n]
  -- exponential of a left multiplication
  have hLeft : ∀ (s : ℂ) (M : Op d),
      (NormedSpace.exp (Lm (s • X))) M = NormedSpace.exp (s • X) * M := by
    intro s M
    have h1 : HasSum (fun n : ℕ => (ContinuousLinearMap.apply ℂ (Op d) M)
        (((n.factorial)⁻¹ : ℂ) • (Lm (s • X)) ^ n)) ((ContinuousLinearMap.apply ℂ (Op d) M)
        (NormedSpace.exp (Lm (s • X)))) :=
      (ContinuousLinearMap.apply ℂ (Op d) M).hasSum
        (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (Lm (s • X)))
    have h2 : HasSum (fun n : ℕ => (LinearMap.mulRight ℂ M).toContinuousLinearMap
        (((n.factorial)⁻¹ : ℂ) • (s • X) ^ n)) ((LinearMap.mulRight ℂ M).toContinuousLinearMap
        (NormedSpace.exp (s • X))) :=
      (LinearMap.mulRight ℂ M).toContinuousLinearMap.hasSum
        (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (s • X))
    have hfun : (fun n : ℕ => (LinearMap.mulRight ℂ M).toContinuousLinearMap
        (((n.factorial)⁻¹ : ℂ) • (s • X) ^ n))
        = (fun n : ℕ => (ContinuousLinearMap.apply ℂ (Op d) M)
        (((n.factorial)⁻¹ : ℂ) • (Lm (s • X)) ^ n)) := by
      funext n
      simp only [ContinuousLinearMap.apply_apply, ContinuousLinearMap.smul_apply, smul_apply,
        hLmPow, LinearMap.coe_toContinuousLinearMap', LinearMap.mulRight_apply, smul_mul_assoc]
    rw [hfun] at h2
    have h := h2.unique h1
    simpa using h.symm
  -- exponential of a right multiplication
  have hRight : ∀ (s : ℂ) (M : Op d),
      (NormedSpace.exp (Rm (s • X))) M = M * NormedSpace.exp (s • X) := by
    intro s M
    have h1 : HasSum (fun n : ℕ => (ContinuousLinearMap.apply ℂ (Op d) M)
        (((n.factorial)⁻¹ : ℂ) • (Rm (s • X)) ^ n)) ((ContinuousLinearMap.apply ℂ (Op d) M)
        (NormedSpace.exp (Rm (s • X)))) :=
      (ContinuousLinearMap.apply ℂ (Op d) M).hasSum
        (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (Rm (s • X)))
    have h2 : HasSum (fun n : ℕ => (LinearMap.mulLeft ℂ M).toContinuousLinearMap
        (((n.factorial)⁻¹ : ℂ) • (s • X) ^ n)) ((LinearMap.mulLeft ℂ M).toContinuousLinearMap
        (NormedSpace.exp (s • X))) :=
      (LinearMap.mulLeft ℂ M).toContinuousLinearMap.hasSum
        (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (s • X))
    have hfun : (fun n : ℕ => (LinearMap.mulLeft ℂ M).toContinuousLinearMap
        (((n.factorial)⁻¹ : ℂ) • (s • X) ^ n))
        = (fun n : ℕ => (ContinuousLinearMap.apply ℂ (Op d) M)
        (((n.factorial)⁻¹ : ℂ) • (Rm (s • X)) ^ n)) := by
      funext n
      simp only [ContinuousLinearMap.apply_apply, ContinuousLinearMap.smul_apply, smul_apply,
        hRmPow, LinearMap.coe_toContinuousLinearMap', LinearMap.mulLeft_apply, mul_smul_comm]
    rw [hfun] at h2
    have h := h2.unique h1
    simpa using h.symm
  obtain ⟨T, hT⟩ : ∃ T : Op d →L[ℂ] Op d, T = Lm X - Rm X := ⟨_, rfl⟩
  have hTx : ∀ x, T x = liouvillian H x := by
    intro x
    rw [hT, ContinuousLinearMap.sub_apply, hLmA, hRmA, hX]
    simp only [liouvillian, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply, smul_mul_assoc, mul_smul_comm, smul_sub]
  have hTpow : ∀ n : ℕ, (T ^ n) ρ = (liouvillian H ^ n) ρ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ' T, ContinuousLinearMap.mul_apply, ih, hTx, pow_succ' (liouvillian H),
        Module.End.mul_apply]
  have hcT : ∀ (c : ℂ) (n : ℕ) (M : Op d), ((c • T) ^ n) M = c ^ n • (T ^ n) M := by
    intro c n
    induction n with
    | zero => intro M; simp
    | succ n ih =>
      intro M
      rw [pow_succ' (c • T), ContinuousLinearMap.mul_apply, ih, ContinuousLinearMap.smul_apply,
        map_smul, smul_smul, pow_succ' T, ContinuousLinearMap.mul_apply, pow_succ' c]
  have hsplit : (t : ℂ) • T = Lm ((t : ℂ) • X) + Rm ((-(t : ℂ)) • X) := by
    rw [hT]
    refine ContinuousLinearMap.ext fun M => ?_
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.sub_apply, hLmA, hRmA, smul_mul_assoc, mul_smul_comm, smul_sub,
      neg_smul, mul_neg, sub_eq_add_neg, smul_eq_mul, ContinuousLinearMap.neg_apply, smul_add,
      smul_neg]
  have hcomm : Commute (Lm ((t : ℂ) • X)) (Rm ((-(t : ℂ)) • X)) := by
    show Lm _ * Rm _ = Rm _ * Lm _
    ext M
    simp only [ContinuousLinearMap.mul_apply, hLmA, hRmA, mul_assoc]
  have hadd := NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℂ) (𝔸 := Op d →L[ℂ] Op d) hcomm
    (by rw [NormedSpace.expSeries_radius_eq_top, Metric.eball_top_eq_univ]; exact Set.mem_univ _)
    (by rw [NormedSpace.expSeries_radius_eq_top, Metric.eball_top_eq_univ]; exact Set.mem_univ _)
  have hexp : NormedSpace.exp ((t : ℂ) • T) ρ = expConj H t ρ := by
    rw [hsplit, hadd, ContinuousLinearMap.mul_apply, hRight, hLeft]
    simp only [expConj, conjMap, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply]
    rw [hX, smul_smul, smul_smul, neg_mul]
  have hterm : ∀ n : ℕ, (((n.factorial)⁻¹ : ℂ) • ((t : ℂ) • T) ^ n) ρ
      = (((t ^ n / (n.factorial : ℝ)) : ℝ) : ℂ) • (liouvillian H ^ n) ρ := by
    intro n
    rw [ContinuousLinearMap.smul_apply, hcT, smul_smul, ← hTpow]
    congr 1
    push_cast
    ring
  have hev := (ContinuousLinearMap.apply ℂ (Op d) ρ).hasSum
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) ((t : ℂ) • T))
  have hfun2 : (fun n : ℕ => (((t ^ n / (n.factorial : ℝ)) : ℝ) : ℂ) • (liouvillian H ^ n) ρ)
      = fun n : ℕ => ((((n.factorial)⁻¹ : ℂ) • ((t : ℂ) • T) ^ n) ρ) :=
    funext fun n => (hterm n).symm
  rw [hfun2, ← hexp]
  exact hev
