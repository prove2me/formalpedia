-- Prove2me | solution 1 for AmortChanDiv.proposition_45
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @amenyxia
-- created : 2026-12-18T06:48:47.194869+00:00
-- url     : https://prove2.me/submissions/e8456d4d-25b0-4af8-b6d0-6a5b4e5abdd2
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_cc.hex_23.Def_AmortChanDiv_ChannelDivergences
import Theorems.hex_16.hex_3c.Thm_AmortChanDiv_lemma_44

set_option autoImplicit false

open Matrix ComplexOrder MatrixMap Filter Topology Kronecker

noncomputable section

open Classical

open AmortChanDiv
open RegChannelRenyi (IsCPTP IsDensity idTensor traceNorm msqrt fidelity)

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

private lemma idTensor_isCPTP {r : Type} [Fintype r] [DecidableEq r]
    {N : MatrixMap a b ℂ} (hN : IsCPTP N) : IsCPTP (idTensor r N) :=
  ⟨IsCompletelyPositive.kron IsCompletelyPositive.id hN.1,
   IsTracePreserving.kron IsTracePreserving.id hN.2⟩

private lemma isDensity_map {c d : Type} [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    {Φ : MatrixMap c d ℂ} (hΦ : IsCPTP Φ) {ρ : Matrix c c ℂ} (hρ : IsDensity ρ) :
    IsDensity (Φ ρ) :=
  ⟨hΦ.1.IsPositive hρ.1, (hΦ.2 ρ).trans hρ.2⟩

private lemma msqrt_mul_msqrt_self {d : Type} [Fintype d] [DecidableEq d]
    {ρ : Matrix d d ℂ} (hρ : ρ.PosSemidef) :
    msqrt ρ * msqrt ρ = ρ := by
  have hself : IsSelfAdjoint ρ := hρ.isHermitian
  rw [msqrt, ← cfc_mul (R := ℝ) (f := Real.sqrt) (g := Real.sqrt) (a := ρ)
    (HermitianMat.continuousOn_finite _ _) (HermitianMat.continuousOn_finite _ _)]
  have hspec : Set.EqOn (fun x => Real.sqrt x * Real.sqrt x) _root_.id (spectrum ℝ ρ) := by
    intro x hx
    rw [hρ.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    exact Real.mul_self_sqrt (hρ.eigenvalues_nonneg i)
  rw [cfc_congr hspec, cfc_id ℝ ρ]

private lemma traceNorm_posSemidef {d : Type} [Fintype d] [DecidableEq d]
    {ρ : Matrix d d ℂ} (hρ : ρ.PosSemidef) :
    traceNorm ρ = ρ.trace.re := by
  have hself : IsSelfAdjoint ρ := hρ.isHermitian
  rw [traceNorm, msqrt, hρ.isHermitian.eq]
  have hsq : ρ * ρ = cfc (fun x : ℝ => x * x) ρ := by
    have hc := cfc_mul (R := ℝ) (f := _root_.id) (g := _root_.id) (a := ρ)
      (HermitianMat.continuousOn_finite _ _) (HermitianMat.continuousOn_finite _ _)
    rw [cfc_id ℝ ρ] at hc
    exact hc.symm
  rw [hsq, ← cfc_comp' (R := ℝ) Real.sqrt (fun x : ℝ => x * x) ρ
    (HermitianMat.continuousOn_finite _ _) (HermitianMat.continuousOn_finite _ _)]
  have hspec : Set.EqOn (fun x => Real.sqrt (x * x)) _root_.id (spectrum ℝ ρ) := by
    intro x hx
    rw [hρ.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    exact Real.sqrt_mul_self (hρ.eigenvalues_nonneg i)
  rw [cfc_congr hspec, cfc_id ℝ ρ]

private lemma fidelity_self {d : Type} [Fintype d] [DecidableEq d]
    {ρ : Matrix d d ℂ} (hρ : IsDensity ρ) :
    fidelity ρ ρ = 1 := by
  rw [fidelity, msqrt_mul_msqrt_self hρ.1, traceNorm_posSemidef hρ.1, hρ.2]
  norm_num

private lemma cDist_self {d : Type} [Fintype d] [DecidableEq d]
    {ρ : Matrix d d ℂ} (hρ : IsDensity ρ) :
    cDist ρ ρ = 0 := by
  simp [cDist, fidelity_self hρ]

private lemma bures_self {d : Type} [Fintype d] [DecidableEq d]
    {ρ : Matrix d d ℂ} (hρ : IsDensity ρ) :
    bures ρ ρ = 0 := by
  simp [bures, fidelity_self hρ]

theorem solution [Nonempty a] (N M : MatrixMap a b ℂ) (hN : IsCPTP N) (hM : IsCPTP M) :
    amortD cDistF N M = chanD cDistF N M ∧ amortD buresF N M = chanD buresF N M := by
  constructor
  · apply le_antisymm
    · refine iSup_le fun k => iSup_le fun ρ => iSup_le fun σ => iSup_le fun ⟨hρ, hσ⟩ => ?_
      have hN' := idTensor_isCPTP (r := Fin (k + 1)) hN
      have hM' := idTensor_isCPTP (r := Fin (k + 1)) hM
      have htri := (AmortChanDiv.lemma_44 (idTensor (Fin (k + 1)) N) hN'.1.IsPositive hN'.2
        ρ σ (idTensor (Fin (k + 1)) M σ) hρ hσ (isDensity_map hM' hσ)).1
      have hsub : cDistF (Fin (k + 1) × b) (idTensor (Fin (k + 1)) N ρ) (idTensor (Fin (k + 1)) M σ) -
          cDistF (Fin (k + 1) × a) ρ σ ≤
          cDistF (Fin (k + 1) × b) (idTensor (Fin (k + 1)) N σ) (idTensor (Fin (k + 1)) M σ) := by
        simp only [cDistF, cDist] at htri ⊢
        rw [← EReal.coe_add] at htri
        rw [← EReal.coe_sub]
        apply EReal.coe_le_coe_iff.mpr
        have h := EReal.coe_le_coe_iff.mp htri
        linarith
      exact le_trans hsub (le_iSup_of_le k (le_iSup_of_le σ (le_iSup_of_le hσ le_rfl)))
    · refine iSup_le fun k => iSup_le fun ρ => iSup_le fun hρ => ?_
      have heq : cDistF (Fin (k + 1) × b) (idTensor (Fin (k + 1)) N ρ) (idTensor (Fin (k + 1)) M ρ) =
          cDistF (Fin (k + 1) × b) (idTensor (Fin (k + 1)) N ρ) (idTensor (Fin (k + 1)) M ρ) -
          cDistF (Fin (k + 1) × a) ρ ρ := by
        simp [cDistF, cDist_self hρ]
      rw [heq]
      exact le_iSup_of_le k (le_iSup_of_le ρ (le_iSup_of_le ρ (le_iSup_of_le ⟨hρ, hρ⟩ le_rfl)))
  · apply le_antisymm
    · refine iSup_le fun k => iSup_le fun ρ => iSup_le fun σ => iSup_le fun ⟨hρ, hσ⟩ => ?_
      have hN' := idTensor_isCPTP (r := Fin (k + 1)) hN
      have hM' := idTensor_isCPTP (r := Fin (k + 1)) hM
      have htri := (AmortChanDiv.lemma_44 (idTensor (Fin (k + 1)) N) hN'.1.IsPositive hN'.2
        ρ σ (idTensor (Fin (k + 1)) M σ) hρ hσ (isDensity_map hM' hσ)).2
      have hsub : buresF (Fin (k + 1) × b) (idTensor (Fin (k + 1)) N ρ) (idTensor (Fin (k + 1)) M σ) -
          buresF (Fin (k + 1) × a) ρ σ ≤
          buresF (Fin (k + 1) × b) (idTensor (Fin (k + 1)) N σ) (idTensor (Fin (k + 1)) M σ) := by
        simp only [buresF, bures] at htri ⊢
        rw [← EReal.coe_add] at htri
        rw [← EReal.coe_sub]
        apply EReal.coe_le_coe_iff.mpr
        have h := EReal.coe_le_coe_iff.mp htri
        linarith
      exact le_trans hsub (le_iSup_of_le k (le_iSup_of_le σ (le_iSup_of_le hσ le_rfl)))
    · refine iSup_le fun k => iSup_le fun ρ => iSup_le fun hρ => ?_
      have heq : buresF (Fin (k + 1) × b) (idTensor (Fin (k + 1)) N ρ) (idTensor (Fin (k + 1)) M ρ) =
          buresF (Fin (k + 1) × b) (idTensor (Fin (k + 1)) N ρ) (idTensor (Fin (k + 1)) M ρ) -
          buresF (Fin (k + 1) × a) ρ ρ := by
        simp [buresF, bures_self hρ]
      rw [heq]
      exact le_iSup_of_le k (le_iSup_of_le ρ (le_iSup_of_le ρ (le_iSup_of_le ⟨hρ, hρ⟩ le_rfl)))
