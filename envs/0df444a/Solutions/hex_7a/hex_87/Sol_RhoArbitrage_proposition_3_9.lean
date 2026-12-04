-- Prove2me | solution 1 for RhoArbitrage.proposition_3_9
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-04T15:21:04.353195+00:00
-- url     : https://prove2.me/submissions/f6d99a99-23c7-4ba9-b1f6-a685a03d96aa

import Mathlib
import Definitions.hex_e7.hex_66.Def_RhoArbitrage_IsRieszL
import Definitions.hex_83.hex_14.Def_RhoArbitrage_IsRiskFunctional
import Definitions.hex_99.hex_65.Def_RhoArbitrage_rhoInf
import Definitions.hex_4a.hex_cc.Def_RhoArbitrage_Market
import Definitions.hex_12.hex_51.Def_RhoArbitrage_Market_rhoNu
import Definitions.hex_20.hex_6b.Def_RhoArbitrage_IsSmallestPosHomMajorant
import Theorems.hex_e0.hex_e8.Thm_RhoArbitrage_display_2_1

open MeasureTheory RhoArbitrage

private lemma const_mem_L {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : Set (Ω → ℝ)} (hL : IsRieszL P L) (c : ℝ) : (fun _ : Ω => c) ∈ L :=
  hL.bounded_mem (fun _ => c) aestronglyMeasurable_const ⟨|c|, Filter.Eventually.of_forall fun _ => le_rfl⟩

private lemma R_mem_L {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : Set (Ω → ℝ)} (hL : IsRieszL P L) {M : Market Ω} (hM : M.Standing P L)
    (i : Fin M.d) : M.R i ∈ L := by
  have h1 : M.R i = (M.S0 i)⁻¹ • (M.S1 i + (fun _ => -M.S0 i)) := by
    ext ω; simp [Market.R, sub_eq_add_neg, div_eq_inv_mul]
  rw [h1]
  exact hL.smul_mem _ _ (hL.add_mem _ (hM.S1_mem i) _ (const_mem_L hL (-M.S0 i)))

private lemma R_sub_r_mem_L {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : Set (Ω → ℝ)} (hL : IsRieszL P L) {M : Market Ω} (hM : M.Standing P L)
    (i : Fin M.d) : (fun ω => M.R i ω - M.r) ∈ L := by
  have h1 : (fun ω => M.R i ω - M.r) = M.R i + (fun _ => -M.r) := by
    ext ω; simp [sub_eq_add_neg]
  rw [h1]
  exact hL.add_mem _ (R_mem_L hL hM i) _ (const_mem_L hL (-M.r))

private lemma finset_sum_mem_L {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : Set (Ω → ℝ)} (hL : IsRieszL P L) (s : Finset ι) (f : ι → Ω → ℝ)
    (hf : ∀ i ∈ s, f i ∈ L) : (fun ω => ∑ i ∈ s, f i ω) ∈ L := by
  classical
  induction s using Finset.induction_on with
  | empty => convert hL.zero_mem; simp
  | insert a s ha ih =>
    have h1 : (fun ω => ∑ i ∈ insert a s, f i ω) = f a + (fun ω => ∑ i ∈ s, f i ω) := by
      ext ω; simp [Finset.sum_insert ha]
    rw [h1]
    exact hL.add_mem _ (hf a (Finset.mem_insert_self a s)) _
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma X_mem_L {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : Set (Ω → ℝ)} (hL : IsRieszL P L) {M : Market Ω} (hM : M.Standing P L)
    (π : Fin M.d → ℝ) : M.X π ∈ L := by
  have h1 : M.X π = fun ω => ∑ i : Fin M.d, (π i • (fun ω => M.R i ω - M.r)) ω := by
    ext ω; simp [Market.X]
  rw [h1]
  exact finset_sum_mem_L hL Finset.univ _ fun i _ => hL.smul_mem (π i) _ (R_sub_r_mem_L hL hM i)

private lemma X_smul {Ω : Type*} (M : Market Ω) (t : ℝ) (π : Fin M.d → ℝ) :
    M.X (t • π) = t • M.X π := by
  ext ω; simp [Market.X, Finset.mul_sum, mul_assoc]

private lemma smul_mem_Pi {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (M : Market Ω) {ν : ℝ} {π : Fin M.d → ℝ} (hπ : π ∈ M.Pi P ν) (t : ℝ) :
    t • π ∈ M.Pi P (t * ν) := by
  show ∫ ω, M.X (t • π) ω ∂P = t * ν
  have h1 : ∫ ω, M.X (t • π) ω ∂P = t * ∫ ω, M.X π ω ∂P := by
    simpa [X_smul] using integral_const_mul t (M.X π)
  rw [h1, hπ]

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (L : Set (Ω → ℝ)) (hL : IsRieszL P L) (ρ : (Ω → ℝ) → EReal)
    (hρ : IsRiskFunctional P L ρ) (M : Market Ω) (hM : M.Standing P L) :
    (∀ ν : ℝ, 0 ≤ ν → ∀ lam : ℝ, 1 ≤ lam →
      (lam : EReal) * M.rhoNu P ρ ν ≤ M.rhoNu P ρ (lam * ν)) ∧
    M.rhoNu P ρ 0 ≤ 0 ∧
    IsPosHomMajorant (M.rhoNu P ρ) (M.rhoNu P (rhoInf ρ)) := by
  have h21 := display_2_1 P L hL ρ hρ
  have hpos_inf : ∀ X ∈ L, ∀ lam : ℝ, 0 < lam → rhoInf ρ (lam • X) = (lam : EReal) * rhoInf ρ X :=
    h21.2.2.1
  have hle_inf : ∀ X ∈ L, ρ X ≤ rhoInf ρ X := h21.2.2.2.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ν _ lam hlam
    have hlam0 : 0 < lam := lt_of_lt_of_le zero_lt_one hlam
    unfold Market.rhoNu
    refine le_sInf ?_
    rintro _ ⟨π, hπ, rfl⟩
    let π' : Fin M.d → ℝ := lam⁻¹ • π
    have hπ' : π' ∈ M.Pi P ν := by
      have h1 := smul_mem_Pi P M hπ lam⁻¹
      rwa [← mul_assoc, inv_mul_cancel₀ hlam0.ne', one_mul] at h1
    have hle1 : M.rhoNu P ρ ν ≤ ρ (M.X π') := sInf_le ⟨π', hπ', rfl⟩
    have hmul := mul_le_mul_of_nonneg_left hle1 (EReal.coe_nonneg.mpr hlam0.le)
    have hstar := hρ.star_shaped (M.X π') (X_mem_L hL hM π') lam hlam
    have hsmul : lam • M.X π' = M.X π := by
      rw [← X_smul, smul_smul, mul_inv_cancel₀ hlam0.ne', one_smul]
    rw [hsmul] at hstar
    exact le_trans hmul hstar
  · have h0_mem : (0 : Fin M.d → ℝ) ∈ M.Pi P 0 := by
      show ∫ ω, M.X 0 ω ∂P = 0
      have hX0 : M.X 0 = 0 := by ext ω; simp [Market.X]
      rw [hX0]
      simp
    have hle : M.rhoNu P ρ 0 ≤ ρ (M.X 0) := sInf_le ⟨0, h0_mem, rfl⟩
    have hX0 : M.X 0 = 0 := by ext ω; simp [Market.X]
    rwa [hX0, hρ.normalised] at hle
  · have hge : ∀ ν : ℝ, ∀ lam : ℝ, 0 < lam →
        (lam : EReal) * M.rhoNu P (rhoInf ρ) ν ≤ M.rhoNu P (rhoInf ρ) (lam * ν) := by
      intro ν lam hlam
      unfold Market.rhoNu
      refine le_sInf ?_
      rintro _ ⟨π, hπ, rfl⟩
      let π' : Fin M.d → ℝ := lam⁻¹ • π
      have hπ' : π' ∈ M.Pi P ν := by
        have h1 := smul_mem_Pi P M hπ lam⁻¹
        rwa [← mul_assoc, inv_mul_cancel₀ hlam.ne', one_mul] at h1
      have hle1 : M.rhoNu P (rhoInf ρ) ν ≤ rhoInf ρ (M.X π') := sInf_le ⟨π', hπ', rfl⟩
      have hmul := mul_le_mul_of_nonneg_left hle1 (EReal.coe_nonneg.mpr hlam.le)
      have hhom := hpos_inf (M.X π') (X_mem_L hL hM π') lam hlam
      have hsmul : lam • M.X π' = M.X π := by
        rw [← X_smul, smul_smul, mul_inv_cancel₀ hlam.ne', one_smul]
      rw [hsmul] at hhom
      rwa [← hhom] at hmul
    intro ν _ lam hlam
    apply le_antisymm _ (hge ν lam hlam)
    have hinv := hge (lam * ν) lam⁻¹ (inv_pos.mpr hlam)
    rw [← mul_assoc, inv_mul_cancel₀ hlam.ne', one_mul] at hinv
    have hmul := mul_le_mul_of_nonneg_left hinv (EReal.coe_nonneg.mpr hlam.le)
    rwa [← mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ hlam.ne', EReal.coe_one, one_mul] at hmul
  · intro ν _
    unfold Market.rhoNu
    refine le_sInf ?_
    rintro _ ⟨π, hπ, rfl⟩
    exact le_trans (sInf_le ⟨π, hπ, rfl⟩) (hle_inf (M.X π) (X_mem_L hL hM π))
