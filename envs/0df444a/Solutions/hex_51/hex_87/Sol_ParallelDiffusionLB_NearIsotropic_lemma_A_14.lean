-- Prove2me | solution 1 for ParallelDiffusionLB.NearIsotropic.lemma_A_14
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T22:50:35.074989+00:00
-- url     : https://prove2.me/submissions/6bd06771-1464-4440-8640-df26662e9e52

import Theorems.hex_e2.hex_30.Thm_ParallelDiffusionLB_NearIsotropic_lemma_A_8
import Theorems.hex_9d.hex_c1.Thm_ParallelDiffusionLB_NearIsotropic_infra_logLikelihood_coord
import Theorems.hex_95.hex_e2.Thm_ParallelDiffusionLB_NearIsotropic_infra_oracle_measurable

open MeasureTheory ProbabilityTheory ParallelDiffusionLB.NearIsotropic
open scoped ENNReal RealInnerProductSpace
noncomputable section

open Classical in
theorem F14_uniform_apply {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (P : Finset α) (A : Set α) :
    uniformFinset P A = ((P.filter (· ∈ A)).card : ℝ≥0∞) / P.card := by
  rw [uniformFinset, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply]
  simp only [Measure.dirac_apply, smul_eq_mul]
  rw [ENNReal.div_eq_inv_mul]
  congr 1
  rw [Finset.card_filter]
  push_cast
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : x ∈ A <;> simp [h]

theorem F14_count {α : Type*} [Fintype α] [DecidableEq α] (n : ℕ) (hn : 1 ≤ n) (A : Finset α) :
    (((Finset.univ : Finset α).powersetCard n).filter (fun S => ∃ y ∈ S, y ∈ A)).card
      * Fintype.card α ≤ A.card * n * ((Finset.univ : Finset α).powersetCard n).card := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  set P := (Finset.univ : Finset α).powersetCard (k + 1) with hP
  have hy : ∀ y : α, (P.filter (fun S => y ∈ S)).card ≤ (Fintype.card α - 1).choose k := by
    intro y
    have hsub : P.filter (fun S => y ∈ S) ⊆
        ((Finset.univ.erase y).powersetCard k).image (insert y) := by
      intro S hS
      rw [Finset.mem_filter, hP, Finset.mem_powersetCard] at hS
      rw [Finset.mem_image]
      refine ⟨S.erase y, ?_, Finset.insert_erase hS.2⟩
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.erase_subset_erase _ hS.1.1, ?_⟩
      rw [Finset.card_erase_of_mem hS.2, hS.1.2]; rfl
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_image_le
      _ = _ := by
        rw [Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ]
  have h1 : (P.filter (fun S => ∃ y ∈ S, y ∈ A)).card ≤ A.card * (Fintype.card α - 1).choose k := by
    have hsub : P.filter (fun S => ∃ y ∈ S, y ∈ A) ⊆ A.biUnion (fun y => P.filter (fun S => y ∈ S)) := by
      intro S hS
      rw [Finset.mem_filter] at hS
      obtain ⟨y, hyS, hyA⟩ := hS.2
      rw [Finset.mem_biUnion]
      exact ⟨y, hyA, Finset.mem_filter.2 ⟨hS.1, hyS⟩⟩
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ ∑ y ∈ A, (P.filter (fun S => y ∈ S)).card := Finset.card_biUnion_le
      _ ≤ ∑ _y ∈ A, (Fintype.card α - 1).choose k := Finset.sum_le_sum (fun y _ => hy y)
      _ = _ := by rw [Finset.sum_const, smul_eq_mul]
  have hPc : P.card = (Fintype.card α).choose (k + 1) := by
    rw [hP, Finset.card_powersetCard, Finset.card_univ]
  rcases Nat.eq_zero_or_pos (Fintype.card α) with h0 | hpos
  · rw [h0]; simp
  · obtain ⟨M, hM⟩ : ∃ M, Fintype.card α = M + 1 := ⟨Fintype.card α - 1, by omega⟩
    have key := Nat.add_one_mul_choose_eq M k
    rw [hPc, hM]
    rw [hM] at h1
    simp only [Nat.add_sub_cancel] at h1
    calc _ ≤ A.card * M.choose k * (M + 1) := Nat.mul_le_mul_right _ h1
      _ = A.card * ((M + 1) * M.choose k) := by ring
      _ = _ := by rw [key]; ring

theorem F14_gate_eq_one {m : ℕ} (B : ℕ) (ε ρ : ℝ) (S : Finset (Cube m)) (τ : ℝ) (x : E m) :
    gate B ε ρ S τ x = 1 ↔ cutoff m B ε ρ τ ≤ evidence S τ x := by
  unfold gate
  constructor
  · intro h
    have h2 : (1 : ℝ) ≤ max 0 (1 + evidence S τ x - cutoff m B ε ρ τ) := min_eq_left_iff.mp h
    rcases le_max_iff.mp h2 with h3 | h3
    · norm_num at h3
    · linarith
  · intro h
    exact min_eq_left (le_max_of_le_right (by linarith))

theorem F14_evidence_attained {m : ℕ} (S : Finset (Cube m)) (hS : S.Nonempty) (τ : ℝ) (x : E m) :
    ∃ y ∈ S, evidence S τ x = logLikelihood τ y x := by
  obtain ⟨y0, hy0, hmax⟩ := S.exists_max_image (fun y => logLikelihood τ y x) hS
  refine ⟨y0, hy0, ?_⟩
  unfold evidence
  apply IsGreatest.csSup_eq
  constructor
  · exact ⟨y0, hy0, rfl⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact hmax y hy

theorem F14_blind (m B n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) (γ ε ρ : ℝ) (hγ : 0 < γ) (x : E m) :
    (codebookLaw m n).real {S | x ∈ recognizingEvent B ε ρ γ S} ≤
      n * Real.exp (-cutoff m B ε ρ γ) := by
  classical
  set c := cutoff m B ε ρ γ
  set A : Finset (Cube m) := Finset.univ.filter (fun y => c ≤ logLikelihood γ y x) with hA
  set P := (Finset.univ : Finset (Cube m)).powersetCard n with hP
  have hLL := (infra_logLikelihood_coord m γ hγ)
  -- size of A
  have hAcard : (A.card : ℝ) ≤ Real.exp (-c) * 2 ^ m := by
    have hsum := hLL.2.1 x
    calc (A.card : ℝ) = ∑ _y ∈ A, (1 : ℝ) := by simp
      _ ≤ ∑ y ∈ A, Real.exp (-c) * likelihood γ y x := by
          apply Finset.sum_le_sum
          intro y hy
          rw [hA, Finset.mem_filter] at hy
          have hpos := (hLL.1 y x).1
          have hL : likelihood γ y x = Real.exp (logLikelihood γ y x) := by
            unfold logLikelihood; rw [Real.exp_log hpos]
          rw [hL, ← Real.exp_add]
          exact Real.one_le_exp (by linarith [hy.2])
      _ ≤ ∑ y : Cube m, Real.exp (-c) * likelihood γ y x := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          intro y _ _
          exact mul_nonneg (Real.exp_pos _).le (hLL.1 y x).1.le
      _ = Real.exp (-c) * 2 ^ m := by rw [← Finset.mul_sum, hsum]
  -- subset of counted sets
  have hsub : P.filter (· ∈ {S : Finset (Cube m) | x ∈ recognizingEvent B ε ρ γ S}) ⊆
      P.filter (fun S => ∃ y ∈ S, y ∈ A) := by
    intro S hS
    rw [Finset.mem_filter] at hS ⊢
    refine ⟨hS.1, ?_⟩
    have hSn : S.Nonempty := by
      rw [hP, Finset.mem_powersetCard] at hS
      rw [← Finset.card_pos]; omega
    have hg : gate B ε ρ S γ x = 1 := hS.2
    rw [F14_gate_eq_one] at hg
    obtain ⟨y, hyS, hy⟩ := F14_evidence_attained S hSn γ x
    refine ⟨y, hyS, ?_⟩
    rw [hA, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hy ▸ hg⟩
  have hcount := F14_count n hn A
  have hcardC : Fintype.card (Cube m) = 2 ^ m := by simp
  rw [hcardC] at hcount
  have hreal : (codebookLaw m n).real {S | x ∈ recognizingEvent B ε ρ γ S} =
      ((P.filter (· ∈ {S : Finset (Cube m) | x ∈ recognizingEvent B ε ρ γ S})).card : ℝ) / P.card := by
    rw [Measure.real, codebookLaw, F14_uniform_apply, ENNReal.toReal_div]
    simp [hP]
  rw [hreal]
  rcases Nat.eq_zero_or_pos P.card with h0 | hPpos
  · rw [h0]; simp; positivity
  have hPr : (0 : ℝ) < P.card := by exact_mod_cast hPpos
  rw [div_le_iff₀ hPr]
  have h1 : ((P.filter (fun S => ∃ y ∈ S, y ∈ A)).card : ℝ) * 2 ^ m ≤ A.card * n * P.card := by
    exact_mod_cast hcount
  have h2 : ((P.filter (· ∈ {S : Finset (Cube m) | x ∈ recognizingEvent B ε ρ γ S})).card : ℝ)
      ≤ (P.filter (fun S => ∃ y ∈ S, y ∈ A)).card := by exact_mod_cast Finset.card_le_card hsub
  have h2m : (0 : ℝ) < 2 ^ m := by positivity
  have h3 : (A.card : ℝ) * n * P.card ≤ Real.exp (-c) * 2 ^ m * n * P.card := by
    have : (0:ℝ) ≤ n * P.card := by positivity
    nlinarith
  have h4 : ((P.filter (· ∈ {S : Finset (Cube m) | x ∈ recognizingEvent B ε ρ γ S})).card : ℝ) * 2 ^ m
      ≤ Real.exp (-c) * 2 ^ m * n * P.card := by nlinarith
  have h5 : ((P.filter (· ∈ {S : Finset (Cube m) | x ∈ recognizingEvent B ε ρ γ S})).card : ℝ)
      ≤ Real.exp (-c) * n * P.card := by
    by_contra hc; push Not at hc
    have : Real.exp (-c) * n * P.card * 2 ^ m < _ * 2 ^ m := mul_lt_mul_of_pos_right hc h2m
    nlinarith
  nlinarith [Real.exp_pos (-c)]

theorem F14_margin (m B n : ℕ) (hm : 1 ≤ m) (γ ε ρ κmax : ℝ) (hγ : 0 < γ)
    (hmargin : Real.sqrt (8 * Real.log (1 / gateBudget m B ε ρ γ) / m) / γ ≤
      (informationLevel m γ - κmax) / 2)
    (hn : 1 ≤ n) (hκ : rate m n ≤ κmax) :
    (n : ℝ) * Real.exp (-cutoff m B ε ρ γ) ≤
      Real.exp (-((informationLevel m γ - κmax) / 2) * m) := by
  set X := Real.log (1 / gateBudget m B ε ρ γ)
  set α := informationLevel m γ
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hlogn : Real.log n ≤ κmax * m := by
    unfold rate at hκ
    rwa [div_le_iff₀ hm0] at hκ
  have hsq : Real.sqrt (8 * m * X) = m * Real.sqrt (8 * X / m) := by
    have : 8 * (m : ℝ) * X = m ^ 2 * (8 * X / m) := by field_simp
    rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq hm0.le]
  have hcut : cutoff m B ε ρ γ ≥ m * α - m * ((α - κmax) / 2) := by
    unfold cutoff
    rw [hsq, mul_div_assoc]
    have := mul_le_mul_of_nonneg_left hmargin hm0.le
    linarith
  rw [show (n : ℝ) = Real.exp (Real.log n) from (Real.exp_log hn0).symm, ← Real.exp_add]
  apply Real.exp_le_exp.2
  nlinarith

theorem solution (m B n : ℕ) (hm : 2 ≤ m) (hB : 1 ≤ B)
    (γ ε ρ κmin κmax : ℝ) (hγ : 0 < γ) (hmg : Real.sqrt 2 * γ ≤ m)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1/10)
    (hkmin : 0 < κmin) (hkk : κmin < κmax) (hkmax : κmax < informationLevel m γ)
    (hmargin : Real.sqrt (8 * Real.log (1 / gateBudget m B ε ρ γ) / m) / γ ≤
      (informationLevel m γ - κmax) / 2)
    (hn : 1 ≤ n) (hnm : n ≤ 2 ^ m) (hκ : rate m n ≤ κmax) :
    (∀ S : Finset (Cube m), S.card = n →
      recognizingEvent B ε ρ γ S = {x | cutoff m B ε ρ γ ≤ evidence S γ x} ∧
      1 - gateBudget m B ε ρ γ ≤ (blockLaw S γ).real (recognizingEvent B ε ρ γ S)) ∧
    (∀ x, (codebookLaw m n).real {S | x ∈ recognizingEvent B ε ρ γ S} ≤
      n * Real.exp (-cutoff m B ε ρ γ)) ∧
    (n : ℝ) * Real.exp (-cutoff m B ε ρ γ) ≤
      Real.exp (-((informationLevel m γ - κmax) / 2) * m) ∧
    (∀ νV : Measure (E m), IsProbabilityMeasure νV →
      (νV.prod (codebookLaw m n)).real {vS | vS.1 ∈ recognizingEvent B ε ρ γ vS.2} ≤
        Real.exp (-((informationLevel m γ - κmax) / 2) * m)) := by
  have hm1 : 1 ≤ m := by omega
  have hblind := F14_blind m B n hm1 hn γ ε ρ hγ
  have hmarg := F14_margin m B n hm1 γ ε ρ κmax hγ hmargin hn hκ
  refine ⟨?_, hblind, hmarg, ?_⟩
  · intro S hS
    have hSn : S.Nonempty := by rw [← Finset.card_pos]; omega
    refine ⟨?_, ?_⟩
    · ext x
      exact F14_gate_eq_one B ε ρ S γ x
    · exact (lemma_A_8 m B hB γ ε ρ hγ hm hmg hε hε1 hρ hρ1 S hSn γ le_rfl).1
  · intro νV hνV
    set T : Set (E m × Finset (Cube m)) := {vS | vS.1 ∈ recognizingEvent B ε ρ γ vS.2} with hT
    have hEmeas : ∀ S : Finset (Cube m), MeasurableSet (recognizingEvent B ε ρ γ S) := by
      intro S
      rcases S.eq_empty_or_nonempty with h | h
      · subst h
        have : recognizingEvent B ε ρ γ (∅ : Finset (Cube m)) =
            {_x | min 1 (max 0 (1 + 0 - cutoff m B ε ρ γ)) = (1 : ℝ)} := by
          ext x
          simp [recognizingEvent, gate, evidence]
        rw [this]
        exact MeasurableSet.const _
      · let L : Layout := ⟨B, m, 0, by omega, by omega⟩
        have := (infra_oracle_measurable L γ ε ρ hγ (fun _ => Finset.univ)
          (fun _ => Finset.univ_nonempty)).2.2 S h
        exact this
    have hTmeas : MeasurableSet T := by
      have : T = ⋃ S : Finset (Cube m), (recognizingEvent B ε ρ γ S) ×ˢ {S} := by
        ext ⟨v, S⟩
        simp [hT]
      rw [this]
      exact MeasurableSet.iUnion (fun S => (hEmeas S).prod (measurableSet_singleton S))
    set b := (n : ℝ) * Real.exp (-cutoff m B ε ρ γ)
    have hb0 : 0 ≤ b := by positivity
    have hfin : ∀ A : Set (Finset (Cube m)), codebookLaw m n A ≠ ⊤ := by
      intro A
      classical
      rw [codebookLaw, F14_uniform_apply]
      apply ENNReal.div_ne_top (by simp)
      rw [Finset.card_powersetCard, Finset.card_univ]
      simp only [ne_eq, Nat.cast_eq_zero]
      have : n ≤ Fintype.card (Cube m) := by simpa using hnm
      exact (Nat.choose_pos this).ne'
    have hsec : ∀ v : E m, codebookLaw m n (Prod.mk v ⁻¹' T) ≤ ENNReal.ofReal b := by
      intro v
      have h := hblind v
      rw [ENNReal.le_ofReal_iff_toReal_le (hfin _) hb0]
      exact h
    have hprod : (νV.prod (codebookLaw m n)) T ≤ ENNReal.ofReal b := by
      rw [Measure.prod_apply hTmeas]
      calc ∫⁻ v, codebookLaw m n (Prod.mk v ⁻¹' T) ∂νV ≤ ∫⁻ _v, ENNReal.ofReal b ∂νV :=
            lintegral_mono hsec
        _ = ENNReal.ofReal b := by simp
    have : (νV.prod (codebookLaw m n)).real T ≤ b := by
      rw [Measure.real]
      exact ENNReal.toReal_le_of_le_ofReal hb0 hprod
    linarith
