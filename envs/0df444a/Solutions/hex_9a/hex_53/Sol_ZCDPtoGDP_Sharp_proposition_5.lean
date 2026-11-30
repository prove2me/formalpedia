-- Prove2me | solution 1 for ZCDPtoGDP.Sharp.proposition_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:25:50.211898+00:00
-- url     : https://prove2.me/submissions/41b72458-7097-4479-98aa-5b90643bf67a

import Mathlib
import Definitions.hex_e6.hex_2f.Def_ZCDPtoGDP_Sharp_Privacy
import Definitions.hex_96.hex_ec.Def_ZCDPtoGDP_Sharp_Analysis
import Theorems.hex_1a.hex_d7.Thm_ZCDPtoGDP_Sharp_Aux_conversion
import Theorems.hex_60.hex_d8.Thm_ZCDPtoGDP_Sharp_Aux_rr_zcdp
import Theorems.hex_05.hex_4f.Thm_ZCDPtoGDP_Sharp_Aux_kzcdp_sym_ge
import Theorems.hex_32.hex_bb.Thm_ZCDPtoGDP_Sharp_Aux_phi_facts
import Theorems.hex_52.hex_47.Thm_ZCDPtoGDP_Sharp_Aux_bern_renyi

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace ZG_P5
open ZCDPtoGDP.Sharp

lemma rr_true (t : ℝ) : randResp t true = bern (Real.sigmoid t) := rfl
lemma rr_false (t : ℝ) : randResp t false = bern (Real.sigmoid (-t)) := rfl

lemma bern_prob (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : IsProbabilityMeasure (bern p) :=
  (Aux.bern_renyi p p 2 hp0 hp1 hp0 hp1 (by norm_num)).1

instance rr_markov (t : ℝ) : IsMarkovKernel (randResp t) :=
  ⟨fun x => by
    cases x
    · rw [rr_false]; exact bern_prob _ (Real.sigmoid_nonneg _) (Real.sigmoid_le_one _)
    · rw [rr_true]; exact bern_prob _ (Real.sigmoid_nonneg _) (Real.sigmoid_le_one _)⟩

lemma bern_integral (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (φ : Bool → ℝ) :
    ∫ ω, φ ω ∂(bern p) = p * φ true + (1 - p) * φ false := by
  unfold bern
  have h1 : 0 ≤ 1 - p := by linarith
  rw [integral_add_measure, integral_smul_measure, integral_smul_measure, integral_dirac,
    integral_dirac, ENNReal.toReal_ofReal hp0, ENNReal.toReal_ofReal h1]
  · simp [smul_eq_mul]
  · exact Integrable.of_finite.smul_measure ENNReal.ofReal_ne_top
  · exact Integrable.of_finite.smul_measure ENNReal.ofReal_ne_top

lemma tanh_half_eq (t : ℝ) : Real.tanh (t / 2) = 2 * Real.sigmoid t - 1 := by
  rw [Real.tanh_eq, Real.sigmoid_def]
  have h2 : Real.exp (-t) = Real.exp (-(t / 2)) * Real.exp (-(t / 2)) := by
    rw [← Real.exp_add]; ring_nf
  have he : Real.exp (t / 2) * Real.exp (-(t / 2)) = 1 := by
    rw [← Real.exp_add]; simp
  have hp : 0 < Real.exp (t / 2) := Real.exp_pos _
  have hq : 0 < Real.exp (-(t / 2)) := Real.exp_pos _
  rw [h2]
  field_simp
  nlinarith [he]

end ZG_P5

open ZCDPtoGDP.Sharp in
theorem solution (t : ℝ) (ht : 0 ≤ t) :
    IsZCDP rrAdj (randResp t) (t * Real.tanh (t / 2)) ∧
    (∀ ρ' : ℝ, ρ' < t * Real.tanh (t / 2) → ¬ IsZCDP rrAdj (randResp t) ρ') ∧
    IsGDP rrAdj (randResp t) (2 * stdNormalQuantile (Real.sigmoid t)) ∧
    (∀ μ' : ℝ, μ' < 2 * stdNormalQuantile (Real.sigmoid t) →
      ¬ IsGDP rrAdj (randResp t) μ') := by
  obtain ⟨-, hPhiMono, hPhiBd, hPhiNeg, -, -, hPhiQ, -, hQneg, -, -⟩ := Aux.phi_facts
  have hz : IsZCDP rrAdj (randResp t) (t * Real.tanh (t / 2)) := by
    intro x x' hxx' η hη
    obtain ⟨h1, h2⟩ := Aux.rr_zcdp t η hη
    cases x <;> cases x'
    · exact absurd rfl hxx'
    · rw [ZG_P5.rr_false, ZG_P5.rr_true]; exact h2
    · rw [ZG_P5.rr_true, ZG_P5.rr_false]; exact h1
    · exact absurd rfl hxx'
  have hρ0 : 0 ≤ t * Real.tanh (t / 2) := by
    rw [ZG_P5.tanh_half_eq]
    have := Real.sigmoid_le ht; rw [Real.sigmoid_zero] at this
    exact mul_nonneg ht (by linarith)
  refine ⟨hz, ?_, ?_, ?_⟩
  · intro ρ' hρ' hz'
    have hK := Aux.kzcdp_sym_ge t ht
    have hlt : ((ρ' : ℝ) : EReal) < kZCDP (Real.sigmoid (-t)) (Real.sigmoid t) :=
      lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 hρ') hK
    unfold kZCDP at hlt
    obtain ⟨⟨η, hη⟩, hηlt⟩ := lt_iSup_iff.1 hlt
    simp only at hηlt
    have hmax : max (renyiDiv η (bern (Real.sigmoid (-t))) (bern (Real.sigmoid t)))
        (renyiDiv η (bern (Real.sigmoid t)) (bern (Real.sigmoid (-t)))) ≤ ((ρ' * η : ℝ) : EReal) := by
      refine max_le ?_ ?_
      · have := hz' false true (by simp [rrAdj]) η hη
        rwa [ZG_P5.rr_false, ZG_P5.rr_true] at this
      · have := hz' true false (by simp [rrAdj]) η hη
        rwa [ZG_P5.rr_true, ZG_P5.rr_false] at this
    have hηpos : 0 < η := by linarith
    have := mul_le_mul_of_nonneg_left hmax (show (0:EReal) ≤ ((η⁻¹ : ℝ) : EReal) from
      EReal.coe_nonneg.2 (inv_nonneg.2 hηpos.le))
    rw [← EReal.coe_mul, show η⁻¹ * (ρ' * η) = ρ' by field_simp] at this
    exact absurd hηlt (not_lt.2 this)
  · exact Aux.conversion (t * Real.tanh (t / 2)) t hρ0 ht rfl rrAdj
      (fun x x' h => fun h' => h h'.symm) (randResp t) hz
  · intro μ' hμ' hgdp
    have hs0 : 0 < Real.sigmoid (-t) := Real.sigmoid_pos _
    have hs1 : Real.sigmoid (-t) < 1 := Real.sigmoid_lt_one _
    have h := hgdp false true (by simp [rrAdj]) (Real.sigmoid (-t)) hs0.le hs1.le
    rw [ZG_P5.rr_false, ZG_P5.rr_true] at h
    -- the test "output = 1"
    set φ : Bool → ℝ := fun b => if b then 1 else 0 with hφ
    have hφtest : IsTest φ := ⟨measurable_of_countable _, fun b => by cases b <;> simp [hφ]⟩
    have hP : ∫ ω, φ ω ∂(bern (Real.sigmoid (-t))) = Real.sigmoid (-t) := by
      rw [ZG_P5.bern_integral _ hs0.le hs1.le]; simp [hφ]
    have hQ : ∫ ω, φ ω ∂(bern (Real.sigmoid t)) = Real.sigmoid t := by
      rw [ZG_P5.bern_integral _ (Real.sigmoid_nonneg _) (Real.sigmoid_le_one _)]; simp [hφ]
    have := ZG_P5.bern_prob (Real.sigmoid t) (Real.sigmoid_nonneg _) (Real.sigmoid_le_one _)
    have hT : tradeOff (bern (Real.sigmoid (-t))) (bern (Real.sigmoid t)) (Real.sigmoid (-t)) ≤
        1 - Real.sigmoid t := by
      unfold tradeOff
      have hbdd : BddBelow (Set.range fun ψ : {ψ : Bool → ℝ // IsTest ψ ∧
          ∫ ω, ψ ω ∂(bern (Real.sigmoid (-t))) ≤ Real.sigmoid (-t)} =>
          1 - ∫ ω, ψ.1 ω ∂(bern (Real.sigmoid t))) := by
        refine ⟨0, ?_⟩
        rintro _ ⟨ψ, rfl⟩
        have hint : Integrable ψ.1 (bern (Real.sigmoid t)) := Integrable.of_finite
        have : ∫ ω, ψ.1 ω ∂(bern (Real.sigmoid t)) ≤ ∫ _ω, (1:ℝ) ∂(bern (Real.sigmoid t)) :=
          integral_mono hint (integrable_const _) fun ω => (ψ.2.1.2 ω).2
        simp only [integral_const, smul_eq_mul, mul_one, probReal_univ] at this
        linarith
      have := ciInf_le hbdd ⟨φ, hφtest, le_of_eq hP⟩
      simp only at this; rwa [hQ] at this
    have hG : gaussTradeOff μ' (Real.sigmoid (-t)) =
        stdNormalCDF (stdNormalQuantile (Real.sigmoid t) - μ') := by
      simp [gaussTradeOff, Real.sigmoid_neg, not_le.2 (Real.sigmoid_lt_one t), not_le.2 (Real.sigmoid_pos t)]
    rw [hG] at h
    have hlt : stdNormalCDF (- stdNormalQuantile (Real.sigmoid t)) <
        stdNormalCDF (stdNormalQuantile (Real.sigmoid t) - μ') := hPhiMono (by linarith)
    rw [hPhiNeg, hPhiQ _ (Real.sigmoid_pos t) (Real.sigmoid_lt_one t)] at hlt
    linarith
