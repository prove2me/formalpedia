-- Prove2me | solution 1 for CarbonPricingTraffic.section_3_2_affine_factor
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:00:21.277062+00:00
-- url     : https://prove2.me/submissions/07004567-314f-42df-a18a-4094985cbf34

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Definitions.hex_c5.hex_db.Def_CarbonPricingTraffic_Smoothness
import Theorems.hex_73.hex_eb.Thm_CarbonPricingTraffic_section_3_2_affine_smooth
import Theorems.hex_92.hex_6f.Thm_CarbonPricingTraffic_corollary_3_2
import Theorems.hex_8f.hex_0e.Thm_CarbonPricingTraffic_proposition_3_1

open CarbonPricingTraffic in
theorem solution :
    let C : FunctionClass := fun N c => ∃ (A : N.Path → N.Path → ℝ) (b : N.Flow),
      (∀ i k, A i k = A k i) ∧ (∀ v : N.Flow, 0 ≤ ∑ i, ∑ k, v i * A i k * v k) ∧
      (∀ ip, 0 ≤ b ip) ∧ (∀ x ∈ N.feasible, ∀ ip, 0 ≤ ∑ k, A ip k * x k + b ip) ∧
      c = fun x ip => ∑ k, A ip k * x k + b ip
    priceOfStability C = ENNReal.ofReal (4 / 3) ∧ implementabilityFactor C = ENNReal.ofReal (4 / 3) ∧
      smoothnessBound C = ENNReal.ofReal (4 / 3) := by
  intro C
  have hC : IsContinuousClass C := by
    rintro N c ⟨A, b, -, -, -, hg, rfl⟩
    refine ⟨Continuous.continuousOn (continuous_pi fun ip => ?_), hg⟩
    exact (continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_apply k)).add
      continuous_const
  have hR : smoothnessBound C ≤ ENNReal.ofReal (4 / 3) := by
    unfold smoothnessBound
    refine iSup_le fun N => iSup_le fun c => iSup_le fun hc => ?_
    obtain ⟨A, b, hs, hp, hb, hg, rfl⟩ := hc
    have hsm := (section_3_2_affine_smooth N A hs hp b hb hg).1
    refine iInf_le_of_le 1 (iInf_le_of_le (1 / 4) (iInf_le_of_le hsm (le_of_eq ?_)))
    norm_num
  have hσ := corollary_3_2 C hC
  have hP := proposition_3_1 C hC
  -- the Pigou instance
  have hPoS : ENNReal.ofReal (4 / 3) ≤ priceOfStability C := by
    let N : Inst := { I := Unit, P := fun _ => Fin 2, d := fun _ => 1, d_pos := fun _ => one_pos }
    let A : N.Path → N.Path → ℝ := fun i k => if (i.2 : Fin 2) = 0 ∧ (k.2 : Fin 2) = 0 then 1 else 0
    let b : N.Flow := fun i => if (i.2 : Fin 2) = 0 then 0 else 1
    have hsum : ∀ f : N.Path → ℝ, ∑ ip, f ip = f ⟨(), 0⟩ + f ⟨(), 1⟩ := by
      intro f
      rw [Fintype.sum_sigma, Fintype.sum_unique]
      exact Fin.sum_univ_two (fun p => f ⟨default, p⟩)
    have f10 : ((1 : Fin 2) ≠ 0) := by decide
    have hc0 : ∀ x : N.Flow, ∑ k, A ⟨(), 0⟩ k * x k + b ⟨(), 0⟩ = x ⟨(), 0⟩ := by
      intro x; rw [hsum]; simp [A, b, f10]
    have hc1 : ∀ x : N.Flow, ∑ k, A ⟨(), 1⟩ k * x k + b ⟨(), 1⟩ = 1 := by
      intro x; rw [hsum]; simp [A, b, f10]
    have hmem : C N (fun x ip => ∑ k, A ip k * x k + b ip) := by
      refine ⟨A, b, fun i k => ?_, fun v => ?_, fun ip => ?_, fun x hx ip => ?_, rfl⟩
      · simp only [A]; split_ifs <;> tauto
      · rw [hsum, hsum, hsum]; simp [A, f10]
        nlinarith [mul_self_nonneg (v ⟨(), 0⟩)]
      · simp only [b]; split_ifs <;> norm_num
      · rcases ip with ⟨u, p⟩
        fin_cases p
        · exact (hc0 x).symm ▸ hx.1 ⟨(), 0⟩
        · exact (hc1 x).symm ▸ zero_le_one
    have htt : ∀ x : N.Flow, totalTravel (fun x ip => ∑ k, A ip k * x k + b ip) x =
        x ⟨(), 0⟩ * x ⟨(), 0⟩ + x ⟨(), 1⟩ := by
      intro x; unfold totalTravel; rw [hsum]; dsimp only; rw [hc0, hc1, one_mul]
    have hfe : ∀ x ∈ N.feasible, x ⟨(), 0⟩ + x ⟨(), 1⟩ = 1 := by
      intro x hx; have := hx.2 (); rw [Fin.sum_univ_two] at this; exact this
    have hnum : ENNReal.ofReal 1 ≤ ⨅ (x : N.Flow) (_ : N.IsWardrop
        (fun x ip => ∑ k, A ip k * x k + b ip) x),
        ENNReal.ofReal (totalTravel (fun x ip => ∑ k, A ip k * x k + b ip) x) := by
      refine le_iInf₂ fun x hx => ?_
      have hf := hfe x hx.1
      have h1 : x ⟨(), 1⟩ = 0 := by
        by_contra hne
        have hpos : 0 < x ⟨(), 1⟩ := lt_of_le_of_ne (hx.1.1 ⟨(), 1⟩) (Ne.symm hne)
        have := hx.2 () 1 0 hpos
        simp only [hc0, hc1] at this
        linarith
      rw [htt, h1]
      have h0 : x ⟨(), 0⟩ = 1 := by linarith
      rw [h0]; norm_num
    let xh : N.Flow := fun _ => 1 / 2
    have hxh : xh ∈ N.feasible := by
      refine ⟨fun _ => by norm_num [xh], fun i => ?_⟩
      rw [Fin.sum_univ_two]; norm_num [xh]
    have hden : (⨅ (x : N.Flow) (_ : x ∈ N.feasible),
        ENNReal.ofReal (totalTravel (fun x ip => ∑ k, A ip k * x k + b ip) x)) ≤
          ENNReal.ofReal (3 / 4) := by
      refine (iInf₂_le xh hxh).trans (le_of_eq ?_)
      rw [htt]; norm_num [xh]
    unfold priceOfStability
    refine le_iSup_of_le N (le_iSup_of_le _ (le_iSup_of_le hmem ?_))
    calc ENNReal.ofReal (4 / 3) = ENNReal.ofReal 1 / ENNReal.ofReal (3 / 4) := by
          rw [← ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
      _ ≤ _ := ENNReal.div_le_div hnum hden
  refine ⟨le_antisymm (hP.trans (hσ.trans hR)) hPoS,
    le_antisymm (hσ.trans hR) (hPoS.trans hP), le_antisymm hR (hPoS.trans (hP.trans hσ))⟩
