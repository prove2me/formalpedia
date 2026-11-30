-- Prove2me | solution 1 for SpatialHalfspace.FullLabels.theorem_1_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T02:27:11.417984+00:00
-- url     : https://prove2.me/submissions/bbcf2638-f385-4557-8ba0-6ef1b7c6c9e7

import Theorems.hex_55.hex_74.Thm_SpatialHalfspace_FullLabels_improper_lower_bound
import Theorems.hex_5a.hex_57.Thm_SpatialHalfspace_FullLabels_theorem_5_1

open MeasureTheory ProbabilityTheory UnderstandingML
open scoped ENNReal InnerProductSpace

namespace MainAux
open SpatialHalfspace.FullLabels

lemma learner_false {p D : ℕ} {S : Substrate p (Term D)} {Inp : Type} [MeasurableSpace Inp]
    {Pr : Protocol S Inp (Vec D → Bool)} (h : Pr.IsLearner true) : Pr.IsLearner false :=
  ⟨h.measurableTranscripts, h.measurable_output, fun h => by simp at h⟩

lemma q_ge (D : ℕ) (hD : 2 ≤ D) : (D : ℝ) / 4 ≤ ((D / 2 : ℕ) : ℝ) := by
  have h1 : (D : ℝ) ≤ 2 * ((D / 2 : ℕ) : ℝ) + 1 := by
    have : D ≤ 2 * (D / 2) + 1 := by omega
    exact_mod_cast this
  have h2 : (2 : ℝ) ≤ D := by exact_mod_cast hD
  linarith

lemma pow_bound (p D : ℕ) (hp : 1 ≤ p) (hD : 2 ≤ D) :
    1 / 1600 * (D : ℝ) ^ (1 + 1 / (p : ℝ)) ≤ 1 / 100 * ((D / 2 : ℕ) : ℝ) ^ (1 + 1 / (p : ℝ)) := by
  have hq := q_ge D hD
  have hD0 : (0 : ℝ) ≤ D / 4 := by positivity
  have he : (0 : ℝ) ≤ 1 + 1 / (p : ℝ) := by positivity
  have he2 : 1 + 1 / (p : ℝ) ≤ 2 := by
    have : (1 : ℝ) ≤ p := by exact_mod_cast hp
    have : 1 / (p : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact this
    linarith
  have hmono : ((D : ℝ) / 4) ^ (1 + 1 / (p : ℝ)) ≤ ((D / 2 : ℕ) : ℝ) ^ (1 + 1 / (p : ℝ)) :=
    Real.rpow_le_rpow hD0 hq he
  have hsplit : ((D : ℝ) / 4) ^ (1 + 1 / (p : ℝ)) =
      (D : ℝ) ^ (1 + 1 / (p : ℝ)) / (4 : ℝ) ^ (1 + 1 / (p : ℝ)) :=
    Real.div_rpow (by positivity) (by norm_num) _
  have h4 : (4 : ℝ) ^ (1 + 1 / (p : ℝ)) ≤ 16 := by
    calc (4 : ℝ) ^ (1 + 1 / (p : ℝ)) ≤ (4 : ℝ) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) he2
      _ = 16 := by norm_num
  have h4pos : 0 < (4 : ℝ) ^ (1 + 1 / (p : ℝ)) := by positivity
  have hDp : 0 ≤ (D : ℝ) ^ (1 + 1 / (p : ℝ)) := by positivity
  have : (D : ℝ) ^ (1 + 1 / (p : ℝ)) / 16 ≤ ((D / 2 : ℕ) : ℝ) ^ (1 + 1 / (p : ℝ)) := by
    calc (D : ℝ) ^ (1 + 1 / (p : ℝ)) / 16 ≤ (D : ℝ) ^ (1 + 1 / (p : ℝ)) / (4 : ℝ) ^ (1 + 1 / (p : ℝ)) :=
          div_le_div_of_nonneg_left hDp h4pos h4
      _ ≤ _ := hsplit ▸ hmono
  nlinarith

end MainAux

open SpatialHalfspace.FullLabels MainAux in
theorem solution : ∃ Csamp : ℝ, 0 < Csamp ∧
    ∀ p : ℕ, 1 ≤ p → ∀ ε : ℝ, 0 < ε → ε ≤ epsStar →
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ D₀ : ℕ, 2 ≤ D₀ ∧
        ∀ D : ℕ, D₀ ≤ D → ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 3 →
          ENNReal.ofReal (c * (D : ℝ) ^ (1 + 1 / (p : ℝ))) ≤
              OptBM p (SampleInp D) sampleModel true (env (muD D)) ε δ ∧
            OptBM p (SampleInp D) sampleModel true (env (muD D)) ε δ ≤
              ENNReal.ofReal (C * (D : ℝ) ^ (1 + 1 / (p : ℝ))) ∧
            ENNReal.ofReal (c * (D : ℝ) ^ (1 + 1 / (p : ℝ))) ≤
              OptBM p (SampleInp D) sampleModel false (env (muD D)) ε δ ∧
            OptBM p (SampleInp D) sampleModel false (env (muD D)) ε δ ≤
              ENNReal.ofReal (C * (D : ℝ) ^ (1 + 1 / (p : ℝ))) ∧
            ENNReal.ofReal (c * (D : ℝ) ^ (1 + 1 / (p : ℝ))) ≤
              OptBM p (KernelInp D) kernelModel true (env (muD D)) ε δ ∧
            ENNReal.ofReal (c * (D : ℝ) ^ (1 + 1 / (p : ℝ))) ≤
              OptBM p (KernelInp D) kernelModel false (env (muD D)) ε δ ∧
            ∃ (S : Substrate p (Term D)) (Pr : Protocol S (SampleInp D) (Vec D → Bool)),
              Pr.IsLearner true ∧ Pr.Achieves sampleModel (env (muD D)) ε (1 - δ) ∧
              Pr.worstBM sampleModel (env (muD D)) ≤
                ENNReal.ofReal (C * (D : ℝ) ^ (1 + 1 / (p : ℝ))) ∧
              Pr.UsesSamples ⌊Csamp * Real.log ((D : ℝ) / δ) / ε ^ 2⌋₊ := by
  obtain ⟨Csamp, hCs, hup⟩ := theorem_5_1
  refine ⟨Csamp, hCs, fun p hp ε hε0 hε => ?_⟩
  obtain ⟨Cp, hCp, hup⟩ := hup p hp
  have hεs : epsStar = 1 / 512 := by unfold epsStar alpha; norm_num
  have hε4 : ε < 1 / 4 := by rw [hεs] at hε; linarith
  have hlog : 0 ≤ Real.log (1 / ε) := by
    apply Real.log_nonneg; rw [le_div_iff₀ hε0]; linarith
  refine ⟨1 / 1600, Cp * (1 + Real.log (1 / ε)), by norm_num, by positivity,
    2 * (2 ^ (p + 1) + 30) + 2, by omega, fun D hD δ hδ0 hδ => ?_⟩
  have hpow : 2 ^ (p + 1) = 2 * 2 ^ p := by ring
  have hpos : 1 ≤ 2 ^ p := Nat.one_le_two_pow
  have hD2 : 2 ≤ D := by omega
  have hq1 : (2 : ℝ) ^ (p + 1) ≤ ((D / 2 : ℕ) : ℝ) := by
    have : 2 ^ (p + 1) ≤ D / 2 := by omega
    exact_mod_cast this
  have hq2 : (30 : ℝ) ≤ ((D / 2 : ℕ) : ℝ) := by
    have : 30 ≤ D / 2 := by omega
    exact_mod_cast this
  have hlowS : ∀ (S : Substrate p (Term D)) (Pr : Protocol S (SampleInp D) (Vec D → Bool)),
      Pr.IsLearner false → Pr.Achieves sampleModel (env (muD D)) ε (1 - δ) →
      ENNReal.ofReal (1 / 1600 * (D : ℝ) ^ (1 + 1 / (p : ℝ))) ≤ Pr.worstBM sampleModel (env (muD D)) :=
    fun S Pr hL hA => le_trans (ENNReal.ofReal_le_ofReal (pow_bound p D hp hD2))
      ((improper_lower_bound p hp D hq1 hq2 ε hε0 hε δ hδ S).1 Pr hL hA)
  have hlowK : ∀ (S : Substrate p (Term D)) (Pr : Protocol S (KernelInp D) (Vec D → Bool)),
      Pr.IsLearner false → Pr.Achieves kernelModel (env (muD D)) ε (1 - δ) →
      ENNReal.ofReal (1 / 1600 * (D : ℝ) ^ (1 + 1 / (p : ℝ))) ≤ Pr.worstBM kernelModel (env (muD D)) :=
    fun S Pr hL hA => le_trans (ENNReal.ofReal_le_ofReal (pow_bound p D hp hD2))
      ((improper_lower_bound p hp D hq1 hq2 ε hε0 hε δ hδ S).2 Pr hL hA)
  obtain ⟨S, Pr, hL, hA, hBM, hU⟩ := hup D hD2 ε δ hε0 hε4 hδ0 (by linarith)
  have hW : Pr.worstBM sampleModel (env (muD D)) ≤
      ENNReal.ofReal (Cp * (1 + Real.log (1 / ε)) * (D : ℝ) ^ (1 + 1 / (p : ℝ))) := by
    unfold Protocol.worstBM
    refine iSup₂_le fun Pt hPt => ?_
    refine le_trans (hBM Pt hPt) (le_of_eq ?_)
    congr 1; ring
  have hopt : ∀ proper : Bool, OptBM p (SampleInp D) sampleModel proper (env (muD D)) ε δ ≤
      ENNReal.ofReal (Cp * (1 + Real.log (1 / ε)) * (D : ℝ) ^ (1 + 1 / (p : ℝ))) := by
    intro proper
    unfold OptBM
    refine le_trans (iInf_le _ S) (le_trans (iInf_le _ Pr) ?_)
    have hL' : Pr.IsLearner proper := by
      cases proper
      · exact learner_false hL
      · exact hL
    exact le_trans (iInf_le _ hL') (le_trans (iInf_le _ hA) hW)
  refine ⟨?_, hopt true, ?_, hopt false, ?_, ?_, S, Pr, hL, hA, hW, hU⟩
  · unfold OptBM
    exact le_iInf fun S => le_iInf fun Pr => le_iInf fun hL => le_iInf fun hA =>
      hlowS S Pr (learner_false hL) hA
  · unfold OptBM
    exact le_iInf fun S => le_iInf fun Pr => le_iInf fun hL => le_iInf fun hA =>
      hlowS S Pr hL hA
  · unfold OptBM
    exact le_iInf fun S => le_iInf fun Pr => le_iInf fun hL => le_iInf fun hA =>
      hlowK S Pr (learner_false hL) hA
  · unfold OptBM
    exact le_iInf fun S => le_iInf fun Pr => le_iInf fun hL => le_iInf fun hA =>
      hlowK S Pr hL hA
