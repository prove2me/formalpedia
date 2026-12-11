-- Prove2me | solution 1 for Loeffen2008.Bridges.compactVerificationCandidate
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-11T00:01:15.584138+00:00
-- url     : https://prove2.me/submissions/6dc8dbd9-b607-4d78-be3e-81293584ce66

import Theorems.hex_2a.hex_50.Thm_Loeffen2008_Bridges_compactVerificationCutoff
import Theorems.hex_d6.hex_0e.Thm_Loeffen2008_Bridges_dividendGradientPaysWithdrawal
import Theorems.hex_03.hex_63.Thm_Loeffen2008_Bridges_bvGeneratorC1Stability
import Theorems.hex_0d.hex_bd.Thm_Loeffen2008_Bridges_compactNonnegativeC1Approx
import Theorems.hex_ca.hex_f3.Thm_Loeffen2008_Bridges_generatorDomainOfRegularity
import Mathlib
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Classical Topology
set_option autoImplicit false
universe u

theorem solution {Ω : Type u} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (q a b : ℝ) (hq : 0 ≤ q) (ha : 0 < a) (hab : a ≤ b)
    (v : ℝ → ℝ) (hv0 : 0 ≤ v 0) (hvnegative : ∀ t < 0, v t = 0)
    (hc : ContinuousOn v (Ici 0))
    (hreg : ContDiffOn ℝ 1 v (Ioi 0) ∧ (¬ X.BoundedVariation → ContDiffOn ℝ 2 v (Ioi 0)))
    (hSup : ∀ t > 0, (X.GeneratorIntegrable v t ∧ X.generator v t ≤ q*v t) ∧ 1 ≤ deriv v t)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ g : ℝ → ℝ, ContDiff ℝ 2 g ∧ HasCompactSupport g ∧ (∀ t, 0 ≤ g t) ∧
      ∀ y ∈ Icc a b, |g y-v y| ≤ ε ∧ 1-ε ≤ deriv g y ∧ X.generator g y ≤ q*g y+ε := by
  classical
  have hvd := hreg.1.differentiableOn (by norm_num)
  have hvn (t : ℝ) : 0 ≤ v t := by
    by_cases h : 0 ≤ t
    · have hG := Loeffen2008.Bridges.dividendGradientPaysWithdrawal v hc hvd (fun y hy => (hSup y hy).2) 0 t le_rfl h
      linarith
    · rw [hvnegative t (lt_of_not_ge h)]
  let n : ℕ∞ := if X.BoundedVariation then 1 else 2
  have h1n : (1:ℕ∞) ≤ n := by by_cases h : X.BoundedVariation <;> simp [n,h]
  have hvnreg : ContDiffOn ℝ n v (Ioi 0) := by
    by_cases h : X.BoundedVariation
    · simpa [n,h] using hreg.1
    · simpa [n,h] using hreg.2 h
  obtain ⟨f,hf,hfv,hf0,hfB,hEq⟩ := Loeffen2008.Bridges.compactVerificationCutoff v a b ha hab n hvnreg hvn
  have hfC : HasCompactSupport f := by
    apply HasCompactSupport.intro (K := Icc (a/4) (b+2)) isCompact_Icc
    intro t h
    by_cases H : t ≤ a/4
    · exact hf0 t H
    · exact hfB t (by by_contra! h'; exact h ⟨(lt_of_not_ge H).le,h'.le⟩)
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by exact_mod_cast h1n)
  have hf2 (h : ¬ X.BoundedVariation) : ContDiff ℝ 2 f := by
    simpa [n,h] using hf
  have hfNeg (t : ℝ) (ht : t < 0) : f t = 0 := hf0 t (ht.le.trans (by positivity))
  have hdom := Loeffen2008.Bridges.generatorDomainOfRegularity X f hfNeg hf.continuous.continuousOn
    ⟨hf1.contDiffOn,fun h => (hf2 h).contDiffOn⟩
  have hF (y : ℝ) (hy : y ∈ Icc a b) :
      f y = v y ∧ 1 ≤ deriv f y ∧ X.generator f y ≤ q*f y := by
    have H := hEq y hy
    have Hval := H.eq_of_nhds
    have Hd := H.deriv_eq
    have Hdd := H.iteratedDeriv_eq 2
    have hy0 := ha.trans_le hy.1
    obtain ⟨⟨hI,hGamma⟩,hprime⟩ := hSup y hy0
    have hInt : (∫ z in Iio (0:ℝ), SpectrallyNegativeLevy.generatorIntegrand f y z ∂X.ν) ≤
        (∫ z in Iio (0:ℝ), SpectrallyNegativeLevy.generatorIntegrand v y z ∂X.ν) := by
      apply integral_mono_ae (hdom y hy0) hI
      apply Eventually.of_forall
      intro z
      unfold SpectrallyNegativeLevy.generatorIntegrand
      rw [Hd,Hval]
      linarith [(hfv (y+z)).2]
    refine ⟨Hval,by simpa only [Hd] using hprime,?_⟩
    rw [Hval]
    apply le_trans ?_ hGamma
    unfold SpectrallyNegativeLevy.generator
    rw [Hd,Hdd]
    linarith
  by_cases hb : X.BoundedVariation
  · obtain ⟨K,hK,hs⟩ := Loeffen2008.Bridges.bvGeneratorC1Stability X hb
    let η := ε/(1+K+q)
    have hden : 0 < 1+K+q := by linarith
    have hη : 0 < η := div_pos hε hden
    have hηε : η ≤ ε := (div_le_iff₀ hden).2 (by nlinarith)
    have hηK : (K+q)*η ≤ ε := by
      dsimp [η]
      rw [← mul_div_assoc]
      exact (div_le_iff₀ hden).2 (by nlinarith)
    obtain ⟨g,hg,hgC,hgn,hag,had⟩ := Loeffen2008.Bridges.compactNonnegativeC1Approx f hf1 hfC (fun t => (hfv t).1) η hη
    refine ⟨g,hg.of_le (by simpa only [WithTop.coe_ofNat] using WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞) ≤ ⊤)),hgC,hgn,?_⟩
    intro y hy
    rcases hF y hy with ⟨hval,hder,hgen⟩
    have hclose := hag y
    have hDer := had y
    have hgG := (hs f g η hη.le hf1 (hg.of_le (by norm_num)) hag had y (hdom y (ha.trans_le hy.1))).2
    refine ⟨by rw [← hval]; exact hclose.trans hηε, by linarith [(abs_le.mp hDer).1],?_⟩
    have hK' := (abs_le.mp hgG).2
    have hC' := mul_le_mul_of_nonneg_left (abs_le.mp hclose).1 hq
    linarith
  · refine ⟨f,hf2 hb,hfC,fun t => (hfv t).1,?_⟩
    intro y hy
    rcases hF y hy with ⟨hval,hder,hgen⟩
    refine ⟨by rw [hval,sub_self,abs_zero]; exact hε.le,by linarith, by linarith⟩
