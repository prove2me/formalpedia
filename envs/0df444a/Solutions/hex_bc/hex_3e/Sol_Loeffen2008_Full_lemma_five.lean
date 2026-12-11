-- Prove2me | solution 1 for Loeffen2008.Full.lemma_five
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T23:25:48.197572+00:00
-- url     : https://prove2.me/submissions/8ce2bc85-96a5-4781-b842-0893e95f3ab1

import Theorems.hex_e3.hex_8b.Thm_Loeffen2008_Full_lemma_four
import Theorems.hex_f7.hex_75.Thm_Loeffen2008_Full_proposition_one
import Theorems.hex_97.hex_b7.Thm_Loeffen2008_Bridges_scaleDerivativePositiveAndDivergent
import Theorems.hex_d9.hex_6f.Thm_Loeffen2008_Bridges_barrierHjbAtLastMinimum
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hreg : (ContDiffOn ℝ 1 W (Ioi 0) ∧
      (¬ X.BoundedVariation → ContDiffOn ℝ 2 W (Ioi 0)))) :
    let S : Set ℝ := {a | 0 ≤ a ∧ ∀ x : ℝ, 0 ≤ x → scaleDeriv W a ≤ scaleDeriv W x}
    let a := sSup S
    IsGreatest S a ∧
      ((∀ x : ℝ, a < x → X.GeneratorIntegrable (barrierValue W a) x ∧
        X.generator (barrierValue W a) x - q * barrierValue W a x ≤ 0) →
        (∀ x : ℝ, 0 ≤ x →
      IsAdmissible X x (barrierStrategy X x a) ∧
      dividendValue X q x (barrierStrategy X x a) = ENNReal.ofReal (barrierValue W a x) ∧
      valueFunction X q x = dividendValue X q x (barrierStrategy X x a))) := by
  have greatestScaleMinimizer : ∀ (W : ℝ → ℝ)
    (hC : ContinuousOn (deriv W) (Ioi 0))
    (hTail : ∃ R : ℝ, 1 ≤ R ∧ ∀ x > R, scaleDeriv W 1 < scaleDeriv W x),
  let S : Set ℝ := {a | 0 ≤ a ∧ ∀ x : ℝ, 0 ≤ x → scaleDeriv W a ≤ scaleDeriv W x}
  IsGreatest S (sSup S) := by
    intro W hC hTail
    dsimp only
    let f := scaleDeriv W
    let S : Set ℝ := {a | 0 ≤ a ∧ ∀ x : ℝ, 0 ≤ x → f a ≤ f x}
    have hpos : ContinuousOn f (Ioi 0) := by
      refine (continuous_coe_real_ereal.comp_continuousOn hC).congr ?_
      intro z hz
      simp [f,scaleDeriv,(mem_Ioi.mp hz).ne']
    have hlsc : LowerSemicontinuousOn f (Ici 0) := by
      intro x hx
      change 0 ≤ x at hx
      rcases eq_or_lt_of_le hx with h | h
      · subst x
        intro c hc
        have A : (Ici (0:ℝ)) = Ioi 0 ∪ {0} := by
          ext t
          simp only [mem_Ici,mem_union,mem_Ioi,mem_singleton_iff]
          constructor
          · intro ht
            exact (eq_or_lt_of_le ht).elim (fun h => Or.inr h.symm) Or.inl
          · rintro (ht|rfl)
            · exact ht.le
            · exact le_rfl
        rw [A,nhdsWithin_union,eventually_sup]
        refine ⟨?_,?_⟩
        · have hb : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), c < ((deriv W t : ℝ) : EReal) :=
            eventually_lt_of_lt_liminf (show c < derivZeroPlus W from by simpa [f,scaleDeriv] using hc)
          filter_upwards [hb,self_mem_nhdsWithin] with t ht ht0
          simpa [f,scaleDeriv,(mem_Ioi.mp ht0).ne'] using ht
        · simpa only [nhdsWithin_singleton,eventually_pure] using hc
      · exact ((hpos x h).continuousAt (Ioi_mem_nhds h)).lowerSemicontinuousAt.lowerSemicontinuousWithinAt (Ici 0)
    obtain ⟨R,hR,hlarge⟩ := hTail
    let K : Set ℝ := Icc 0 R
    have hK : IsCompact K := isCompact_Icc
    have h1K : (1:ℝ) ∈ K := ⟨zero_le_one,hR⟩
    have hKls : LowerSemicontinuousOn f K := hlsc.mono (fun _ hx => hx.1)
    obtain ⟨b,hb,hbmin⟩ := hKls.exists_isMinOn ⟨1,h1K⟩ hK
    have hbGlob : ∀ x : ℝ, 0 ≤ x → f b ≤ f x := by
      intro x hx
      by_cases h : x ≤ R
      · exact hbmin ⟨hx,h⟩
      · exact (hbmin h1K).trans (hlarge x (lt_of_not_ge h)).le
    have hSet : S = K ∩ f ⁻¹' Iic (f b) := by
      ext x
      constructor
      · intro hx
        have hxR : x ≤ R := by
          by_contra! h
          exact (hlarge x h).not_ge (hx.2 1 zero_le_one)
        exact ⟨⟨hx.1,hxR⟩,hx.2 b hb.1⟩
      · rintro ⟨hx,hv⟩
        exact ⟨hx.1,fun y hy => hv.trans (hbGlob y hy)⟩
    have hcomp : IsCompact S := hSet.symm ▸ hKls.isCompact_inter_preimage_Iic hK (f b)
    obtain ⟨g,hg⟩ := hcomp.exists_isGreatest ⟨b,⟨hb.1,hbGlob⟩⟩
    have hgs : sSup S = g := hg.csSup_eq
    change IsGreatest S (sSup S)
    rwa [hgs]
  dsimp only
  let S : Set ℝ := {a | 0 ≤ a ∧ ∀ x : ℝ, 0 ≤ x → scaleDeriv W a ≤ scaleDeriv W x}
  let a := sSup S
  let v : ℝ → ℝ := barrierValue W a
  have hC : ContinuousOn (deriv W) (Ioi 0) :=
    (hreg.1.deriv_of_isOpen (m := 0) isOpen_Ioi (by simp)).continuousOn
  have hGrowth := Loeffen2008.Bridges.scaleDerivativePositiveAndDivergent
    X hX hcomplete q hq W hW hreg.1
  have hTail : ∃ R : ℝ, 1 ≤ R ∧ ∀ x > R, scaleDeriv W 1 < scaleDeriv W x := by
    obtain ⟨R,hR⟩ := eventually_atTop.1 (hGrowth.2.1.eventually_gt_atTop (deriv W 1))
    refine ⟨max R 1,le_max_right _ _,?_⟩
    intro x hx
    have hx0 : 0 < x := zero_lt_one.trans ((le_max_right R 1).trans_lt hx)
    have h := hR x ((le_max_left R 1).trans hx.le)
    simpa [scaleDeriv, hx0.ne', EReal.coe_lt_coe_iff] using h
  have hGreatest : IsGreatest S a := greatestScaleMinimizer W hC hTail
  refine ⟨hGreatest,?_⟩
  intro hAbove
  have phen := Loeffen2008.Bridges.barrierHjbAtLastMinimum
    X hX hcomplete q hq W hW hreg hGreatest hAbove
  have hProp (x : ℝ) (hx : 0 ≤ x) :=
    Loeffen2008.Full.proposition_one X hX hcomplete q hq W hW hreg.1 a x hGreatest.1.1 hx
  have hvzero : ∀ x < 0, v x = 0 := by
    intro x hx
    simp [v,barrierValue,hx]
  have hV := Loeffen2008.Full.lemma_four X hX hcomplete q hq
    (fun x => barrierStrategy X x a) v
    (fun x hx => (hProp x hx).1)
    (fun x hx => ⟨phen.1 x hx,(hProp x hx).2⟩)
    hvzero phen.2.1 phen.2.2.1 phen.2.2.2.1 phen.2.2.2.2
  intro x hx
  exact ⟨(hProp x hx).1,(hProp x hx).2,(hV x).trans (hProp x hx).2.symm⟩
