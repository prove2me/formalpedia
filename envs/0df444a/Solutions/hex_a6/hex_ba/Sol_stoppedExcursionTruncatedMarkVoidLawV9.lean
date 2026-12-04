-- Prove2me | solution 1 for stoppedExcursionTruncatedMarkVoidLawV9
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T10:36:53.717103+00:00
-- url     : https://prove2.me/submissions/7e6477f0-a564-4d03-85df-8893c3a0d45e

import Definitions.hex_f8.hex_fd.Def_StrictTailRegeneration
import Definitions.hex_c2.hex_31.Def_SurvivalLaw
import Theorems.hex_9c.hex_ce.Thm_stoppedExcursionNormalizedAdjacentProductLawV9
import Theorems.hex_15.hex_57.Thm_stoppedExcursionNormalizedWindowConsistencyV8
import Theorems.hex_0d.hex_1e.Thm_consistentSimpleWindowVoidProbabilityV9
import Mathlib.MeasureTheory.Measure.Prod
open MeasureTheory Set Filter Function Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (life : Ω → WithTop NNReal) (term : Ω → Option ExcursionMarkV2)
    (config : Ω → Measure (NNReal × ExcursionMarkV2))
    (hLife : Measurable life) (hConfig : Measurable config)
    (q : ℝ) (hSurv : SurvivalLaw P life q)
    (hReg : StrictTailRegeneration P life term config)
    (hPoints : ∀ᵐ w ∂P, ∃ A : Set (NNReal × ExcursionMarkV2),
      A.Countable ∧ (∀ a ∈ A, 0 < a.1 ∧ (a.1 : WithTop NNReal) < life w ∧
        excursionLifetimeV2 a.2 ≠ ⊤) ∧
      (∀ a ∈ A, ∀ b ∈ A, a.1 = b.1 → a = b) ∧
      config w = Measure.sum (fun a : A => Measure.dirac a.val) ∧
      (∀ H δ : NNReal, (H : WithTop NNReal) < life w → 0 < δ →
        {a ∈ A | a.1 ≤ H ∧ (δ : WithTop NNReal) ≤ excursionLifetimeV2 a.2}.Finite))
    (B : Set ExcursionMarkV2) (hB : MeasurableSet B)
    (δ : NNReal) (hδ : 0 < δ)
    (hBd : ∀ b ∈ B, (δ : WithTop NNReal) ≤ excursionLifetimeV2 b) :
    let alive (t : NNReal) : Set Ω := {w | (t : WithTop NNReal) < life w}
    let Q (t : NNReal) := (P (alive t))⁻¹ • P.restrict (alive t)
    ∃ r : ℝ, 0 ≤ r ∧ ∀ t : NNReal,
      Q t {w | config w {a : NNReal × ExcursionMarkV2 | a.1 ≤ t ∧ a.2 ∈ B} = 0} =
        ENNReal.ofReal (Real.exp (-r * (t:ℝ))) := by
  dsimp only
  let E := NNReal × ExcursionMarkV2
  let alive (t : NNReal) : Set Ω := {w | (t : WithTop NNReal) < life w}
  let Q (t : NNReal) := (P (alive t))⁻¹ • P.restrict (alive t)
  have halive (t : NNReal) : MeasurableSet (alive t) := measurableSet_lt measurable_const hLife
  have hnt (t : NNReal) : P (alive t) ≠ ⊤ := measure_ne_top _ _
  have hnz (t : NNReal) : P (alive t) ≠ 0 :=
    (hSurv t).trans_ne (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hQ (t : NNReal) : IsProbabilityMeasure (Q t) := by
    constructor
    change (((P (alive t))⁻¹ • P.restrict (alive t)) : Measure Ω) Set.univ = 1
    rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter,ENNReal.inv_mul_cancel (hnz t) (hnt t)]
  have hFinite : ∀ᵐ w ∂Q 1, ∃ A : Set E, (∀ a ∈ A, 0 < a.1) ∧
      config w = Measure.sum (fun a : A => Measure.dirac a.val) ∧
      {a ∈ A | a.1 ≤ 1 ∧ a.2 ∈ B}.Finite := by
    have hh : ∀ᵐ w ∂(P.restrict (alive 1)), ∃ A : Set E, (∀ a ∈ A, 0 < a.1) ∧
        config w = Measure.sum (fun a : A => Measure.dirac a.val) ∧
        {a ∈ A | a.1 ≤ 1 ∧ a.2 ∈ B}.Finite := by
      apply (ae_restrict_iff' (halive 1)).mpr
      filter_upwards [hPoints] with w ⟨A,_,hPos,_,hM,hF⟩ hw
      refine ⟨A,fun a ha => (hPos a ha).1,hM,(hF 1 δ hw hδ).subset ?_⟩
      rintro a ⟨ha,h1,hb⟩
      exact ⟨ha,h1,hBd _ hb⟩
    apply ae_iff.mpr
    rw [show Q 1 = (P (alive 1))⁻¹ • P.restrict (alive 1) from rfl,Measure.smul_apply,smul_eq_mul,
      ae_iff.mp hh,mul_zero]
  obtain ⟨r,hr,hV⟩ := consistentSimpleWindowVoidProbabilityV9 Q hQ config hConfig B hB hFinite
    (fun s u => by
      simpa only [Q,Measure.map_smul] using
        stoppedExcursionNormalizedWindowConsistencyV8 P life term config hLife hConfig q hSurv hReg s u)
    (fun s u => stoppedExcursionNormalizedAdjacentProductLawV9 P life term config hLife hConfig
      q hSurv hReg s u)
  refine ⟨r,hr,fun t => ?_⟩
  have hh := hV t
  let R : Set E := {a | a.2 ∈ B}
  have hR : MeasurableSet R := measurable_snd hB
  change Q t {w | ((config w).restrict {a : E | a.1 ≤ t}) R = 0} = _ at hh
  have hE : {w | ((config w).restrict {a : E | a.1 ≤ t}) R = 0} =
      {w | config w {a : E | a.1 ≤ t ∧ a.2 ∈ B} = 0} := by
    ext w
    simp only [Set.mem_ofPred_eq,Measure.restrict_apply hR]
    have h : R ∩ {a : E | a.1 ≤ t} = {a : E | a.1 ≤ t ∧ a.2 ∈ B} := by
      ext a
      exact and_comm
    rw [h]
  rwa [hE] at hh
