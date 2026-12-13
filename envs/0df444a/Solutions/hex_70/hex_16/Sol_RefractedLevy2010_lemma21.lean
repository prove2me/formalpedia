-- Prove2me | solution 1 for RefractedLevy2010.lemma21
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T10:34:20.498061+00:00
-- url     : https://prove2.me/submissions/98438906-4c26-41a4-ad98-7d6fea6bcaa1
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_bc.hex_1c.Thm_RefractedLevy2010_scalePair
import Theorems.hex_1c.hex_9a.Thm_RefractedLevy2010_lemma20
import Theorems.hex_3e.hex_9e.Thm_RefractedLevy2010_Bridges_fullDensityMeasurable
import Theorems.hex_79.hex_94.Thm_RefractedLevy2010_Bridges_nonAtomicOccupationLimit
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open RefractedLevy2010
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (δ : ℝ) (hδ : Standing X δ)
    (hUBV : ¬ X.BoundedVariation)
    (𝓕n : ℕ → Filtration ℝ≥0 mΩ)
    (Xn : ∀ n, SpectrallyNegativeLevy P (𝓕n n))
    (happrox : StrongApprox X Xn δ)
    (b x : ℝ) (Un : ℕ → ℝ≥0 → Ω → ℝ)
    (hUn : ∀ n, IsSolution (Xn n) δ b x (Un n))
    (U : ℝ≥0 → Ω → ℝ) (hregular : Regular U)
    (hlimit : UniformOnCompacts P Un U) :
    ∀ a : ℝ, NoOccupationAtom P U a := by
  letI := X.isProbability
  obtain ⟨W,V,p,r,hW,hV,hp,hr,_⟩ := RefractedLevy2010.scalePair X δ hδ 1 zero_le_one
  have Hex (n : ℕ) := RefractedLevy2010.scalePair (Xn n) δ (happrox.1 n).2 1 zero_le_one
  choose Wn Vn pn rn hWn hVn hpn hrn hpos using Hex
  have hM (n : ℕ) : Measurable (fullDensity (Wn n) (Vn n) δ b (pn n) (rn n) x) :=
    RefractedLevy2010.Bridges.fullDensityMeasurable (Wn n) (Vn n) δ b (pn n) (rn n) x
      (hWn n).1 (hWn n).2.2.1 (hVn n).1 (hVn n).2.2.1
  obtain ⟨hD,hconv⟩ := RefractedLevy2010.lemma20 X hcomplete δ hδ hUBV 𝓕n Xn happrox
    b x Un hUn 1 zero_lt_one W V hW hV p r hp hr Wn Vn pn rn hWn hVn hpn hrn
  have hAe : AEMeasurable (fullDensity W V δ b p r x) volume :=
    aemeasurable_of_tendsto_metrizable_ae' (fun n => (hM n).aemeasurable) hD
  apply RefractedLevy2010.Bridges.nonAtomicOccupationLimit P U hregular Un
    (fun n => (hUn n).2.1) hlimit (fun y => ENNReal.ofReal (fullDensity W V δ b p r x y))
    hAe.ennreal_ofReal
  exact hconv
