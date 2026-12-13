-- Prove2me | solution 1 for RefractedLevy2010.Bridges.fullResolventFromStrongApproximation
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T10:50:43.471872+00:00
-- url     : https://prove2.me/submissions/c4b4a4a9-47a6-420f-b333-3ae12e9429b8
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_6c.hex_d5.Thm_RefractedLevy2010_lemma12
import Theorems.hex_1c.hex_9a.Thm_RefractedLevy2010_lemma20
import Theorems.hex_70.hex_16.Thm_RefractedLevy2010_lemma21
import Theorems.hex_82.hex_67.Thm_RefractedLevy2010_prop15
import Theorems.hex_bc.hex_1c.Thm_RefractedLevy2010_scalePair
import Theorems.hex_3e.hex_9e.Thm_RefractedLevy2010_Bridges_fullDensityMeasurable
import Theorems.hex_99.hex_d7.Thm_RefractedLevy2010_Bridges_intervalOccupationLimit
import Theorems.hex_77.hex_48.Thm_RefractedLevy2010_Bridges_occupationIntervalsDetermineDensity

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
    (δ : ℝ) (hδ : Standing X δ) (hUBV : ¬ X.BoundedVariation)
    (𝓕n : ℕ → Filtration ℝ≥0 mΩ)
    (Xn : ∀ n, SpectrallyNegativeLevy P (𝓕n n))
    (happrox : StrongApprox X Xn δ)
    (b x : ℝ) (Un : ℕ → ℝ≥0 → Ω → ℝ)
    (hUn : ∀ n, IsSolution (Xn n) δ b x (Un n))
    (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ b x U)
    (q : ℝ) (hq : 0 < q)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hV : IsScale (fun θ => X.ψ θ - δ*θ) q V)
    (p r : ℝ) (hp : IsRoot X.ψ q p)
    (hr : IsRoot (fun θ => X.ψ θ - δ*θ) q r)
    (hn : ∀ᵐ y ∂volume, 0 ≤ fullDensity W V δ b p r x y) :
    HasDensity P U q (fun _ => ⊤) (fullDensity W V δ b p r x) := by
  letI := X.isProbability
  obtain ⟨U', hreg, hlim⟩ := RefractedLevy2010.lemma12 X hcomplete δ hδ 𝓕n Xn happrox b x Un hUn
  have ha := RefractedLevy2010.lemma21 X hcomplete δ hδ hUBV 𝓕n Xn happrox b x Un hUn U' hreg hlim
  have hsame := (RefractedLevy2010.prop15 X hcomplete δ hδ 𝓕n Xn happrox b x Un hUn
    U' hreg hlim (ha b)).2 U hU
  have hUlim : UniformOnCompacts P Un U := by
    intro T
    filter_upwards [hlim T,hsame] with ω hω hs
    intro ε hε
    obtain ⟨N,hN⟩ := hω ε hε
    exact ⟨N,fun n hn t ht => hs t ▸ hN n hn t ht⟩
  have hUa (a : ℝ) : NoOccupationAtom P U a := by
    filter_upwards [ha a] with t ht
    calc
      P {w | U t.toNNReal w = a} = P {w | U' t.toNNReal w = a} :=
        measure_congr (hsame.mono fun ω hw => by
          change (U t.toNNReal ω = a) = (U' t.toNNReal ω = a)
          rw [hw t.toNNReal])
      _ = 0 := ht
  have Hex (n : ℕ) := RefractedLevy2010.scalePair (Xn n) δ (happrox.1 n).2 q hq.le
  choose Wn Vn pn rn hWn hVn hpn hrn hpos using Hex
  have hConv := (RefractedLevy2010.lemma20 X hcomplete δ hδ hUBV 𝓕n Xn happrox b x Un hUn
    q hq W V hW hV p r hp hr Wn Vn pn rn hWn hVn hpn hrn).2
  refine RefractedLevy2010.Bridges.occupationIntervalsDetermineDensity P U hU.2.1 q hq _
    (RefractedLevy2010.Bridges.fullDensityMeasurable W V δ b p r x
      hW.1 hW.2.2.1 hV.1 hV.2.2.1) hn ?_
  intro l u hlu
  exact tendsto_nhds_unique
    (RefractedLevy2010.Bridges.intervalOccupationLimit P U hU.2.1 Un
      (fun n => (hUn n).2.1) hUlim q l u hq (hUa l) (hUa u)) (hConv l u hlu)
