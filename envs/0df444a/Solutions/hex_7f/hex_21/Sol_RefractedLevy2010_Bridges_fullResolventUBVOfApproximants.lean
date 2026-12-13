-- Prove2me | solution 1 for RefractedLevy2010.Bridges.fullResolventUBVOfApproximants
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T10:48:33.748223+00:00
-- url     : https://prove2.me/submissions/df51da5c-7707-4458-9f5b-b0402e1e7eb7
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_1e.hex_d5.Thm_RefractedLevy2010_Bridges_completeRightFiltration
import Theorems.hex_7d.hex_f2.Thm_RefractedLevy2010_Bridges_fullResolventFromStrongApproximation
import Theorems.hex_d4.hex_2d.Thm_RefractedLevy2010_cor19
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
    : HasDensity P U q (fun _ => ⊤) (fullDensity W V δ b p r x) := by
  have Hex (n : ℕ) := RefractedLevy2010.scalePair (Xn n) δ (happrox.1 n).2 q hq.le
  choose Wn Vn pn rn hWn hVn hpn hrn hpos using Hex
  have hAe (n : ℕ) : ∀ᵐ y ∂volume, 0 ≤ fullDensity (Wn n) (Vn n) δ b (pn n) (rn n) x y := by
    obtain ⟨G, hG, Y, hincl, hNull, hY, hσ, hν, hψ, hd⟩ :=
      RefractedLevy2010.Bridges.completeRightFiltration (Xn n)
        (fun A hA => (𝓕.le 0) _ (hcomplete A hA))
    letI := hG
    have hBV : Y.BoundedVariation := by
      simpa only [SpectrallyNegativeLevy.BoundedVariation,hσ,hν] using (happrox.1 n).1
    have hStand : Standing Y δ := ⟨hδ.1, fun _ => hd.symm ▸ (happrox.1 n).2.2 (happrox.1 n).1⟩
    have hSn : IsSolution Y δ b x (Un n) :=
      ⟨fun t => ((hUn n).1 t).mono (hincl t) le_rfl, (hUn n).2.1,
        by rw [hY]; exact (hUn n).2.2⟩
    have hw : IsScaleFunction Y q (Wn n) := by
      simpa only [IsScaleFunction,hψ] using hWn n
    have hv : IsScale (fun θ => Y.ψ θ-δ*θ) q (Vn n) := by rw [hψ]; exact hVn n
    have hp' : IsRoot Y.ψ q (pn n) := by rw [hψ]; exact hpn n
    have hr' : IsRoot (fun θ => Y.ψ θ-δ*θ) q (rn n) := by rw [hψ]; exact hrn n
    exact (RefractedLevy2010.cor19 Y hNull δ hStand hBV b x (Un n) hSn
      q hq (Wn n) (Vn n) hw hv (pn n) (rn n) hp' hr').2.1
  have hconv := (RefractedLevy2010.lemma20 X hcomplete δ hδ hUBV 𝓕n Xn happrox
    b x Un hUn q hq W V hW hV p r hp hr Wn Vn pn rn hWn hVn hpn hrn).1
  have hn : ∀ᵐ y ∂volume, 0 ≤ fullDensity W V δ b p r x y := by
    filter_upwards [hconv, ae_all_iff.mpr hAe] with y hy hn
    exact ge_of_tendsto hy (Eventually.of_forall hn)
  exact RefractedLevy2010.Bridges.fullResolventFromStrongApproximation X hcomplete δ hδ hUBV
    𝓕n Xn happrox b x Un hUn U hU q hq W V hW hV p r hp hr hn
