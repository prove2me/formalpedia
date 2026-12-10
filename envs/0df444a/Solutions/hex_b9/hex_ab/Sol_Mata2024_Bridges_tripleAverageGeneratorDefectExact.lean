-- Prove2me | solution 1 for Mata2024.Bridges.tripleAverageGeneratorDefectExact
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T19:11:41.451697+00:00
-- url     : https://prove2.me/submissions/427df838-1461-459f-8a5f-82ba1c37983a

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_3f.hex_7c.Thm_Noba2021_Bridges_positiveAverageRetainsClass
import Theorems.hex_64.hex_87.Thm_Noba2021_Bridges_positiveAverageGeneratorExact
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Noba2021.Model P F)
    (w d e : ℝ→ℝ) (q β ε x : ℝ) (hβ : 0<β) (hε : 0<ε) (hx : 0≤x)
    (hBig : IntegrableOn (fun z : ℝ => |z|) {z : ℝ | 1≤|z|} M.ν)
    (h₁ : Noba2021.Cline1 w d) (h₂ : ¬ Noba2021.BV M → Noba2021.Cline2 w d e)
    (hs : Noba2021.Slopes w β) (hwL : LipschitzWith ⟨β,hβ.le⟩ w) :
    let A (f : ℝ → ℝ) (y : ℝ) := (∫ s in ε..2*ε, f (y+s))/ε
    let G := A (A (A w))
    let H (y : ℝ) := generator M w d e y-q*w y
    Noba2021.generator M G (deriv G) (iteratedDeriv 2 G) x-q*G x = A (A (A H)) x := by
  dsimp only
  let A (f : ℝ → ℝ) (y : ℝ) := (∫ s in ε..2*ε, f (y+s))/ε
  let L : ℝ≥0 := ⟨β,hβ.le⟩
  let V := A w
  let U := A V
  let G := A U
  obtain ⟨hV,hVS,hVL,_,_⟩ := Noba2021.Bridges.positiveAverageRetainsClass w β ε hβ hε hs
  obtain ⟨hU,hUS,hUL,_,_⟩ := Noba2021.Bridges.positiveAverageRetainsClass V β ε hβ hε hVS
  let H (y : ℝ) := generator M w d e y-q*w y
  have hVh := Noba2021.Bridges.positiveAverageGeneratorExact M hBig w d e h₁ h₂ L hwL q ε hε
  have hUh := Noba2021.Bridges.positiveAverageGeneratorExact M hBig V (deriv V) (deriv (deriv V))
    hV.1 (fun _ => hV) L hVL q ε hε
  have hGh := Noba2021.Bridges.positiveAverageGeneratorExact M hBig U (deriv U) (deriv (deriv U))
    hU.1 (fun _ => hU) L hUL q ε hε
  let J (f : ℝ → ℝ) (y : ℝ) := generator M f (deriv f) (deriv (deriv f)) y-q*f y
  have lt0 : 0≤x := hx
  have h1 (y : ℝ) (hy : 0≤y) : J V y=A H y := (hVh y hy).2
  have h2 (y : ℝ) (hy : 0≤y) : J U y=A (J V) y := (hUh y hy).2
  have h3 : J G x=A (J U) x := (hGh x lt0).2
  have hAcong (f g : ℝ → ℝ) (y : ℝ) (hy : 0≤y) (h : ∀ z≥0, f z=g z) : A f y=A g y := by
    unfold A
    congr 1
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le (by linarith : ε≤2*ε)] at hs
    exact h _ (by linarith [hs.1])
  have heq : J G x=A (A (A H)) x := by
    rw [h3,hAcong (J U) (A (J V)) x lt0 h2]
    apply hAcong _ _ x lt0
    intro y hy
    exact hAcong _ _ y hy h1
  have hd : iteratedDeriv 2 G=deriv (deriv G) := by
    rw [show (2:ℕ)=1+1 by rfl,iteratedDeriv_succ,iteratedDeriv_one]
  rw [hd]
  exact heq
