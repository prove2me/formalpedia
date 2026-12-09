-- Prove2me | solution 1 for Noba2021.Bridges.stoppedExpectationEarlyError
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T17:37:17.044045+00:00
-- url     : https://prove2.me/submissions/e389d029-ca38-433c-8134-15c3c624b5dc

import Theorems.hex_ce.hex_87.Thm_Noba2021_Bridges_discountedStoppedPayoffPointwise
import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (A : Set Ω) (hA : MeasurableSet A)
    (Z V s K : Ω → ℝ) (t q x : ℝ) (ht : 0 ≤ t) (hq : 0 ≤ q)
    (w : ℝ → ℝ) (L : ℝ≥0) (hw : LipschitzWith L w)
    (hActive : ∀ᵐ ω ∂P.restrict A, 0 ≤ s ω ∧ s ω ≤ t ∧ |w (x+V ω)|≤|K ω|)
    (hInactive : ∀ᵐ ω ∂P.restrict Aᶜ, s ω=t ∧ V ω=Z ω)
    (hStop : Integrable (fun ω => Real.exp (-q*s ω)*w (x+V ω)) P)
    (hFree : Integrable (fun ω => Real.exp (-q*t)*w (x+Z ω)) P)
    (hIncr : IntegrableOn (fun ω => |Z ω-V ω|) A P) (hK : Integrable K P) :
    |(∫ ω, Real.exp (-q*t)*w (x+Z ω) ∂P)-(∫ ω, Real.exp (-q*s ω)*w (x+V ω) ∂P)| ≤
      (L:ℝ)*(∫ ω in A, |Z ω-V ω| ∂P)+(q*t)*(∫ ω in A, |K ω| ∂P) := by
  let f (ω : Ω) := Real.exp (-q*t)*w (x+Z ω)-Real.exp (-q*s ω)*w (x+V ω)
  let g (ω : Ω) := (L:ℝ)*|Z ω-V ω|+(q*t)*|K ω|
  have hI : Integrable f P := hFree.sub hStop
  have he : (∫ ω, f ω ∂P)=∫ ω in A, f ω ∂P := by
    have H := integral_add_compl hA hI
    have hZ : (∫ ω in Aᶜ, f ω ∂P)=0 := by
      rw [← integral_zero (μ:=P.restrict Aᶜ) (G:=ℝ)]
      apply integral_congr_ae
      filter_upwards [hInactive] with ω ⟨hs,hV⟩
      simp [f,hs,hV]
    simpa only [hZ,add_zero] using H.symm
  have hG : IntegrableOn g A P := (hIncr.const_mul (L:ℝ)).add (hK.abs.restrict.const_mul (q*t))
  have hAE : ∀ᵐ ω ∂P.restrict A, ‖f ω‖ ≤ g ω := by
    filter_upwards [hActive] with ω ⟨hs,hst,hb⟩
    rw [Real.norm_eq_abs]
    exact (Noba2021.Bridges.discountedStoppedPayoffPointwise w L hw q (s ω) t x (V ω) (Z ω) hq hs hst).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left hb (mul_nonneg hq ht)) _)
  have H := norm_integral_le_of_norm_le (f:=f) hG hAE
  rw [Real.norm_eq_abs] at H
  have hg : (∫ ω in A, g ω ∂P)=(L:ℝ)*(∫ ω in A, |Z ω-V ω| ∂P)+(q*t)*(∫ ω in A, |K ω| ∂P) := by
    unfold g
    rw [integral_add (hIncr.const_mul (L:ℝ)) (hK.abs.restrict.const_mul (q*t)),integral_const_mul,integral_const_mul]
  rw [← integral_sub hFree hStop]
  change |(∫ ω, f ω ∂P)|≤_
  rwa [he,← hg]
