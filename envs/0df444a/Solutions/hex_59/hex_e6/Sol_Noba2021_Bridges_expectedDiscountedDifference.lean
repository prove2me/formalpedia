-- Prove2me | solution 1 for Noba2021.Bridges.expectedDiscountedDifference
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T14:55:57.210231+00:00
-- url     : https://prove2.me/submissions/65704beb-efc9-4f4f-b0b0-50310029ab7b

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_36.hex_fc.Thm_Noba2021_Bridges_cashPathAdd
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (A B : ℝ≥0 → Ω → ℝ) (q : ℝ) (l u : Ω → ℝ)
    (hl : Integrable l P) (hu : Integrable u P)
    (hln : 0 ≤ᵐ[P] l) (hun : 0 ≤ᵐ[P] u)
    (hBm : AEMeasurable (fun ω => discountedIntegral q (fun t => B t ω)) P)
    (h : ∀ᵐ ω ∂P, Monotone (fun t => B t ω) ∧ 0 ≤ B 0 ω ∧
      (∀ t, ContinuousWithinAt (fun s => A s ω) (Ici t) t) ∧
      (∀ t, ContinuousWithinAt (fun s => B s ω) (Ici t) t) ∧
      Monotone (fun t => A t ω-B t ω) ∧ 0 ≤ A 0 ω-B 0 ω)
    (hbd : ∀ᵐ ω ∂P, ENNReal.ofReal (l ω) ≤ discountedIntegral q (fun t => A t ω-B t ω) ∧
      discountedIntegral q (fun t => A t ω-B t ω) ≤ ENNReal.ofReal (u ω))
    (hA : (∫⁻ ω, discountedIntegral q (fun t => A t ω) ∂P) < ⊤)
    (hB : (∫⁻ ω, discountedIntegral q (fun t => B t ω) ∂P) < ⊤) :
    let a := (∫⁻ ω, discountedIntegral q (fun t => A t ω) ∂P).toReal
    let b := (∫⁻ ω, discountedIntegral q (fun t => B t ω) ∂P).toReal
    (∫ ω, l ω ∂P) ≤ a-b ∧ a-b ≤ ∫ ω, u ω ∂P := by
  dsimp only
  let G (ω : Ω) := discountedIntegral q (fun t => B t ω)
  let H (ω : Ω) := discountedIntegral q (fun t => A t ω-B t ω)
  have heq : (fun ω => discountedIntegral q (fun t => A t ω)) =ᵐ[P] fun ω => G ω+H ω := by
    filter_upwards [h] with ω ho
    have hc (t : ℝ≥0) : ContinuousWithinAt (fun s => A s ω-B s ω) (Ici t) t :=
      (ho.2.2.1 t).sub (ho.2.2.2.1 t)
    have ht := Noba2021.Bridges.cashPathAdd (fun t => B t ω) (fun t => A t ω-B t ω)
      ho.1 ho.2.1 ho.2.2.2.1 ho.2.2.2.2.1 ho.2.2.2.2.2 hc q
    convert ht using 2 <;> ring
  have ha := lintegral_congr_ae heq
  rw [lintegral_add_left' hBm] at ha
  have hh : (∫⁻ ω, H ω ∂P) < ⊤ := by
    by_contra! htop
    rw [top_le_iff.mp htop,add_top] at ha
    exact hA.ne ha
  have hb₁ : (∫⁻ ω, ENNReal.ofReal (l ω) ∂P) ≤ ∫⁻ ω, H ω ∂P :=
    lintegral_mono_ae (hbd.mono fun _ hw => hw.1)
  have hb₂ : (∫⁻ ω, H ω ∂P) ≤ ∫⁻ ω, ENNReal.ofReal (u ω) ∂P :=
    lintegral_mono_ae (hbd.mono fun _ hw => hw.2)
  have hUfin : (∫⁻ ω, ENNReal.ofReal (u ω) ∂P) ≠ ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hu hun]
    exact ENNReal.ofReal_ne_top
  rw [ha,ENNReal.toReal_add hB.ne hh.ne]
  have hl' := ENNReal.toReal_mono hh.ne hb₁
  have hu' := ENNReal.toReal_mono hUfin hb₂
  rw [← ofReal_integral_eq_lintegral_ofReal hl hln,ENNReal.toReal_ofReal (integral_nonneg_of_ae hln)] at hl'
  rw [← ofReal_integral_eq_lintegral_ofReal hu hun,ENNReal.toReal_ofReal (integral_nonneg_of_ae hun)] at hu'
  change (∫ ω, l ω ∂P) ≤ (∫⁻ ω, G ω ∂P).toReal + (∫⁻ ω, H ω ∂P).toReal -
    (∫⁻ ω, G ω ∂P).toReal ∧
    (∫⁻ ω, G ω ∂P).toReal + (∫⁻ ω, H ω ∂P).toReal - (∫⁻ ω, G ω ∂P).toReal ≤ ∫ ω, u ω ∂P
  constructor <;> linarith
