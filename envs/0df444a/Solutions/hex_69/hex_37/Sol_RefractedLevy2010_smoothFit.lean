-- Prove2me | solution 1 for RefractedLevy2010.smoothFit
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T10:42:41.286154+00:00
-- url     : https://prove2.me/submissions/61cb5489-6f3a-4738-834c-b127e0a7d65d
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_f6.hex_6f.Thm_RefractedLevy2010_Bridges_scalePairRootDomains
import Theorems.hex_4a.hex_f4.Thm_RefractedLevy2010_Bridges_positiveDiscountScaleUnbounded
import Theorems.hex_37.hex_29.Thm_RefractedLevy2010_Bridges_weightedDerivativeTailPositive
import Theorems.hex_76.hex_7c.Thm_RefractedLevy2010_Bridges_shiftedScaleOrigin
import Theorems.hex_c8.hex_f4.Thm_RefractedLevy2010_Bridges_dividendKink
import Theorems.hex_a0.hex_1f.Thm_AvramDividend_Classical_chat07_scale_weighted_deriv_integrable_positive_halfline
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open RefractedLevy2010
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

open Kyprianou.Ch08
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (δ : ℝ) (hδ : Standing X δ)
    (q : ℝ) (hq : 0 < q)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hV : IsScale (fun θ => X.ψ θ - δ*θ) q V)
    (r : ℝ) (hr : IsRoot (fun θ => X.ψ θ - δ*θ) q r)
    (b : ℝ) (hb : 0 < b)
    (hWreg : ContDiffOn ℝ 1 W (Ioi 0))
    (hVreg : ContDiffOn ℝ 1 V (Ioi 0)) :
    DifferentiableAt ℝ (dividendFormula W V q δ b r) b ↔
      ¬ X.BoundedVariation ∨ r * Real.exp (r*b) * tailLaplace (deriv W) r b = deriv W b := by
  let ψ' : ℝ → ℝ := fun θ => X.ψ θ - δ*θ
  let p := Phi X.ψ q
  obtain ⟨hd,hd',horder⟩ := RefractedLevy2010.Bridges.scalePairRootDomains X δ q hδ hq.le
  have hrEq : r = Phi ψ' q := le_antisymm (hd'.1.2.2 _ hr.1) (hr.2 hd'.1.2.1)
  obtain ⟨hp,hpr⟩ := horder hq
  rw [← hrEq] at hpr
  have hrpos : 0 < r := hp.trans hpr
  have hrψ : q < X.ψ r := (hd.2 r hrpos.le).mp hpr
  obtain ⟨x,hx,hWx⟩ := RefractedLevy2010.Bridges.positiveDiscountScaleUnbounded X p q b
    hp hb.le hd.1.2.1.2 (fun θ hθ => (hd.2 θ (hp.trans hθ).le).mp hθ) W hW
  have hI := (chat07_scale_weighted_deriv_integrable_positive_halfline X q W hW r hrpos.le hrψ).mono_set
    (fun y hy => mem_Ioi.mpr (hb.le.trans_lt (mem_Ioi.mp hy)))
  have hTail : 0 < tailLaplace (deriv W) r b :=
    RefractedLevy2010.Bridges.weightedDerivativeTailPositive W r b hb hrpos.le hWreg
      (hW.2.2.2.1.mono Ioi_subset_Ici_self) ⟨x,hx,hWx⟩
      (by simpa only [neg_mul] using hI)
  have hD := mul_pos (mul_pos hrpos (Real.exp_pos (r*b))) hTail
  rw [RefractedLevy2010.Bridges.dividendKink W V q δ b r hq.ne' hδ.1.ne' hb
    hV.1 hV.2.2.1 hWreg hD.ne',
    RefractedLevy2010.Bridges.shiftedScaleOrigin X δ q hδ hq.le V hV]
