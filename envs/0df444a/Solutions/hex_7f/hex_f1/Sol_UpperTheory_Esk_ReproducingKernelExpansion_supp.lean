-- Prove2me | solution 1 for UpperTheory.Esk.ReproducingKernelExpansion.supp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T09:37:12.128954+00:00
-- url     : https://prove2.me/submissions/633cc9a1-a9b6-4c2e-999d-bb6ad4f55ed4

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_bd.hex_14.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_E5OfReproducingFormula
import Theorems.hex_f5.hex_cc.Thm_UpperTheory_Esk_ReproducingKernelExpansion_rep_eq
import Theorems.hex_b0.hex_b8.Thm_UpperTheory_Esk_ReproducingKernelExpansion_ee_mul
import Theorems.hex_b7.hex_f3.Thm_UpperTheory_Esk_ReproducingKernelExpansion_ee_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk UpperTheory.Esk.ReproducingKernelExpansion
open UpperTheory.Esk
variable {F I Gf : Type} [Field F] [Group Gf] (D : Dat F I Gf)
variable [Fintype I]
open Classical
namespace UpperTheory.Esk.ReproducingKernelExpansion
theorem _root_.solution (k : I → ℕ) (f : X I × Gf → ℂ) (hf : D.IsForm k f) (z : X I) (x : Gf) (y : D.Y) :
    D.ee ((D.rep y.1)⁻¹ * x) * (qq k z y.2 * f (y.2, D.rep y.1)) =
      if y.1 = ((x : Gf) : Gf ⧸ D.H) then qq k z y.2 * f (y.2, x) else 0 := by
  split_ifs with hy
  · obtain ⟨h, hh⟩ := rep_eq D y.1 x hy.symm
    have he := ee_mul D h 1
    rw [ee_one, mul_one] at he
    have key : (x * (h : Gf))⁻¹ * x = (h : Gf)⁻¹ := by group
    rw [hh, show f (y.2, x * (h : Gf)) = (D.χ h : ℂ) * f (y.2, x) from hf.lev _ _ _, key]
    calc _ = (D.ee ((h : Gf)⁻¹) * (D.χ h : ℂ)) * (qq k z y.2 * f (y.2, x)) := by ring
      _ = _ := by rw [he, one_mul]
  · have hn : (D.rep y.1)⁻¹ * x ∉ D.H := by
      intro hm
      apply hy
      have h1 : ((D.rep y.1 : Gf) : Gf ⧸ D.H) = y.1 := QuotientGroup.out_eq' _
      exact h1.symm.trans (QuotientGroup.eq.2 hm)
    have h0 : D.ee ((D.rep y.1)⁻¹ * x) = 0 := by
      unfold Dat.ee
      rw [dif_neg hn]
    rw [h0, zero_mul]
end UpperTheory.Esk.ReproducingKernelExpansion
