-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Inter_DiagonalFibreFubini_linProd_top_04e132d6f66c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:37:12.588313+00:00
-- url     : https://prove2.me/submissions/8ec0c528-ab59-4f84-b948-740bc6a88c5a

import Mathlib
import Definitions.hex_b1.hex_6d.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StWWFibrePoly
import Definitions.hex_0a.hex_2c.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PDiagFibreMoment
import Definitions.hex_e2.hex_23.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PDiagFibreFubini
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MeasureTheory MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I4
noncomputable section
open GroundTheory.Heights₂.Heights.Inter.DiagonalFibreFubini
variable {K : Type*} [Fintype K] {ι : K → Type*} [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.Inter.DiagonalFibreFubini
theorem _root_.solution (k : ℕ) (hk : 1 ≤ k) : wwLinProd k topCoef = X 0 * X 1 ^ (2 * k - 1) := by
  obtain ⟨r, hr⟩ : ∃ r, 2 * k = 1 + r := ⟨2 * k - 1, by omega⟩
  rw [wwLinProd, hr, Finset.prod_range_add, show 1 + r - 1 = r by omega]
  have h1 : ∏ x ∈ Finset.range 1, (C (topCoef x 0) * X 0 + C (topCoef x 1) * X 1 : MvPolynomial (Fin 2) ℝ) = X 0 := by
    simp [topCoef]
  have h2 : ∏ x ∈ Finset.range r, (C (topCoef (1 + x) 0) * X 0 + C (topCoef (1 + x) 1) * X 1 : MvPolynomial (Fin 2) ℝ) =
      X 1 ^ r := by
    rw [← Finset.card_range r, ← Finset.prod_const]
    refine Finset.prod_congr (by rw [Finset.card_range]) fun x _ => ?_
    simp [topCoef]
  rw [h1, h2]
end GroundTheory.Heights₂.Heights.Inter.DiagonalFibreFubini
