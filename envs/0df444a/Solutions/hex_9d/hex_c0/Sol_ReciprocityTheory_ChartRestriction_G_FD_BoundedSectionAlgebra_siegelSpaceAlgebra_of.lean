-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.FD.BoundedSectionAlgebra.siegelSpaceAlgebra_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T21:30:45.254006+00:00
-- url     : https://prove2.me/submissions/e1f34575-93b4-4394-8a04-d4f381b41a9b

import Definitions.hex_03.hex_a8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_ModerateCoefficientPositivity
import Definitions.hex_73.hex_93.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_TransvectionPeriodicity
import Definitions.hex_7d.hex_a5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_BoundedSectionAlgebra
import Theorems.hex_a2.hex_f7.Thm_ReciprocityTheory_ChartRestriction_G_FD_BoundedSectionAlgebra_fj_add
import Theorems.hex_f6.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_BoundedSectionAlgebra_fj_smul
import Theorems.hex_5e.hex_63.Thm_ReciprocityTheory_ChartRestriction_G_FD_BoundedSectionAlgebra_fj_zero
import Theorems.hex_f5.hex_ef.Thm_ReciprocityTheory_ChartRestriction_G_FD_BoundedSectionAlgebra_bdd_zero
import Theorems.hex_d4.hex_dc.Thm_ReciprocityTheory_ChartRestriction_G_FD_BoundedSectionAlgebra_bdd_add
import Theorems.hex_25.hex_cc.Thm_ReciprocityTheory_ChartRestriction_G_FD_BoundedSectionAlgebra_bdd_smul
import Theorems.hex_3c.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_FD_BoundedSectionAlgebra_bdd_mul
import Theorems.hex_9c.hex_b1.Thm_ReciprocityTheory_ChartRestriction_G_FD_BoundedSectionAlgebra_fj_mul_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.FD.BoundedSectionAlgebra
open NumberField Complex MeasureTheory ReciprocityTheory.ChartRestriction.G.FD
open ReciprocityTheory.ChartRestriction.G.FD.EmbeddingHermitianPairs ReciprocityTheory.ChartRestriction.G.FD.AdmissibleHermitianColumns ReciprocityTheory.ChartRestriction.G.FD.TransvectionPeriodicity
open scoped ComplexConjugate
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)
namespace ReciprocityTheory.ChartRestriction.G.FD.BoundedSectionAlgebra
theorem _root_.solution (h3d : ModerateCoefficientPositivity (E := E)) (h3e : CoefficientConvolution (E := E)) : SiegelSpaceAlgebra (E := E) := by
  intro r X la la' c
  have hSSmul : ∀ P ∈ X.SS la, ∀ Q, X.IsBddSec la' Q → P * Q ∈ X.SS (la + la') := by
    intro P hP Q hQ
    refine ⟨bdd_mul X hP.1 hQ, fun ξ hξ x hx => ?_⟩
    refine fj_mul_zero X h3d h3e hP.1 hQ hξ hx 0 fun ν' h0 h1 => ?_
    have hν' : ν' = 0 := by
      funext τ
      have h2 := h1 τ
      simp only [Pi.zero_apply] at h2 ⊢
      linarith [h0 τ]
    rw [hν']
    exact hP.2 ξ hξ x hx
  refine ⟨⟨⟨bdd_zero X la, fun ξ _ x _ => fj_zero X la ξ x 0⟩, ?_, ?_⟩, hSSmul, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro P hP Q hQ
    refine ⟨bdd_add X hP.1 hQ.1, fun ξ hξ x hx => ?_⟩
    rw [fj_add X hP.1 hQ.1 hξ hx, hP.2 ξ hξ x hx, hQ.2 ξ hξ x hx, add_zero]
  · intro a P hP
    refine ⟨bdd_smul X a hP.1, fun ξ hξ x hx => ?_⟩
    rw [fj_smul, hP.2 ξ hξ x hx, mul_zero]
  · exact ⟨⟨bdd_zero X la, fun ξ _ x _ => fj_zero X la ξ x 0⟩, fun ξ _ ν _ x _ => fj_zero X la ξ x ν⟩
  · intro P hP Q hQ
    refine ⟨⟨bdd_add X hP.1.1 hQ.1.1, fun ξ hξ x hx => ?_⟩, fun ξ hξ ν hν x hx => ?_⟩
    · rw [fj_add X hP.1.1 hQ.1.1 hξ hx, hP.1.2 ξ hξ x hx, hQ.1.2 ξ hξ x hx, add_zero]
    · rw [fj_add X hP.1.1 hQ.1.1 hξ hx, hP.2 ξ hξ ν hν x hx, hQ.2 ξ hξ ν hν x hx, add_zero]
  · intro a P hP
    refine ⟨⟨bdd_smul X a hP.1.1, fun ξ hξ x hx => ?_⟩, fun ξ hξ ν hν x hx => ?_⟩
    · rw [fj_smul, hP.1.2 ξ hξ x hx, mul_zero]
    · rw [fj_smul, hP.2 ξ hξ ν hν x hx, mul_zero]
  · intro P hP Q hQ
    refine ⟨hSSmul P hP.1 Q hQ, fun ξ hξ ν hν x hx => ?_⟩
    refine fj_mul_zero X h3d h3e hP.1.1 hQ hξ hx ν fun ν' h0 h1 => ?_
    refine hP.2 ξ hξ ν' ?_ x hx
    calc ∑ τ, ν' τ ≤ ∑ τ, ν τ := Finset.sum_le_sum fun τ _ => by linarith [h1 τ]
      _ ≤ c := hν
end ReciprocityTheory.ChartRestriction.G.FD.BoundedSectionAlgebra
