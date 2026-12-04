-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IntCoordArInt_proof_f88dff4f4611
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T13:46:22.230149+00:00
-- url     : https://prove2.me/submissions/80b3a6c8-267e-4d4a-9da6-3e3229cb8960

import Mathlib
import Definitions.hex_40.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsIntCoordArInt
import Definitions.hex_db.hex_6f.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualTopBasisChange
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_73.hex_59.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PIntCoordArInt
import Theorems.hex_a9.hex_4e.Thm_P2M_GroundTheory_Heights__Heights_IntegralCoordArithIntersection_isGoodProj_comp_1aa217688525
import Theorems.hex_35.hex_e0.Thm_P2M_GroundTheory_Heights__Heights_IntegralCoordArithIntersection_isGoodProj_comp__5975579433e5
import Theorems.hex_d5.hex_e6.Thm_P2M_GroundTheory_Heights__Heights_IntegralCoordArithIntersection_ptsIntegralAt_eq_b1d70090ae3c

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial MeasureTheory
noncomputable section
open IntegralCoordArithIntersection
namespace GroundTheory.Heights₂.Heights
namespace IntCoordArInt
theorem _root_.solution (hInd : PtsIndepStatement) (hSheet : SheetIndepStatement) :
    IntCoordArInt.Statement := by
  intro T T₂ _ _ _ _ A B hAB hBA Q e L Ab s hQ hL hAb hs
  unfold arInt ptsIntegral
  by_cases h₂ : ∃ Ψ₂ : (((k : Unit) → dualBlocks T₂ k) → ℂ) →ₗ[ℂ] (Fin (e + 1) → ℂ),
      IsGoodProj (Q.comap (intCoordSubst A)) Ψ₂
  · have h : ∃ Ψ : (((k : Unit) → dualBlocks T k) → ℂ) →ₗ[ℂ] (Fin (e + 1) → ℂ), IsGoodProj Q Ψ :=
      ⟨_, isGoodProj_comp hAB hBA h₂.choose_spec⟩
    rw [dif_pos h₂, dif_pos h, ptsIntegralAt_eq hSheet hAB hBA Q L Ab s hQ hL hAb hs _ h₂.choose_spec]
    exact hInd Unit (dualBlocks T) Q e _ _ L Ab s hQ (isGoodProj_comp hAB hBA h₂.choose_spec) h.choose_spec
      hL hAb hs
  · have h : ¬ ∃ Ψ : (((k : Unit) → dualBlocks T k) → ℂ) →ₗ[ℂ] (Fin (e + 1) → ℂ), IsGoodProj Q Ψ :=
      fun ⟨Ψ, hΨ⟩ => h₂ ⟨_, isGoodProj_comp' hAB hBA hΨ⟩
    rw [dif_neg h₂, dif_neg h]
end IntCoordArInt
end GroundTheory.Heights₂.Heights
