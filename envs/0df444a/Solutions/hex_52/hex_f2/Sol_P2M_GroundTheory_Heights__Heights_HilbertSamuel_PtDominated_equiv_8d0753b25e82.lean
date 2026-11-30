-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_PtDominated_equiv_8d0753b25e82
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:47:16.67332+00:00
-- url     : https://prove2.me/submissions/3fdb1dc1-b021-44eb-b3e2-dabbcaf63534

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_2c.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_IsConeAnalyticSubset
import Definitions.hex_01.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_EvalEqZeroOfAevalEqZero
import Theorems.hex_10.hex_27.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_hpow_a_apply_415bf80f6314
import Theorems.hex_6a.hex_b6.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_eval_eq_zero_of_aeval_eq_zero_cd7d6913cce5
import Theorems.hex_ce.hex_a6.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PtDominated_of_ptBoundOn_298a5e006f6c

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.AnForm.M MeasureTheory
noncomputable section
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace PtDominated
theorem _root_.solution {y : (Σ k, ι k) → Ω} {M L' : HermLine ι} {n : ℕ}
    {U : Set ((Σ k, ι k) → ℂ)} (hU : U ⊆ mcPts (mCoordIdeal y)) (c : ℝ) (f f' : Ω) :
    PtBoundOn y M L' n U c f f' ↔
      ∀ z ∈ U, IndefiniteRowSideFullHecke.HilbertSamuel.PtDominated y (IndefiniteRowSideFullHecke.HilbertSamuel.hpow M n).a
        (IndefiniteRowSideFullHecke.HilbertSamuel.hpow L' n).a (IndefiniteRowSideFullHecke.HilbertSamuel.hpow M n).h (IndefiniteRowSideFullHecke.HilbertSamuel.hpow L' n).h
        c f f' z := by
  refine ⟨PtDominated.of_ptBoundOn, fun hT ↦ ?_⟩
  intro dg dh dg' dh' g h g' h' hg hh hd he hg' hh' hd' he' z hz h0 h0'
  have hy : aeval y h ≠ 0 := fun hy ↦ h0 (eval_eq_zero_of_aeval_eq_zero hh hy (hU hz))
  have hy' : aeval y h' ≠ 0 := fun hy ↦ h0' (eval_eq_zero_of_aeval_eq_zero hh' hy (hU hz))
  exact hT z hz g h g' h' ⟨dg, dh, hg, hh, fun k ↦ by rw [hd k, hpow_a_apply], hy, he⟩
    ⟨dg', dh', hg', hh', fun k ↦ by rw [hd' k, hpow_a_apply], hy', he'⟩ h0 h0'
end PtDominated
end GroundTheory.Heights₂.Heights.HilbertSamuel
