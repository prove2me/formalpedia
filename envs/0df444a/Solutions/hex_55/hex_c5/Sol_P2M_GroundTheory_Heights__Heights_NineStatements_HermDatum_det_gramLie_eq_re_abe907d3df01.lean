-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NineStatements_HermDatum_det_gramLie_eq_re_abe907d3df01
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T11:59:09.902306+00:00
-- url     : https://prove2.me/submissions/cdbde2d5-a1d0-438c-8c15-ffe118ab28d6

import Mathlib
import Definitions.hex_d6.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_CocycleZeroMemInvariants
import Definitions.hex_f9.hex_22.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_GramLieEqConjTransposeMul
import Theorems.hex_a1.hex_03.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_HermDatum_det_gramLie_nonneg_806c97f86a3d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Matrix ComplexConjugate ComplexOrder
open GroundTheory.Heights₂.Heights.NineStatements.HermDatum
variable {Em : Type} [Field Em] [NumberField Em] [IsCMField Em] {Ψ : Type} [Fintype Ψ] {N j : ℕ}
  (A : HermDatum Em Ψ N j)
namespace GroundTheory.Heights₂.Heights.NineStatements.HermDatum
theorem _root_.solution (hj : j ≤ N) (P : Matrix (Fin N) (Fin N) ℂ) (τ : Ψ) {ρ : ℕ}
    (v : Fin ρ → Fin N → Em) :
    (A.gramLie hj P τ v).det = (((A.gramLie hj P τ v).det.re : ℝ) : ℂ) ∧
      0 ≤ (A.gramLie hj P τ v).det.re := by
  have h := Complex.nonneg_iff.1 (A.det_gramLie_nonneg hj P τ v)
  exact ⟨Complex.ext (by simp) (by simp [← h.2]), h.1⟩
end GroundTheory.Heights₂.Heights.NineStatements.HermDatum
