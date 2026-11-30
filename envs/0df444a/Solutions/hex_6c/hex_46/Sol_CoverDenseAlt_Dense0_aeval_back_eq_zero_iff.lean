-- Prove2me | solution 1 for CoverDenseAlt.Dense0.aeval_back_eq_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:47:06.220268+00:00
-- url     : https://prove2.me/submissions/801f2597-c0ab-4f91-9d64-5845d3d3c276

import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_89.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_PCurveIsOrbit
import Definitions.hex_db.hex_2e.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_ExistsPointsBoundedLineHeights
import Theorems.hex_6f.hex_44.Thm_P2M_CoverDenseAlt_Dense0_evalCone___24868d6a878f

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Ht
open CoverDenseAlt CoverDenseAlt.Dense0
open GroundTheory.Heights₂.Heights (Coord Cone blockIdx ArithVariety BlockNonzero coordField coordVec evalCone coordDeg)
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)] {n : K → ℕ}
  (e : ∀ k, ι k ≃ Fin (n k + 1))
omit [Fintype K] [DecidableEq K] [∀ k, Fintype (ι k)]
namespace CoverDenseAlt.Dense0
theorem _root_.solution {L F : Type} [Field L] [Field F] (τ : L →+* F) (z : Cone n L) (f : MRing ι) :
    aeval (back e z) f = 0 ↔ evalCone (fun k i => τ (z k i)) (φ e f) = 0 := by
  have h : τ (aeval (back e z) f) = evalCone (fun k i => τ (z k i)) (φ e f) := by
    rw [evalCone_φ]
    exact comp_aeval_apply (R := ℤ) (back e z) τ.toIntAlgHom f
  rw [← h]
  exact (map_eq_zero τ).symm
end CoverDenseAlt.Dense0
