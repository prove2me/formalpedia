-- Prove2me | solution 1 for CoverDenseAlt.HtF.height_toNum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T09:46:47.564394+00:00
-- url     : https://prove2.me/submissions/cecbbdc0-d22f-4ed8-988d-7e966256b955

import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_44.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HeightLowerBoundChartNorm
import Definitions.hex_5c.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsVerticalBound
import Definitions.hex_a8.hex_2a.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_PtsIntegralMap
import Definitions.hex_14.hex_81.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_IntersectionNumberEqLineHeight
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Ht
noncomputable section
open CoverDenseAlt CoverDenseAlt.HtF
open CoverDenseAlt.Rename₂
open GroundTheory.Heights₂.Heights (blockIdx flatCone unflatCone Cone BlockNonzero orbitIdeal coordField coordVec height
  blockNonzero_unflatCone_iff chartMonomial)
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable [DecidableEq K] {n : K → ℕ} (e : ∀ k, ι k ≃ blockIdx n k)
namespace CoverDenseAlt.HtF
theorem _root_.solution (A : HermLine ι) (hA : IsSmoothHerm A) (x : Cone n (AlgebraicClosure ℚ)) :
    height (toNum e A hA) x = lineHt A (coordField x) (pull e (flatCone (coordVec x))) := by
  have h : ∀ (v : FinitePlace (coordField x)) (k : K),
      (⨆ i, v (coordVec x k i)) = ⨆ i, v (pull e (flatCone (coordVec x)) ⟨k, i⟩) :=
    fun v k => ((e k).iSup_comp (g := fun i => v (coordVec x k i))).symm
  unfold height lineHt ptHt
  simp only [h]
  rfl
end CoverDenseAlt.HtF
