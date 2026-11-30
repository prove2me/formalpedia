-- Prove2me | solution 1 for CoverDenseAlt.HtF.coordIdeal_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T09:46:25.079132+00:00
-- url     : https://prove2.me/submissions/9127c501-1b07-466d-b80b-45133b7223e1

import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_44.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HeightLowerBoundChartNorm
import Definitions.hex_5c.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsVerticalBound
import Definitions.hex_a8.hex_2a.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_PtsIntegralMap
import Definitions.hex_14.hex_81.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_IntersectionNumberEqLineHeight
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_comp
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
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
omit [DecidableEq K]
namespace CoverDenseAlt.HtF
theorem _root_.solution (x : Cone n (AlgebraicClosure ℚ)) (f : MRing ι) :
    f ∈ mCoordIdeal (pull e (flatCone (coordVec x))) ↔ ren e f ∈ orbitIdeal x := by
  classical
  have key : (MvPolynomial.map (algebraMap (coordField x) (AlgebraicClosure ℚ))).comp
      (mConeMap (pull e (flatCone (coordVec x)))).toRingHom =
      (mConeMap (flatCone x)).toRingHom.comp (ren e).toRingHom := by
    refine MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) fun p => ?_
    simp [mConeMap, ren, pull, flatCone, coordVec]
  have hf : MvPolynomial.map (algebraMap (coordField x) (AlgebraicClosure ℚ))
      (mConeMap (pull e (flatCone (coordVec x))) f) = mConeMap (flatCone x) (ren e f) :=
    RingHom.congr_fun key f
  simp only [mCoordIdeal, orbitIdeal, RingHom.mem_ker]
  constructor
  · intro h
    rw [← hf, h, map_zero]
  · intro h
    refine MvPolynomial.map_injective _ (algebraMap (coordField x) (AlgebraicClosure ℚ)).injective ?_
    rw [hf, h, map_zero]
end CoverDenseAlt.HtF
