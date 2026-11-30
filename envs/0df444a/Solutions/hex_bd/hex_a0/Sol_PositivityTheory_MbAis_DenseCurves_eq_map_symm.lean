-- Prove2me | solution 1 for PositivityTheory.MbAis.DenseCurves.eq_map_symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:48:15.506039+00:00
-- url     : https://prove2.me/submissions/437812e0-c019-480a-8014-11a301ec2950

import Mathlib
import Definitions.hex_d2.hex_12.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_IsSaturatedFirstCoordinateLine
import Definitions.hex_14.hex_81.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_IntersectionNumberEqLineHeight
import Definitions.hex_db.hex_2e.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_ExistsPointsBoundedLineHeights
import Definitions.hex_7f.hex_cf.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_MoriwakiBigness_MoriwakiSymmetry_EqMapSymm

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
open PositivityTheory PositivityTheory.MbAis PositivityTheory.MbAis.DenseCurves
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo CoverDenseAlt.Rename₂ CoverDenseAlt.HtF
open GroundTheory.Heights₂.Heights (blockIdx Cone BlockNonzero orbitIdeal ArithVariety chartMonomial)
namespace PositivityTheory.MbAis.DenseCurves
theorem _root_.solution {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {n : K → ℕ}
    (e : ∀ k, ι k ≃ blockIdx n k) {W : Ideal (MRing ι)} {Q : Ideal (MRing (blockIdx n))}
    (h : W.map (ren e) = Q) : W = Q.map (ren fun k ↦ (e k).symm) := by
  ext f
  rw [← GroundTheory.Heights₂.Heights.mem_map_ringEquiv_iff (ren e) W f, h,
    ← GroundTheory.Heights₂.Heights.mem_map_ringEquiv_iff (ren fun k ↦ (e k).symm) Q (ren e f)]
  have : ren (fun k ↦ (e k).symm) (ren e f) = f := (ren e).symm_apply_apply f
  rw [this]
end PositivityTheory.MbAis.DenseCurves
