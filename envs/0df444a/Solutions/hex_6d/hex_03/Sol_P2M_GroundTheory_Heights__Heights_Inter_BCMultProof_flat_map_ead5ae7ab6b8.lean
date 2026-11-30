-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Inter_BCMultProof_flat_map_ead5ae7ab6b8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T03:35:03.438725+00:00
-- url     : https://prove2.me/submissions/07d09b28-d135-4956-b8cb-288bc9eae8eb

import Mathlib
import Definitions.hex_f9.hex_be.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PBaseChange
import Definitions.hex_bc.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PReducedCutLength
import Definitions.hex_24.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PBCMult
import Theorems.hex_3d.hex_59.Thm_ReciprocityTheory_AnForm_R_BaseChangeC_flat_mvPolynomial_rat_complex


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MvPolynomial IsLocalRing
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter
open GroundTheory.Heights₂.Heights.NumbersDVR (MRing)
noncomputable section
open GroundTheory.Heights₂.Heights.Inter.BCMultProof
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
omit [DecidableEq K]
namespace GroundTheory.Heights₂.Heights.Inter.BCMultProof
theorem _root_.solution : (MvPolynomial.map (algebraMap ℚ ℂ) : MRing ι ℚ →+* MRing ι ℂ).Flat :=
  ReciprocityTheory.AnForm.R.BaseChangeC.flat_mvPolynomial_rat_complex (σ := Σ k, ι k)
end GroundTheory.Heights₂.Heights.Inter.BCMultProof
