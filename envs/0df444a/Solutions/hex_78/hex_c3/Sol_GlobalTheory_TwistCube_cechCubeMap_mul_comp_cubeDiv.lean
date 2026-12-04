-- Prove2me | solution 1 for GlobalTheory.TwistCube.cechCubeMap_mul_comp_cubeDiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T11:58:28.897949+00:00
-- url     : https://prove2.me/submissions/78a3af5e-8de6-474c-8341-d69ab5dc3a97

import Mathlib
import Definitions.hex_3c.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_ExistsPowMulPowEqOfIsZeroCechH
import Definitions.hex_d4.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsResMEqMulSecOfEqZpowSec
import Definitions.hex_4f.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechTwistNonzeroLocusMaps
import Theorems.hex_62.hex_82.Thm_GlobalTheory_TwistCube_powMap_comp
import Theorems.hex_2d.hex_76.Thm_GlobalTheory_TwistCube_cechCubeRes_naturality
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory
set_option autoImplicit false
noncomputable section
open GlobalTheory
open GlobalTheory.TwistCube
open Twist
variable {X : Scheme.{0}} (F : X.Modules) {L : LB X}
variable {ι : Type} (U : ι → X.Opens)
namespace GlobalTheory.TwistCube
theorem _root_.solution (hL : L.IsLB) (σ : LB.Sec (lbZPow L 1)) (j c d : ℕ)
    (h : c + j = d) (h' : (c : ℤ) + (j : ℤ) * 1 = d) {V : X.Opens} (hV : V ≤ nonzeroLocus σ) :
    cechCubeMap ℤ ⊤ U (mulSecOfEq F (zpowSec σ j) h') ≫ cubeDiv F U hL σ d hV =
      cubeDiv F U hL σ c hV := by
  haveI := isIso_cechCubeMap_powMap F U hL σ c hV
  haveI := isIso_cechCubeMap_powMap F U hL σ d hV
  unfold cubeDiv
  rw [← Category.assoc, cechCubeRes_naturality, Category.assoc]
  congr 1
  rw [IsIso.comp_inv_eq, IsIso.eq_inv_comp]
  exact congrArg (cechCubeMap ℤ V U) (powMap_comp F hL σ j c d h h')
end GlobalTheory.TwistCube
