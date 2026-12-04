-- Prove2me | solution 1 for GlobalTheory.TwistCube.mulSecOfEq_zpowSec_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T23:17:50.803771+00:00
-- url     : https://prove2.me/submissions/c6cc3bdc-b1a7-4520-8a79-5f68cb68e531

import Mathlib
import Definitions.hex_3c.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_ExistsPowMulPowEqOfIsZeroCechH
import Definitions.hex_d4.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsResMEqMulSecOfEqZpowSec
import Definitions.hex_4f.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechTwistNonzeroLocusMaps
import Theorems.hex_ed.hex_4f.Thm_GlobalTheory_Twist_mulSecOfEq_zpowSec_app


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
namespace GlobalTheory.TwistCube
theorem _root_.solution (σ : LB.Sec (lbZPow L 1)) {n d e : ℤ} (a b : ℕ)
    (h₁ : n + a * 1 = d) (h₂ : d + b * 1 = e) (h₃ : n + ((a + b : ℕ) : ℤ) * 1 = e) :
    mulSecOfEq F (zpowSec σ a) h₁ ≫ mulSecOfEq F (zpowSec σ b) h₂ =
      mulSecOfEq F (zpowSec σ (a + b)) h₃ := by
  ext V s : 3
  exact mulSecOfEq_zpowSec_app σ rfl h₁ h₂ h₃ s
end GlobalTheory.TwistCube
