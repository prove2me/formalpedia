-- Prove2me | solution 1 for GlobalTheory.UnApprox.one_add_cay
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T16:43:56.770575+00:00
-- url     : https://prove2.me/submissions/ffb03bec-dc30-4f88-bffb-b7cf497068ea

import Mathlib
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsStabForm
import Definitions.hex_a3.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_StrongApproximationUnitaryCongruence
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict
open GlobalTheory GlobalTheory.UnApprox
open Filter Topology IsDedekindDomain
noncomputable section
variable {K : Type} [Field K] {r : ℕ}
namespace GlobalTheory.UnApprox
theorem _root_.solution {A : Matrix (Fin r) (Fin r) K} (hA : (1 + A).det ≠ 0) :
    1 + cay A = (2 : K) • (1 + A)⁻¹ := by
  have hu : IsUnit (1 + A).det := isUnit_iff_ne_zero.mpr hA
  have h1 : (1 + A)⁻¹ * (1 + A) = 1 := Matrix.nonsing_inv_mul _ hu
  calc 1 + cay A = (1 + A)⁻¹ * (1 + A) + (1 + A)⁻¹ * (1 - A) := by rw [h1]; rfl
    _ = (1 + A)⁻¹ * ((2 : K) • (1 : Matrix (Fin r) (Fin r) K)) := by
        rw [← Matrix.mul_add, two_smul]; congr 1; abel
    _ = (2 : K) • (1 + A)⁻¹ := by rw [Matrix.mul_smul, Matrix.mul_one]
end GlobalTheory.UnApprox
