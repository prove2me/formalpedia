-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.MPDict.Spec.ptIdeal_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:40:52.837242+00:00
-- url     : https://prove2.me/submissions/44586d06-a898-444c-9a25-09be10c3f7d7

import Mathlib
import Definitions.hex_40.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsPullHermPullLine
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_53.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedA
import Definitions.hex_11.hex_fb.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Birational
import Definitions.hex_53.hex_fa.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_IsSmoothHermConstLine
import Definitions.hex_cc.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SpecializesIffPointIdealLe
import Theorems.hex_9f.hex_3e.Thm_GlobalTheory_CompanionTheory_MPDict_Spec_ptCoord_ne_zero_iff
import Theorems.hex_0f.hex_d1.Thm_GlobalTheory_CompanionTheory_MPDict_Spec_ptCoord_eq_mul
import Theorems.hex_91.hex_bd.Thm_GlobalTheory_CompanionTheory_MPDict_Spec_mCoordIdeal_le_of_scale

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Limits TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.ProjSpace GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.ArInt
open GroundTheory.Arith.SchemeCoh GroundTheory.Arith.SchemeCoh.ProjSpace
open GlobalTheory.ArithmeticHeightTower GlobalTheory.CompanionTheory.MPDict
open GlobalTheory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MPDict GlobalTheory.CompanionTheory.MPDict.Spec
variable {m : ℕ} {n : Fin (m + 1) → ℕ}
namespace GlobalTheory.CompanionTheory.MPDict.Spec
theorem _root_.solution (c : ∀ k, Bk n k) {z : MP ℤ m n} (hz : z ∈ mchart c) :
    ptIdeal z = Geo.mCoordIdeal fun p => (MP ℤ m n).evaluation (mchart c) z hz (mratio c p) := by
  have hl : ∀ k, ptCoord z ⟨k, c k⟩ ≠ 0 := fun k => (ptCoord_ne_zero_iff z k (c k)).2 (mchart_le c k hz)
  refine le_antisymm ?_ ?_
  · exact mCoordIdeal_le_of_scale _ _ (fun k => (ptCoord z ⟨k, c k⟩)⁻¹) fun p => by
      rw [ptCoord_eq_mul c hz p, inv_mul_cancel_left₀ (hl p.1)]
  · exact mCoordIdeal_le_of_scale _ _ (fun k => ptCoord z ⟨k, c k⟩) fun p => ptCoord_eq_mul c hz p
end GlobalTheory.CompanionTheory.MPDict.Spec
