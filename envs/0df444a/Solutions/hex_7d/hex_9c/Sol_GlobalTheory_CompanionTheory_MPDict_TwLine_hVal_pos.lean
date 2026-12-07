-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.MPDict.TwLine.hVal_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:37:15.195043+00:00
-- url     : https://prove2.me/submissions/06d68f48-55e5-4b56-ac8f-6059661f11d9

import Mathlib
import Definitions.hex_40.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsPullHermPullLine
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_53.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedA
import Definitions.hex_11.hex_fb.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Birational
import Definitions.hex_53.hex_fa.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_IsSmoothHermConstLine
import Definitions.hex_24.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUniqueComplexPointUnder
import Definitions.hex_09.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermRepTwistedBundleExists
import Theorems.hex_7e.hex_91.Thm_GlobalTheory_CompanionTheory_MPDict_TwLine_mem_ptsIn_mchart
import Theorems.hex_91.hex_e2.Thm_GlobalTheory_CxPts_ev_ne_zero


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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MPDict GlobalTheory.CompanionTheory.MPDict.TwLine
variable {m : ℕ} {n : Fin (m + 1) → ℕ}
variable (M : HermLB (mpStr ℤ m n)) (a : Fin (m + 1) → ℤ)
  (u : ∀ (i : M.B.ι) (c : ∀ k, Bk n k), Γ(MP ℤ m n, M.B.U i ⊓ mchart c)ˣ)
variable {M a u}
namespace GlobalTheory.CompanionTheory.MPDict.TwLine
theorem _root_.solution {y : CxPts (mpStr ℤ m n) σ₀} {z : (Σ k, Bk n k) → ℂ} (hz : IsUnder y z) {i : M.B.ι}
    {c : ∀ k, Bk n k} (h : y ∈ ptsIn (mpStr ℤ m n) σ₀ (M.B.U i ⊓ mchart c)) :
    0 < hVal M a u y z i c := by
  have hc := (mem_ptsIn_inf.1 h).2
  refine mul_pos (mul_pos (Finset.prod_pos fun k _ => zpow_pos (norm_pos_iff.2 ?_) _) (norm_pos_iff.2 ?_))
    (Real.exp_pos _)
  · exact (hz k (c k)).1.1 (mem_ptsIn_mchart.1 hc k)
  · exact ev_ne_zero h (u i c).isUnit
end GlobalTheory.CompanionTheory.MPDict.TwLine
