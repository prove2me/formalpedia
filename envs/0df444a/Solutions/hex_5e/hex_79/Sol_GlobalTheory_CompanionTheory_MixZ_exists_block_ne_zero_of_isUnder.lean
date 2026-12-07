-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.MixZ.exists_block_ne_zero_of_isUnder
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:51:22.131487+00:00
-- url     : https://prove2.me/submissions/a5195090-92b9-4d62-97cc-bdc4307abcaa

import Mathlib
import Definitions.hex_fa.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSmoothHermCombLine
import Definitions.hex_44.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermRepMetricSmooth
import Definitions.hex_64.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermRepTwistedBundleExistsStatement
import Definitions.hex_24.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MixedCycleReadExists
import Theorems.hex_d0.hex_ef.Thm_GlobalTheory_CxPts_mem_ptsIn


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
open ReciprocityTheory.ChartRestriction.G.Geo (HermLine IsSmoothHerm)
open GlobalTheory.CompanionTheory.MPDict
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MixZ
variable {m : ℕ} {n : Fin (m + 1) → ℕ}
namespace GlobalTheory.CompanionTheory.MixZ
theorem _root_.solution {y : CxPts (mpStr ℤ m n) σ₀} {z : (Σ k, Bk n k) → ℂ} (h : IsUnder y z) (k : Fin (m + 1)) :
    ∃ i, z ⟨k, i⟩ ≠ 0 :=
  ⟨ptChart _ k, (h k _).1.1 (CxPts.mem_ptsIn.2 (mem_ptChart _ k))⟩
end GlobalTheory.CompanionTheory.MixZ
