-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.RelK.smul_mem_kk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-19T04:33:48.517767+00:00
-- url     : https://prove2.me/submissions/696aef74-d6a3-4830-9a40-be90b4d56394

import Mathlib
import Definitions.hex_88.hex_8c.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsLatticeFamily
import Definitions.hex_53.hex_d7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_BundleChernComparison
import Definitions.hex_69.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DvrBundleStatementAStatement
import Definitions.hex_3a.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DvrBundleStatementDStatement
import Definitions.hex_8c.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeFamiliesGlueToBundleStatement
import Definitions.hex_89.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ChartBundleProductStatement
import Definitions.hex_43.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LineBundleChartGenericComparisonStatement
import Definitions.hex_ce.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ChartBundleIntersectionSymmetryStatement
import Definitions.hex_74.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeFamilyInjectiveModelFactsStatement
import Definitions.hex_c5.hex_89.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DualBundleIntersectionStatement
import Definitions.hex_8d.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ModelOverModPLatticePermuted
import Theorems.hex_cd.hex_cc.Thm_GlobalTheory_CompanionTheory_Ar_Num_RelK_mem_mulLat
import Theorems.hex_7f.hex_f7.Thm_GlobalTheory_CompanionTheory_Ar_Num_RelK_kk_zero
import Theorems.hex_8e.hex_cd.Thm_GlobalTheory_CompanionTheory_Ar_Num_RelK_kk_top
import Theorems.hex_02.hex_2d.Thm_GlobalTheory_CompanionTheory_Ar_Num_RelK_kk_anti

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.CompanionTheory.Ar.Num GroundTheory.Heights₂.Heights.NumbersDVR
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle chartRing)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg mcIdeal chartMon joinCoord bcCoord pullDeg restrictChart fnField ck rootNum SameGeneric LatLE IsPull IsPullBC)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.RelK
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {F : Type} [Zero F] {n : ℕ} {Sg : Type}
  {r s : Sg → ℕ} (D : LieLatticeData Ω F n Sg r s)
variable [Fintype F] {R : Subalgebra o Ω} {p : ℕ} {w : Ω}
namespace GlobalTheory.CompanionTheory.Ar.Num.RelK
theorem _root_.solution (hb : D.Base R p w) {τ : Sg} {i j : ℕ} (hi : i ≤ n) {m : Fin (r τ) → Ω}
    (hm : m ∈ D.kk τ j) : (p : Ω) • m ∈ D.kk τ i := by
  have h0 : m ∈ dotDual R (D.lie τ) := by
    rw [← kk_zero D hb τ]
    exact kk_anti D (Nat.zero_le j) τ hm
  exact kk_anti D hi τ (by rw [kk_top D hb τ]; exact mem_mulLat.2 ⟨m, h0, rfl⟩)
end GlobalTheory.CompanionTheory.Ar.Num.RelK
