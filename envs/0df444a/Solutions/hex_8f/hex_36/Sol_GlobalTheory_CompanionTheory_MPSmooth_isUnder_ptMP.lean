-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.MPSmooth.isUnder_ptMP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:55:08.691169+00:00
-- url     : https://prove2.me/submissions/b3114354-cef4-492d-9ebe-ab6e2a7136de

import Mathlib
import Definitions.hex_3d.hex_55.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ArakelovCycleHeights_QpSndStr
import Definitions.hex_1d.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ResidueDegreeOfIsClosedImmersion_506cfde0f956a738
import Definitions.hex_ef.hex_66.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ArFormExists_466313de419d7e41
import Definitions.hex_40.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsPullHermPullLine
import Definitions.hex_c5.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MapPrBPtMP
import Definitions.hex_6d.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProjectivePointChartRatioStatement
import Definitions.hex_a1.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MultiprojectivePointOfNonvanishingCoords
import Theorems.hex_a7.hex_30.Thm_GlobalTheory_CompanionTheory_MPSmooth_mem_blockChart_iff
import Theorems.hex_ed.hex_73.Thm_GlobalTheory_CompanionTheory_MPSmooth_ev_pullRatio
import Theorems.hex_5e.hex_57.Thm_GlobalTheory_CompanionTheory_MPSmooth_map_prB_ptMP
import Theorems.hex_d0.hex_ef.Thm_GlobalTheory_CxPts_mem_ptsIn
import Theorems.hex_e1.hex_39.Thm_GlobalTheory_T_projective_point_chart_ratio


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.ProjSpace GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.ArInt
open GroundTheory.Arith.SchemeCoh GroundTheory.Arith.SchemeCoh.ProjSpace
open GlobalTheory.ArithmeticHeightTower GlobalTheory.CompanionTheory.MPDict ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
open GlobalTheory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MPSmooth
variable {m : ℕ} {n : Fin (m + 1) → ℕ}
namespace GlobalTheory.CompanionTheory.MPSmooth
theorem _root_.solution (m : ℕ) (n : Fin (m + 1) → ℕ) (c : ∀ k, Bk n k) (z : (Σ k, Bk n k) → ℂ)
    (hz : ∀ k, z ⟨k, c k⟩ ≠ 0) :
    IsUnder (GlobalTheory.CompanionTheory.MPSmooth.multiprojectivePoint c z) z ∧ GlobalTheory.CompanionTheory.MPSmooth.multiprojectivePoint c z ∈ ptsIn (mpStr ℤ m n) σ₀ (mchart c) := by
  have H : IsUnder (multiprojectivePoint c z) z := fun k i => by
    obtain ⟨h₁, h₂⟩ := GlobalTheory.T.projective_point_chart_ratio (n k) (c k) (fun i => z ⟨k, i⟩) (hz k)
    have e := map_prB_ptMP c z k
    refine ⟨?_, fun j hy => ?_⟩
    · rw [mem_blockChart_iff, e]
      exact h₁ i
    · rw [ev_pullRatio, e]
      exact h₂ i j (by rw [← e]; exact (mem_blockChart_iff _ k i).1 hy)
  refine ⟨H, CxPts.mem_ptsIn.2 (Set.mem_iInter.2 fun k => ?_)⟩
  exact CxPts.mem_ptsIn.1 ((H k (c k)).1.2 (hz k))
end GlobalTheory.CompanionTheory.MPSmooth
