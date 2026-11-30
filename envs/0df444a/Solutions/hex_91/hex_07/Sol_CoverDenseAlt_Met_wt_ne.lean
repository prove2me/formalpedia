-- Prove2me | solution 1 for CoverDenseAlt.Met.wt_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:09:43.66499+00:00
-- url     : https://prove2.me/submissions/8b7ad420-758c-43fd-ac38-e33eca6bbb79

import Definitions.hex_a5.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexPointsClosureCoords
import Definitions.hex_52.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SegreChartBundle
import Definitions.hex_59.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalRingPointsExistsUniqueStatement
import Definitions.hex_ae.hex_60.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_RhoEventually
import Theorems.hex_27.hex_97.Thm_CoverDenseAlt_Met_chi_zero
import Theorems.hex_fd.hex_c2.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Rosenlicht_chi_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CoverDenseAlt CoverDenseAlt.Met
open GlobalTheory.CompanionTheory.Ar.RootHt GlobalTheory.CompanionTheory.Ar.RootHt.ArchC
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)]
namespace CoverDenseAlt.Met
theorem _root_.solution {c : (k : K) → J k} {P : MvPolynomial ((k : K) → J k) ℤ} {w : (Σ k, J k) → ℂ} (h : wt c P w ≠ 0) :
    (∀ k, w ⟨k, c k⟩ ≠ 0) ∧ evp c P w ≠ 0 := by
  refine ⟨?_, fun h0 => h (by rw [wt, h0, norm_zero, mul_zero])⟩
  by_contra h0
  exact h (by rw [wt, chi_zero h0, max_eq_left (by norm_num), zero_mul])
end CoverDenseAlt.Met
