-- Prove2me | solution 1 for LevelTowerAlt.N1.cast_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:36:45.222959+00:00
-- url     : https://prove2.me/submissions/c1cd726c-3b21-4b27-86ba-b0f44ac16270

import Mathlib
import Definitions.hex_99.hex_61.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_DeterminantLatticeGradedTensor
import Definitions.hex_e5.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SpecializesOfUnits
import Definitions.hex_59.hex_ae.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ExistsUnitOfSum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Matrix MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.TiePrimes
open LevelTowerAlt LevelTowerAlt.N1
variable {Ω : Type} [Field Ω] {V : Type} [AddCommGroup V] [Module Ω V] {r : ℕ}
namespace LevelTowerAlt.N1
theorem _root_.solution {r' : ℕ} (e : r' = r) {b₀ b : Fin r → V} {T : Matrix (Fin r) (Fin r) Ω}
    (h : ∀ k, b k = ∑ k', T k' k • b₀ k') (k : Fin r') :
    (b ∘ Fin.cast e) k = ∑ k', (T.submatrix (Fin.cast e) (Fin.cast e)) k' k • (b₀ ∘ Fin.cast e) k' := by
  subst e
  exact h k
end LevelTowerAlt.N1
