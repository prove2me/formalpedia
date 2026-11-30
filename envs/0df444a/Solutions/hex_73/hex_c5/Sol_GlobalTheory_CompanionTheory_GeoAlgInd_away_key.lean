-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GeoAlgInd.away_key
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T21:04:38.109837+00:00
-- url     : https://prove2.me/submissions/8bfb5924-de0f-4fd1-93b0-54f5ed4815c4

import Mathlib
import Definitions.hex_a3.hex_8e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_GeoDefs
import Definitions.hex_0d.hex_00.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemHomogeneousIdealOfEvalZero
import Definitions.hex_12.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraicallyIndependentCoords
import Theorems.hex_da.hex_e3.Thm_GlobalTheory_CompanionTheory_GeoAlgInd_aeval_homogP
import Theorems.hex_54.hex_84.Thm_GlobalTheory_CompanionTheory_GeoAlgInd_val_mul
import Theorems.hex_a0.hex_a7.Thm_GlobalTheory_CompanionTheory_GeoAlgInd_val_eval

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor CrystallineSemistableComparison.Pb
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GeoAlgInd
open MvPolynomial
namespace GlobalTheory.CompanionTheory.GeoAlgInd
theorem _root_.solution {K : Type} [Field K] {N e d : ℕ} (y : Fin (d + 1) → MvPolynomial (Fin (N + 1)) K)
    (hy : ∀ k, (y k).IsHomogeneous e) (P : MvPolynomial (Fin d) K) {D : ℕ} (hD : P.totalDegree ≤ D)
    (hf : aeval y (homogP D P) ∈ grK K N (D • e)) :
    HomogeneousLocalization.Away.mk (grK K N) ((mem_homogeneousSubmodule e (y 0)).2 (hy 0)) D
      (aeval y (homogP D P)) hf = eval₂Hom (cst (y 0)) (tau y hy) P := by
  apply HomogeneousLocalization.val_injective
  have hc : (algebraMap (MvPolynomial (Fin (N + 1)) K) (Localization (Submonoid.powers (y 0))) ∘ y : Fin (d + 1) → _) =
      (Fin.cons (algebraMap (MvPolynomial (Fin (N + 1)) K) (Localization (Submonoid.powers (y 0))) (y 0)) (fun k => algebraMap (MvPolynomial (Fin (N + 1)) K) (Localization (Submonoid.powers (y 0))) (y 0) * tauL y hy k) : Fin (d + 1) → _) :=
    funext (Fin.cases rfl fun k => val_mul (grK K N) _ _)
  have h1 : algebraMap (MvPolynomial (Fin (N + 1)) K) (Localization (Submonoid.powers (y 0))) (aeval y (homogP D P)) =
      algebraMap (MvPolynomial (Fin (N + 1)) K) (Localization (Submonoid.powers (y 0))) (y 0) ^ D * aeval (tauL y hy) P := by
    rw [← aeval_homogP hD, ← hc, aeval_algebraMap_apply]
  rw [HomogeneousLocalization.Away.val_mk, val_eval, Localization.mk_eq_mk', IsLocalization.mk'_eq_iff_eq_mul, h1,
    map_pow, mul_comm]
end GlobalTheory.CompanionTheory.GeoAlgInd
