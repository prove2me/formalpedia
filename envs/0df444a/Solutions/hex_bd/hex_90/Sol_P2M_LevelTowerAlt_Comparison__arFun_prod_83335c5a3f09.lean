-- Prove2me | solution 1 for P2M_LevelTowerAlt_Comparison__arFun_prod_83335c5a3f09
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T11:58:06.326331+00:00
-- url     : https://prove2.me/submissions/b2b7e27b-2412-4eff-81ec-48d30e2d6a34

import Definitions.hex_2a.hex_e4.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushTest
import Definitions.hex_a6.hex_2f.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushPF
import Definitions.hex_55.hex_9f.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_GenericFibreIntersectionPullback
import Definitions.hex_43.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_ArithIntersectionMultilinearAllStatement
import Definitions.hex_a7.hex_22.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_MonomialLinesPermutationStatement
import Definitions.hex_d0.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_HermitianCombinationSmoothConjStatement
import Definitions.hex_3e.hex_28.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_RefLinked
import Definitions.hex_01.hex_de.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_TendstoArFun
import Theorems.hex_10.hex_f1.Thm_P2M_LevelTowerAlt_Comparison__arFun_word_6a39c1897072
import Theorems.hex_46.hex_a3.Thm_GlobalTheory_T_arith_intersection_multilinear_all


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Filter Topology ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top SheetDecomposition
noncomputable section
open LevelTowerAlt LevelTowerAlt.Comparison₂
variable {Ψ : Type} [Fintype Ψ] {N : ℕ}
variable (M : RootModel Ψ N) {II : IntersectionSystem}
namespace LevelTowerAlt.Comparison₂
theorem _root_.solution (hII : IsFullIntersectionSystem II) (t : ℝ) {d : ℕ} (hd : d = dimFl Ψ N + 1) (c : Fin d → Ψ × Fin N → ℤ) :
    M.arFun II t (toA (∏ j, ∑ x, c j x • X x)) * M.δ = II M.K M.ι M.P d fun j => combLine (M.x t) (c j) := by
  classical
  subst hd
  rw [GlobalTheory.T.arith_intersection_multilinear_all II hII M.K M.ι M.P _ _ (M.x t) c M.arith (M.x_smooth t), Fintype.prod_sum]
  have h1 : ∀ w : Fin (dimFl Ψ N + 1) → Ψ × Fin N, toA (∏ j, c j (w j) • X (w j) : RP Ψ N) =
      ((∏ j, c j (w j) : ℤ) : ℝ) • toA (∏ j, X (w j)) := fun w => by
    rw [Finset.prod_smul, Int.cast_smul_eq_zsmul, toA, toA, map_zsmul]
  have h2 : toA (∑ w : Fin (dimFl Ψ N + 1) → Ψ × Fin N, ∏ j, c j (w j) • X (w j) : RP Ψ N) =
      ∑ w : Fin (dimFl Ψ N + 1) → Ψ × Fin N, toA (∏ j, c j (w j) • X (w j)) := map_sum (rename some) _ _
  rw [h2, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [h1, map_smul, smul_eq_mul, mul_assoc, arFun_word M hII, Int.cast_prod]
end LevelTowerAlt.Comparison₂
