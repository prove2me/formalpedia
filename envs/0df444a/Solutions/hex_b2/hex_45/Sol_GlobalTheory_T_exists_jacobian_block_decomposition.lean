-- Prove2me | solution 1 for GlobalTheory.T.exists_jacobian_block_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:53:18.204013+00:00
-- url     : https://prove2.me/submissions/83f61ba8-acc1-4201-8fe5-0e00c9a4f5a5

import Mathlib
import Definitions.hex_3d.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsJacobianBlockDecomposition
import Definitions.hex_37.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseLApply
import Definitions.hex_4c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjacentPullPull
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_c1.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacobianDensityHermitianMetrics
import Definitions.hex_a1.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsJacobianBlockDecompositionStatement
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
import Theorems.hex_ae.hex_27.Thm_GlobalTheory_BigCell_NormalCoord_normal_coords_base
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_7e.hex_56.Thm_GlobalTheory_PairingLevels_Rep_theta
import Theorems.hex_2b.hex_a4.Thm_GlobalTheory_ZJ_TestNorm_IsLift_theta
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_2e.hex_d4.Thm_ReciprocityTheory_L2DbarEstimates_F_dens


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Points GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame GlobalTheory.ArInt GlobalTheory.MixDens GlobalTheory.CovTest
open GlobalTheory.FlagFibre (Low uni dens)
open ReciprocityTheory.L2DbarEstimates (V cHess)
open scoped ContDiff ComplexOrder Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (ι : Type) [Fintype ι] (r : ι → ℕ) (n D : ℕ) (ε : Fin D ≃ Fin n ⊕ (Σ a, Low (r a))) (G : ∀ a, V n → Matrix (Fin (r a)) (Fin (r a)) ℂ) (z : V n), (∀ a, MContDiffAt ∞ (G a) z) → (∀ a, ∀ᶠ u in 𝓝 z, (G a u).PosDef) → ∃ F : ∀ a, Fin n → Fin n → Matrix (Fin (r a)) (Fin (r a)) ℂ, ∀ u : ∀ a, Low (r a) → ℂ, ∃ (J : Matrix (Fin D) (Fin D) ℂ) (Θ : (Σ a, Fin (r a)) → Matrix (Fin n) (Fin n) ℂ), ‖J.det‖ ^ 2 = ∏ a, jacDens (G a z) (u a) ∧ (∀ (W : Matrix (Fin n) (Fin n) ℂ) (x : Σ a, Fin (r a)), (W * Θ x).trace.re = theta (G x.1 z) (∑ j, ∑ l, W l j • F x.1 j l) (u x.1) x.2) ∧ (∀ x : Σ a, Fin (r a), cHess D (fun v => (BigCell.rootWt ε G x v : ℂ)) (BigCell.pt ε z u) = chg J (BigCell.blk ε (Θ x) fun t => rootDiag 0 x (some t))) ∧ (∀ a, ∑ i, formMat (extTrace (BigCell.stepGram ε G a i) (BigCell.pt ε z u)) = chg J (BigCell.blk ε 0 fun t => bcDiag a (some t))) ∧ ∀ N : Matrix (Fin n) (Fin n) ℂ, chg J (BigCell.blk ε N 0) = BigCell.blk ε N 0 := by
  first | exact @GlobalTheory.BigCell.NormalCoord.normal_coords_base | exact GlobalTheory.BigCell.NormalCoord.normal_coords_base | (intros; apply GlobalTheory.BigCell.NormalCoord.normal_coords_base <;> assumption)
end _root_.GlobalTheory.T
