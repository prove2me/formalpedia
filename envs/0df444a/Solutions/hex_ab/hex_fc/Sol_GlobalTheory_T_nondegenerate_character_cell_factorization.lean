-- Prove2me | solution 1 for GlobalTheory.T.nondegenerate_character_cell_factorization
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T16:47:24.751274+00:00
-- url     : https://prove2.me/submissions/a485c7b4-0147-4911-bcdc-44ae98723e33

import Mathlib
import Definitions.hex_a6.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NondegenerateCharacterCellFactorization
import Mathlib
import Definitions.hex_ed.hex_8d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_CoefDataExists
import Definitions.hex_62.hex_14.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetCell
import Definitions.hex_16.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__AdelicConjTransposeBlockMatrixTwoByTwoFin_a0f6f0cb8c23f92f
import Definitions.hex_ce.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SiegelParabolicUnnMatrixBlockUpperTriangular
import Definitions.hex_ca.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SummableCell
import Definitions.hex_dd.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinCellsDecomposition
import Definitions.hex_f3.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinRationalPoints
import Definitions.hex_f1.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousHalfTr
import Definitions.hex_29.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NondegenerateCharacterCellFactorizationStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_7f.hex_e7.Thm_GlobalTheory_CompanionTheory_SwUnf_SmallCell_small_cell
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS GlobalTheory.Eis GlobalTheory.CompanionTheory.SwUnf
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {D : D7} {n : ℕ} {ψ : AddChar (AF D.host.F) ℂ}, IsCharAF D.host.F ψ → ∀ (β : HermE D n), β.1.det ≠ 0 → ∀ (W : Submodule D.host.E (Fin n → D.host.E)), W ≠ ⊥ → ∃ ν : hermA D n, ψ (-halfTr (Matrix.trace (HMul.hMul (β.1.map (incA D)) ν.1 : Mx D n n))) ≠ 1 ∧ ∀ (γ u : G D n), γ ∈ GF D n → ∀ x : Matrix (Fin (n + n)) (Fin (n + n)) D.host.E, mat γ = x.map (incA D) → cellKer x = W → mat u = blk4 1 ν.1 0 1 → ∃ p ∈ P D n, ∃ a : GL (Fin n) (AE D), blkA (mat p) = a.1 ∧ Matrix.GeneralLinearGroup.det a = 1 ∧ γ * u = p * γ := by
  first | exact @GlobalTheory.CompanionTheory.SwUnf.SmallCell.small_cell | exact GlobalTheory.CompanionTheory.SwUnf.SmallCell.small_cell | (intros; apply GlobalTheory.CompanionTheory.SwUnf.SmallCell.small_cell <;> assumption)
end _root_.GlobalTheory.T
