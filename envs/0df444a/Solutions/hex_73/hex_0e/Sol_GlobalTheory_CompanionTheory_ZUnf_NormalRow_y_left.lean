-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ZUnf.NormalRow.y_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T22:34:52.608349+00:00
-- url     : https://prove2.me/submissions/c0acbcc4-430e-48dc-a3ae-88197373afae

import Mathlib
import Definitions.hex_a6.hex_84.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_HeckeEta
import Definitions.hex_66.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnfoldingHolds
import Definitions.hex_71.hex_93.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FundamentalDomainFourierUnfolding
import Definitions.hex_74.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BigCellCosetsHermitianParam
import Definitions.hex_e8.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetCellInvariantUnipotent
import Definitions.hex_a6.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NondegenerateCharacterCellFactorization
import Definitions.hex_04.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SiegelEisensteinConvergent
import Definitions.hex_9e.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RowD
import Definitions.hex_5d.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryBlockInvertibleCriterion
import Theorems.hex_0f.hex_e4.Thm_GlobalTheory_CompanionTheory_ZUnf_NormalRow_y_inv
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_0d.hex_d2.Thm_GlobalTheory_CartStd_submatrix_fromBlocks_mul
import Theorems.hex_5c.hex_de.Thm_GlobalTheory_CompanionTheory_SwUnf_BigCell_block_identity_eq_one
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_ff.hex_49.Thm_GlobalTheory_StdUnn_Frame_submatrix_fromBlocks_mul
import Theorems.hex_97.hex_7a.Thm_GlobalTheory_StdUnn_Model_blockMatrixTwoByTwoFin_injective
import Theorems.hex_56.hex_51.Thm_GlobalTheory_StdUnn_Model_submatrix_fromBlocks_mul
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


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
open PositivityTheory.GramSchwartzFunctions.EC GlobalTheory.StdUnn.Model GlobalTheory.StdUnn.LeftInvSect GlobalTheory.CompanionTheory.Hypotheses₂.WeilU
open PositivityTheory.Rg.Rsw
open GlobalTheory.CompanionTheory.ZUnf GlobalTheory.Eis
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ZUnf GlobalTheory.CompanionTheory.ZUnf.NormalRow
variable {K : Type} [Field K] {n ρ p : ℕ}
namespace GlobalTheory.CompanionTheory.ZUnf.NormalRow
theorem _root_.solution (σ : K →+* K) (hσ : ∀ x, σ (σ x) = x) {a b c d : Matrix (Fin p) (Fin p) K}
    (r1 : a * cT σ d - b * cT σ c = 1) (r2 : a * cT σ b = b * cT σ a) (r3 : c * cT σ d = d * cT σ c) :
    cT σ d * a + -cT σ b * c = 1 ∧ cT σ d * b + -cT σ b * d = 0 ∧
      -cT σ c * a + cT σ a * c = 0 ∧ -cT σ c * b + cT σ a * d = 1 := by
  have hv := y_inv σ hσ r1 r2 r3
  rw [submatrix_fromBlocks_mul, ← BigCell.block_identity_eq_one] at hv
  exact blockMatrixTwoByTwoFin_injective hv
end GlobalTheory.CompanionTheory.ZUnf.NormalRow
