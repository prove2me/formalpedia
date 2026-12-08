-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PcB.nzx_mat_rat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T17:07:34.034097+00:00
-- url     : https://prove2.me/submissions/8ae037e6-77b8-4eda-b1dc-1f27bfa58a27

import Mathlib
import Definitions.hex_a6.hex_84.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_HeckeEta
import Definitions.hex_53.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FourierZeroHolds
import Definitions.hex_04.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PartialConstantTermBound
import Theorems.hex_92.hex_c5.Thm_GlobalTheory_CompanionTheory_PcB_rational_map_block_matrix
import Theorems.hex_43.hex_a3.Thm_P2M_GlobalTheory_CompanionTheory_PcB_rat_bl__77afe23a87df
import Theorems.hex_fc.hex_f4.Thm_P2M_GlobalTheory_CompanionTheory_PcB_rat_one__3a6ae7513e6e
import Theorems.hex_04.hex_e9.Thm_P2M_GlobalTheory_CompanionTheory_PcB_rat_zero__dde3632efe78
import Theorems.hex_56.hex_86.Thm_GlobalTheory_CompanionTheory_FourierN_blk4_map_alt
import Theorems.hex_79.hex_88.Thm_GlobalTheory_CompanionTheory_FourierN_continuous_halfTr
import Theorems.hex_ee.hex_bb.Thm_GlobalTheory_CompanionTheory_FourierN_exists_compact_cover
import Theorems.hex_39.hex_3d.Thm_GlobalTheory_CompanionTheory_FourierN_mat_injective
import Theorems.hex_5d.hex_be.Thm_GlobalTheory_MixModel_rat_conjTranspose
import Theorems.hex_79.hex_29.Thm_GlobalTheory_SatakeWeyl_mat_injective
import Theorems.hex_e4.hex_09.Thm_GlobalTheory_VolPairExists_mat_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.StdUnn GlobalTheory.StdUnn.Model PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS PositivityTheory.Rg.Rsw
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PcB
open GlobalTheory.CompanionTheory.FourierN (mat_injective continuous_halfTr blk4_map_alt exists_compact_cover)
variable {D : D7} {n ρ p : ℕ} {hn : ρ + p = n}
namespace GlobalTheory.CompanionTheory.PcB
theorem _root_.solution (M : Maps D hn) (z : hermA D ρ) (Z : Matrix (Fin ρ) (Fin ρ) D.host.E)
    (X : Matrix (Fin ρ) (Fin p) D.host.E) (hZ : rat Z = z.1) :
    mat (M.nzx z (rat X)) = rat (blk4 1 (bl hn Z X Xᴴ 0) 0 1) := by
  rw [M.nzx_mat, rational_map_block_matrix, rat_bl', rat_one', rat_zero', rat_zero', rat_conjTranspose, hZ]
end GlobalTheory.CompanionTheory.PcB
