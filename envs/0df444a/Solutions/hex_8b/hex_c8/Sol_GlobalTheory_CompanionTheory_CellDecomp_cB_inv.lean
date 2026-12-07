-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CellDecomp.cB_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:31:47.82224+00:00
-- url     : https://prove2.me/submissions/c16b5d25-dada-4658-892b-534777909316

import Mathlib
import Definitions.hex_29.hex_6d.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_HermitianCellMeasures_CellDefs
import Definitions.hex_c7.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaDecompositionUnitary
import Definitions.hex_6b.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContinuousLeviBlock
import Definitions.hex_30.hex_df.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PtMMapOfZero
import Theorems.hex_7b.hex_1c.Thm_GlobalTheory_CompanionTheory_CellDecomp_blk_one
import Theorems.hex_62.hex_09.Thm_P2M_GlobalTheory_CompanionTheory_CellDecomp_mat_one__893ec8173ea0
import Theorems.hex_61.hex_0f.Thm_GlobalTheory_CompanionTheory_CellDecomp_cB_mul
import Theorems.hex_6d.hex_89.Thm_GlobalTheory_CompanionTheory_CellDecomp_dB_mul
import Theorems.hex_00.hex_f4.Thm_GlobalTheory_CompanionTheory_CellDecomp_cB_of
import Theorems.hex_ae.hex_79.Thm_GlobalTheory_CompanionTheory_CellDecomp_dB_of
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.Cell
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CellDecomp
variable {D : D7} {n : ℕ}
namespace GlobalTheory.CompanionTheory.CellDecomp
theorem _root_.solution {q : G D n} (h : cB q = 0) : cB q⁻¹ = 0 := by
  have h1 : mat (1 : G D n) = blk4 1 0 0 1 := by rw [mat_one', blk_one]
  have c1 := cB_mul q q⁻¹
  have d1 := dB_mul q q⁻¹
  rw [mul_inv_cancel, cB_of h1, h, zero_mul, zero_add] at c1
  rw [mul_inv_cancel, dB_of h1, h, zero_mul, zero_add] at d1
  have d2 : dB q⁻¹ * dB q = 1 := mul_eq_one_comm.1 d1.symm
  calc cB q⁻¹ = (dB q⁻¹ * dB q) * cB q⁻¹ := by rw [d2, one_mul]
    _ = 0 := by rw [Matrix.mul_assoc, ← c1, mul_zero]
end GlobalTheory.CompanionTheory.CellDecomp
