-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CellDecomp.assemble
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:33:39.870171+00:00
-- url     : https://prove2.me/submissions/171b6463-e45b-41dc-89ef-045ce1050a3c

import Mathlib
import Definitions.hex_29.hex_6d.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_HermitianCellMeasures_CellDefs
import Definitions.hex_c7.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaDecompositionUnitary
import Definitions.hex_6b.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContinuousLeviBlock
import Definitions.hex_30.hex_df.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PtMMapOfZero
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_16.hex_14.Thm_GlobalTheory_FinWeilO_IsLatRep_comm
import Theorems.hex_26.hex_08.Thm_GlobalTheory_FinWeil_IsHeis_comm
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_08.hex_e4.Thm_GlobalTheory_SmGL_IsProductIso_comm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_d4.hex_72.Thm_ReciprocityTheory_L2DbarEstimates_E_comm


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
variable {Γ : Type} [Group Γ]
namespace GlobalTheory.CompanionTheory.CellDecomp
theorem _root_.solution (A B : Γ →* Γ) (comm : ∀ x y, A x * B y = B y * A x) (hAB : ∀ x, A x * B x = x)
    {g q₀ k₀ w n : Γ} (hn : A n = n) (hg : g = q₀ * k₀) :
    g = A (g * (w * n)⁻¹) * B q₀ * (w * n) * B (w⁻¹ * k₀) := by
  have hh : w * n = A (w * n) * B w := by
    rw [map_mul, hn]
    calc w * n = A w * B w * n := by rw [hAB]
      _ = A w * (B w * A n) := by rw [mul_assoc, hn]
      _ = A w * n * B w := by rw [← comm, hn, mul_assoc]
  calc g = A g * B g := (hAB g).symm
    _ = A (g * (w * n)⁻¹) * A (w * n) * (B q₀ * B k₀) := by
        rw [← map_mul A, inv_mul_cancel_right, ← map_mul B, ← hg]
    _ = A (g * (w * n)⁻¹) * (B q₀ * A (w * n)) * B k₀ := by rw [← comm]; group
    _ = A (g * (w * n)⁻¹) * B q₀ * (A (w * n) * B w) * ((B w)⁻¹ * B k₀) := by group
    _ = A (g * (w * n)⁻¹) * B q₀ * (w * n) * B (w⁻¹ * k₀) := by rw [← hh, map_mul B, map_inv]
end GlobalTheory.CompanionTheory.CellDecomp
