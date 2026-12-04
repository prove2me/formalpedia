-- Prove2me | solution 1 for GlobalTheory.ParHeckeSource.val_nmat_mul_dg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T23:10:49.829824+00:00
-- url     : https://prove2.me/submissions/4a588a64-7b64-4410-b986-ed104daa3844

import Mathlib
import Definitions.hex_90.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCoType
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_f1.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParahoricDatumEigenvectorTwoBlockParahoric
import Definitions.hex_c5.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LowerDiagonalBlockAsGLMemIntegralGeneralLinear
import Theorems.hex_4b.hex_26.Thm_GlobalTheory_ParHeckeSource_mul_fromBlocks_diag
import Theorems.hex_b6.hex_01.Thm_GlobalTheory_ParHeckeSource_fromBlocks_unip_mul
import Theorems.hex_e0.hex_7c.Thm_GlobalTheory_ParHeckeSource_val_dg
import Theorems.hex_f0.hex_52.Thm_GlobalTheory_ParHeckeSource_val_nmat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Doubling GlobalTheory.GLDoubling GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection GlobalTheory.ZonalCellDecomposition GlobalTheory.SatakeBound GlobalTheory.ParHecke
noncomputable section
open GlobalTheory GlobalTheory.ParHeckeSource
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {A D : Type} [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D]
namespace GlobalTheory.ParHeckeSource
theorem _root_.solution (u : Matrix A D k) (j : GL (A ⊕ D) k) (T : GL D k) :
    (nmat u * j * dg A T).val = fromBlocks (nmat u * j).val.toBlocks₁₁ ((nmat u * j).val.toBlocks₁₂ * T.val)
      j.val.toBlocks₂₁ (j.val.toBlocks₂₂ * T.val) := by
  rw [Units.val_mul (nmat u * j), val_dg, mul_fromBlocks_diag]
  have h : (nmat u * j).val = fromBlocks (j.val.toBlocks₁₁ + u * j.val.toBlocks₂₁)
      (j.val.toBlocks₁₂ + u * j.val.toBlocks₂₂) j.val.toBlocks₂₁ j.val.toBlocks₂₂ := by
    rw [Units.val_mul, val_nmat]; exact fromBlocks_unip_mul u j.val
  have h21 : (nmat u * j).val.toBlocks₂₁ = j.val.toBlocks₂₁ := by rw [h, toBlocks_fromBlocks₂₁]
  have h22 : (nmat u * j).val.toBlocks₂₂ = j.val.toBlocks₂₂ := by rw [h, toBlocks_fromBlocks₂₂]
  rw [h21, h22]
end GlobalTheory.ParHeckeSource
