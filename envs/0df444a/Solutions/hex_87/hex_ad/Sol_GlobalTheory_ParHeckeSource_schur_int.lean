-- Prove2me | solution 1 for GlobalTheory.ParHeckeSource.schur_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T21:45:31.190977+00:00
-- url     : https://prove2.me/submissions/7f1f9c6f-af8d-4210-9586-21e6721fdf95

import Mathlib
import Definitions.hex_90.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCoType
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_f1.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParahoricDatumEigenvectorTwoBlockParahoric
import Definitions.hex_c5.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LowerDiagonalBlockAsGLMemIntegralGeneralLinear
import Theorems.hex_e1.hex_11.Thm_GlobalTheory_ParHeckeSource_isIntM_mul
import Theorems.hex_98.hex_f6.Thm_GlobalTheory_ParHeckeSource_isIntM_sub
import Theorems.hex_ed.hex_81.Thm_GlobalTheory_ParHeckeSource_isIntM_toBlocks
import Theorems.hex_91.hex_1c.Thm_GlobalTheory_ParHeckeSource_isIntM_inv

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
variable {A D D' : Type} [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D] [Fintype D'] [DecidableEq D']
namespace GlobalTheory.ParHeckeSource
theorem _root_.solution {x : Matrix (A ⊕ D') (A ⊕ D) k} (hx : InSupp x) : IsIntM (schur x) := by
  obtain ⟨i11, i12, i21, i22⟩ := isIntM_toBlocks (show IsIntM x from hx.1)
  exact isIntM_sub i22 (isIntM_mul (isIntM_mul i21 (isIntM_inv i11 hx.2.1)) i12)
end GlobalTheory.ParHeckeSource
