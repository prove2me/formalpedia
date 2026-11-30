-- Prove2me | solution 1 for GlobalTheory.CartanDom.KO_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T23:01:24.780189+00:00
-- url     : https://prove2.me/submissions/f002f207-20ae-478b-9535-802a44ea92b0

import Mathlib
import Definitions.hex_90.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCoType
import Definitions.hex_a7.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CardValLt
import Definitions.hex_43.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CartanDecompositionDominanceLocalField
import Theorems.hex_21.hex_aa.Thm_GlobalTheory_CartanDom_val_det_le_one
import Theorems.hex_08.hex_8b.Thm_GlobalTheory_CartanDom_KO_int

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
open GlobalTheory GlobalTheory.CartanDom
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.CartanDom
theorem _root_.solution {m : Type} [Fintype m] [DecidableEq m] {κ : GL m k} (hκ : κ ∈ KO k m) :
    valuation k κ.1.det = 1 := by
  have h1 := val_det_le_one _ (KO_int hκ)
  have h2 := val_det_le_one _ (KO_int (inv_mem hκ))
  have h3 : valuation k κ.1.det * valuation k (κ⁻¹).1.det = 1 := by
    rw [← map_mul, ← det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, det_one, map_one]
  by_contra hne
  have hlt : valuation k κ.1.det < 1 := lt_of_le_of_ne h1 hne
  have : valuation k κ.1.det * valuation k (κ⁻¹).1.det < 1 := lt_of_le_of_lt (mul_le_of_le_one_right' h2) hlt
  rw [h3] at this
  exact lt_irrefl _ this
end GlobalTheory.CartanDom
