-- Prove2me | solution 1 for GlobalTheory.WtInterlace.weights_top_grid
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:43:38.697108+00:00
-- url     : https://prove2.me/submissions/3a12390a-4ab6-403a-84ce-37c3992a8362

import Mathlib
import Definitions.hex_0f.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCO
import Definitions.hex_82.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BplusOfEquivariant
import Definitions.hex_1c.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HighestWeightBelow
import Definitions.hex_3c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightsTopGrid
import Theorems.hex_9d.hex_89.Thm_GlobalTheory_ChiGrid_GridData_isV
import Theorems.hex_0f.hex_5e.Thm_GlobalTheory_ChiGrid_colY_m
import Theorems.hex_27.hex_fa.Thm_GlobalTheory_FunObj_isHC_grid
import Theorems.hex_99.hex_cf.Thm_GlobalTheory_FunObj_isHC_top
import Theorems.hex_fc.hex_dd.Thm_GlobalTheory_FunObj_rankV_pos
import Theorems.hex_38.hex_2d.Thm_GlobalTheory_WtInterlace_good_top_grid
import Theorems.hex_f4.hex_3f.Thm_GlobalTheory_WtInterlace_half_mem_parD
import Theorems.hex_2f.hex_83.Thm_GlobalTheory_WtInterlace_interlace_wtOf
import Theorems.hex_79.hex_0e.Thm_GlobalTheory_WtInterlace_low_mem_weightX
import Theorems.hex_e1.hex_2e.Thm_GlobalTheory_WtInterlace_min_parD
import Theorems.hex_84.hex_4e.Thm_GlobalTheory_WtInterlace_min_weightX
import Theorems.hex_44.hex_83.Thm_GlobalTheory_WtInterlace_sameShift_wtOf
import Theorems.hex_e8.hex_8a.Thm_GlobalTheory_WtInterlace_strictInterlace_of_good
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MvPolynomial
open scoped TensorProduct nonZeroDivisors
open GlobalTheory.SignedHC GlobalTheory.ChiGrid Formalism.L2.DIV Formalism.L2.Ker
namespace GlobalTheory.FunObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Final
open Finset
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} (G : ChiGrid.GridData L sc)
end Final
end GlobalTheory.FunObj
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MvPolynomial
open scoped TensorProduct nonZeroDivisors
open GlobalTheory.SignedHC GlobalTheory.ChiGrid Formalism.L2.DIV Formalism.L2.Ker
namespace GlobalTheory.FunObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Final
open Finset
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} (G : ChiGrid.GridData L sc)
end Final
end GlobalTheory.FunObj
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Finset
namespace GlobalTheory.SignedHC
end GlobalTheory.SignedHC
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Finset
namespace GlobalTheory.SignedHC
end GlobalTheory.SignedHC
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Finset
namespace GlobalTheory.SignedHC
end GlobalTheory.SignedHC
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Finset
namespace GlobalTheory.SignedHC
end GlobalTheory.SignedHC
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Finset
namespace GlobalTheory.SignedHC
end GlobalTheory.SignedHC
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Finset
namespace GlobalTheory.SignedHC
end GlobalTheory.SignedHC
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Finset
namespace GlobalTheory.SignedHC
end GlobalTheory.SignedHC
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MeasureTheory
open scoped TensorProduct nonZeroDivisors ComplexOrder
open GlobalTheory.FunObj GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StepData GlobalTheory.StdFrames Formalism.L2.Host Formalism.L2.DIV ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField GlobalTheory.FunObj.borelKw GlobalTheory.FunObj.borelSpaceKw
open GlobalTheory GlobalTheory.WtInterlace
open Finset GlobalTheory.SignedHC GlobalTheory.FunObj GlobalTheory.ChiGrid
theorem solution : ∀ {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} (G : GridData L sc) (τ : D.what₂.Tau),
    Formalism.L2.Col.Br.Interlace G.sp.topDec.rank.symm (wt G (.top D.R.m) τ) (listedWt G (.grid D.R.m D.R.m) τ) ∧
      Formalism.L2.Col.Br.SameShift (wt G (.top D.R.m) τ) (listedWt G (.grid D.R.m D.R.m) τ) := by
  intro D T L sc G τ
  have r0 := rank_top G (j := D.R.m) le_rfl
  have r1 := rank_grid G (i := D.R.m) le_rfl
  have h0 := isHC_top D sc.cGap τ (j := D.R.m) le_rfl r0
  have h1 := isHC_grid D sc.cGap τ (i := D.R.m) le_rfl r1
  have hA := h0.1.card_entries.trans h0.2.1
  have hB := h1.1.card_entries.trans h1.2.1
  have eA : entries (Node.par D sc.cGap (.top D.R.m) τ) = (num D sc.cGap τ).weightX D.R.m := entries_plus _
  have eB : entries (Node.par D sc.cGap (.grid D.R.m D.R.m) τ) = entries ((num D sc.cGap τ).parD D.R.m D.R.m) := by
    have : entries (Node.par D sc.cGap (.grid D.R.m D.R.m) τ) =
        entries (shift (if Odd (D.R.m + D.R.m) then -(1 / 2) else 0) ((num D sc.cGap τ).parD D.R.m (num D sc.cGap τ).m)) := rfl
    rw [this, if_neg (by rw [Nat.odd_iff]; omega), shift_zero]
    rfl
  have hSI : StrictInterlace (entries (Node.par D sc.cGap (.top D.R.m) τ))
      (entries (Node.par D sc.cGap (.grid D.R.m D.R.m) τ)) := by
    rw [eA, eB]; exact strictInterlace_of_good (good_top_grid D sc.cGap τ)
  have hn : 0 < (G.V (.grid D.R.m D.R.m)).rank := by rw [r1]; exact rankV_pos D _ _
  refine ⟨interlace_wtOf G.sp.topDec.rank.symm hA hB h0.2.2 h1.2.2 hSI,
    sameShift_wtOf G.sp.topDec.rank.symm hn hA hB h0.2.2 h1.2.2
      (x := -((num D sc.cGap τ).e D.R.m : ℚ) - (D.R.t : ℚ) / 2) ?_ ?_ ?_ ?_⟩
  · rw [eA]; exact low_mem_weightX D sc.cGap τ
  · rw [eA]; exact fun y hy => min_weightX D sc.cGap τ hy
  · rw [eB]; exact half_mem_parD D sc.cGap τ
  · rw [eB]; exact fun y hy => min_parD D sc.cGap τ hy
