-- Prove2me | solution 2 for GlobalTheory.Tow.isLevDat_base
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:33:02.983206+00:00
-- url     : https://prove2.me/submissions/6576fdf4-1118-4796-aef5-688c819751dd

import Mathlib
import Definitions.hex_4b.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CompIntField
import Definitions.hex_1e.hex_52.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsLevDatHalfLatInd
import Theorems.hex_0f.hex_d8.Thm_GlobalTheory_Tow_isLevDat_halfLatInd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta IsDedekindDomain NumberField Formalism.IndefR.Datum Formalism.IndefR.Lev Formalism.IndefR.NX
open scoped TensorProduct
open Classical
open GlobalTheory GlobalTheory.Tow
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.Tow
theorem _root_.solution (E : ExpSet D) (N : ℕ) : IsLevDat E N E.e0 (halfLatInd E E.e0) :=
  isLevDat_halfLatInd ∅ (fun _ h => absurd h (Finset.notMem_empty _)) (by rw [Finset.union_empty]; exact E.idempotent_sum)
end GlobalTheory.Tow
