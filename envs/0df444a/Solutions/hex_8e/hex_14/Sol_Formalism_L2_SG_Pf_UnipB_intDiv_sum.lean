-- Prove2me | solution 1 for Formalism.L2.SG.Pf.UnipB.intDiv_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T14:32:32.81716+00:00
-- url     : https://prove2.me/submissions/6722f9b5-0ca6-4e0a-9502-b440856d0379

import Mathlib
import Definitions.hex_8d.hex_6d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipReal
import Definitions.hex_09.hex_29.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipRat
import Theorems.hex_20.hex_8e.Thm_Formalism_L2_SG_Pf_UnipB_intDiv_zero
import Theorems.hex_38.hex_4f.Thm_Formalism_L2_SG_Pf_UnipB_intDiv_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open scoped Classical TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.UnipB
open Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.L2.SG.Pf.Unip
variable {E : Type*} [Field E] [NumberField E] [StarRing E]
variable {α β γ : Type*} [Fintype β]
namespace Formalism.L2.SG.Pf.UnipB
theorem _root_.solution {ι : Type*} {s : Finset ι} {c : ℕ} {M : ι → Matrix α β E} (h : ∀ i ∈ s, IntDiv c (M i)) :
    IntDiv c (∑ i ∈ s, M i) := by
  exact Finset.sum_induction _ (IntDiv c) (fun _ _ ha hb => intDiv_add ha hb) (intDiv_zero c) h
end Formalism.L2.SG.Pf.UnipB
