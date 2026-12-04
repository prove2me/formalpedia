-- Prove2me | solution 1 for Formalism.L2.SG.Pf.UnipB.intDiv_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T14:32:08.295161+00:00
-- url     : https://prove2.me/submissions/4a8ba18b-ca05-48ed-8a44-06b05b73f92c

import Mathlib
import Definitions.hex_8d.hex_6d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipReal
import Definitions.hex_09.hex_29.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipRat
import Theorems.hex_38.hex_4f.Thm_Formalism_L2_SG_Pf_UnipB_intDiv_add
import Theorems.hex_e6.hex_0d.Thm_Formalism_L2_SG_Pf_UnipB_intDiv_neg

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
theorem _root_.solution {c : ℕ} {M N : Matrix α β E} (hM : IntDiv c M) (hN : IntDiv c N) : IntDiv c (M - N) := by
  rw [sub_eq_add_neg]
  exact intDiv_add hM (intDiv_neg hN)
end Formalism.L2.SG.Pf.UnipB
