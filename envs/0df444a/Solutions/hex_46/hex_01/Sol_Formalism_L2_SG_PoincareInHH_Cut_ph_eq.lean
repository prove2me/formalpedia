-- Prove2me | solution 1 for Formalism.L2.SG.PoincareInHH.Cut.ph_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T06:21:13.107281+00:00
-- url     : https://prove2.me/submissions/5f406cc4-1078-4912-a551-041f09d6a2b6

import Mathlib
import Definitions.hex_4c.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_PoincareInHH
import Definitions.hex_a1.hex_fc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_WuDecay
import Definitions.hex_5f.hex_68.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHCut

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open scoped InnerProductSpace TensorProduct Classical ENNReal NNReal
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.L2.SG.PoincareInHH.Cut
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
namespace Formalism.L2.SG.PoincareInHH.Cut
theorem _root_.solution (hK : X.LevelSubgroupCharacter) (hWD : PhWellDef X u hK) (T : Cu X u hK) (y : X.B.I.GA) (n : X.B.I.Gf)
    (h : Hfin X u) (k : X.B.I.Gf) (hd : IsDec X u y.2 n h k) :
    Ph X u hK T y = phVal X u hK T y.1 n h k := by
  have hex : ∃ n h k, IsDec X u y.2 n h k := ⟨n, h, k, hd⟩
  rw [Ph, dif_pos hex]
  exact hWD T y.1 y.2 _ n _ k _ h hex.choose_spec.choose_spec.choose_spec hd
end Formalism.L2.SG.PoincareInHH.Cut
