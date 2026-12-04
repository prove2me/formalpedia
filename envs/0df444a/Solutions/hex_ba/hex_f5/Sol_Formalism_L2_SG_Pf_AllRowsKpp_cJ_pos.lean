-- Prove2me | solution 1 for Formalism.L2.SG.Pf.AllRowsKpp.cJ_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T03:10:51.431022+00:00
-- url     : https://prove2.me/submissions/2e736032-db9b-460b-9f65-569befd75e43

import Mathlib
import Definitions.hex_16.hex_08.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsFin
import Definitions.hex_cc.hex_16.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_DstarIdxPf
import Definitions.hex_a0.hex_1a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsKpp
import Theorems.hex_5e.hex_83.Thm_Formalism_L2_SG_Pf_AllRowsKpp_jPred_iff
import Theorems.hex_98.hex_af.Thm_Formalism_L2_SG_Pf_AllRowsKpp_r_eq
import Theorems.hex_8f.hex_b9.Thm_Formalism_L2_SG_Pf_AllRowsKpp_jPred_one
import Theorems.hex_a1.hex_94.Thm_Formalism_BasicNotions_Ranks_r_eq
import Theorems.hex_da.hex_74.Thm_Formalism_L2_SG_Pf_LatDictZ_Z5_val_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AllRowsKpp
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.ArithmeticCylinders Formalism.L2.SG.HidaSetting Formalism.L2.SG.AllRowsOf Formalism.L2.SG.Pf.AllRowsRhoX
  Formalism.L2.SG.Pf.AllRowsFin
variable {D : D7}
namespace Formalism.L2.SG.Pf.AllRowsKpp
theorem _root_.solution (D : D7) (k : Fin 2) : 0 < cJ D (D.host.g k) := by
  unfold cJ
  have : Nonempty {A : GL (Fin D.R.r) (ZMod (D.host.g k)) // Formalism.MainNotions.StandardLattice.IsRowLev D.R.k (D.R.m / 2 - 1)
      (A : Matrix (Fin D.R.r) (Fin D.R.r) (ZMod (D.host.g k)))} :=
    ⟨⟨1, (jPred_iff _ _ (r_eq D) _).1 (by rw [Units.val_one]; exact jPred_one _ _)⟩⟩
  exact Nat.card_pos
end Formalism.L2.SG.Pf.AllRowsKpp
