-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NormalFormRelations.loc_nfs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T19:06:02.689811+00:00
-- url     : https://prove2.me/submissions/9b90ce57-284c-43fb-8b52-918a0ca2669a

import Definitions.hex_70.hex_fc.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_NFModel
import Definitions.hex_5d.hex_fc.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_ModelLoc
import Theorems.hex_43.hex_d1.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_loc_fns
import Theorems.hex_80.hex_0b.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_loc_hat
import Theorems.hex_df.hex_91.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_loc_BB
import Theorems.hex_62.hex_8c.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_cDi


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NormalFormRelations
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr
noncomputable section
variable {P : M.Par}
variable {L : LevelData (MA.A P (MA.DQ P)) P.r}
namespace Formalism.FourierDecayAlt.P.NormalFormRelations
theorem _root_.solution (hM : MA.IsModelLevel P (MA.DQ P) L) {n : ℕ} {x : MA.A P (MA.DQ P)}
    (hx : x ∈ NFs L (BB P L) (L.Di ^ n) n) : x ∈ locAlg P := by
  refine (Submodule.span_le (p := Subalgebra.toSubmodule (locAlg P))).2 ?_ hx
  rintro y ⟨b, hb, h, -, hh, rfl⟩
  show _ ∈ locAlg P
  exact mul_mem (mul_mem (loc_BB hM hb) (pow_mem (loc_fns hM (cDi L)) n))
    (list_prod_mem fun a ha => loc_hat hM (hh a ha))
end Formalism.FourierDecayAlt.P.NormalFormRelations
