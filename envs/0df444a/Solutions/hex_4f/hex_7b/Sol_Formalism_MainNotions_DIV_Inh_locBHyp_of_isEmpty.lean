-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Inh.locBHyp_of_isEmpty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T15:56:56.035727+00:00
-- url     : https://prove2.me/submissions/cd2d018c-95c7-4598-a9ba-49a15bfad998

import Definitions.hex_09.hex_6e.Def_Formalism_SharpRestriction_Divisibility_BoundaryLocalData
import Definitions.hex_8b.hex_e2.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_NonemptyBoundaryLocalIff
import Theorems.hex_3f.hex_75.Thm_Formalism_MainNotions_ModuliIntegralCharts_Loc_dP_le
import Theorems.hex_49.hex_3b.Thm_Formalism_MainNotions_ModuliIntegralCharts_Prov_dP_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Inh
open Formalism.BasicNotions NumberField Formalism.MainNotions
namespace Formalism.MainNotions.DIV.Inh
theorem _root_.solution (D : D7) {r j p : ℕ} (L : ModuliIntegralCharts.Loc D r j p) (hP : ∀ Z, IsEmpty (L.Pt Z))
    (O : L.Sh L.Xm) (hO : L.IsInv O) (hk : L.IsInv L.piPP → ∀ c, L.IsInv (L.keySh c)) : LocBHyp D L where
  be_val := fun Z y => (hP Z).elim y
  psiV_val := fun Z y => (hP Z).elim y
  oX := ⟨O, hO, fun _ _ => ⟨0, fun y => (hP _).elim y⟩⟩
  keySh_inv := hk
  dP_le := fun y => (hP _).elim y
  th_ne := fun y => (hP _).elim y
  intJet_free := fun y => (hP _).elim y
end Formalism.MainNotions.DIV.Inh
