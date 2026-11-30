-- Prove2me | solution 1 for CompanionTheory.D.Inhab.TypeExists.fm_unitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T11:43:41.078712+00:00
-- url     : https://prove2.me/submissions/5b099b7a-79dd-4f5f-9c97-f8daac057013

import Definitions.hex_ae.hex_63.Def_CompanionTheory_HarishChandraModules_NonemptyRepresentations_HWRepD
import Definitions.hex_85.hex_35.Def_CompanionTheory_HarishChandraModules_NonemptyRepresentations_TypeHW
import Definitions.hex_39.hex_dc.Def_CompanionTheory_HarishChandraModules_NonemptyRepresentations_ExpEntry
import Definitions.hex_f6.hex_5e.Def_CompanionTheory_HarishChandraModules_NonemptyRepresentations_TypeExists
import Theorems.hex_05.hex_6b.Thm_CompanionTheory_D_Inhab_TypeExists_mulVec_frame
import Theorems.hex_c2.hex_fc.Thm_Formalism_FourierDecayAlt_P_HermitianFormSums_herm_rsum
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_c2.hex_d7.Thm_Formalism_FourierDecayAlt_P_Qx8_herm_UH
import Theorems.hex_26.hex_7a.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_herm_UH


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.Inhab CompanionTheory.D.Inhab.TypeExists
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr Formalism.FourierDecayAlt.P CompanionTheory.D.Inhab
variable {k r : ℕ}
variable {z : Fin (2 * r + k + 1) → ℂ} {B : Fin k → Fin (2 * r + k + 1) → ℂ}
namespace CompanionTheory.D.Inhab.TypeExists
theorem _root_.solution (hz : inWb k r z) (hT : 0 < Tz k r z) (hB : IsFrameOf k r [z] B) {h : Mx k r}
    (hh : h ∈ UWset k r z) : (fm B h)ᴴ * fm B h = 1 := by
  ext a b
  have e := Qx8.herm_UH hh.1 (B b) (B a)
  rw [hB.2.1, mulVec_frame hz hT hB hh a, HermitianFormSums.herm_rsum] at e
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [eq_comm (a := a), ← e]
  rfl
end CompanionTheory.D.Inhab.TypeExists
