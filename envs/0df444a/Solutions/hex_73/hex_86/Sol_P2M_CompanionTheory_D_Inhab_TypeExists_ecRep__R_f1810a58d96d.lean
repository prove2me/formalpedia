-- Prove2me | solution 1 for P2M_CompanionTheory_D_Inhab_TypeExists_ecRep__R_f1810a58d96d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:11:38.493855+00:00
-- url     : https://prove2.me/submissions/fc046caf-4e60-4313-81fc-30bd602016e1

import Definitions.hex_ae.hex_63.Def_CompanionTheory_HarishChandraModules_NonemptyRepresentations_HWRepD
import Definitions.hex_85.hex_35.Def_CompanionTheory_HarishChandraModules_NonemptyRepresentations_TypeHW
import Definitions.hex_39.hex_dc.Def_CompanionTheory_HarishChandraModules_NonemptyRepresentations_ExpEntry
import Definitions.hex_f6.hex_5e.Def_CompanionTheory_HarishChandraModules_NonemptyRepresentations_TypeExists
import Theorems.hex_23.hex_c0.Thm_CompanionTheory_D_Inhab_TypeExists_fm_add
import Theorems.hex_89.hex_7d.Thm_CompanionTheory_D_Inhab_TypeExists_fm_smul
import Theorems.hex_ce.hex_e0.Thm_P2M_CompanionTheory_D_Inhab_TypeExists_dRep__R_c437c2c597b9
import Theorems.hex_b1.hex_a6.Thm_CompanionTheory_D_Inhab_TypeExists_hpart_sum
import Theorems.hex_db.hex_0c.Thm_CompanionTheory_D_Inhab_HWRep_D_add
import Theorems.hex_fa.hex_6d.Thm_CompanionTheory_D_Inhab_HWRep_D_smul
import Theorems.hex_54.hex_2a.Thm_QnYLeibnizW_hpart_sum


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
variable {ν : Fin k → ℤ} (R : HWRep k ν)
namespace CompanionTheory.D.Inhab.TypeExists
theorem _root_.solution (hB : IsFrameOf k r [z] B) (Z : Mx k r) (v : EuclideanSpace ℂ R.I) :
    EcRep (Hpk k r) (πR R B) Z v = WithLp.toLp 2 (R.D (fm B Z) *ᵥ v.ofLp) := by
  conv_rhs => rw [← hpart_sum (Hpk k r) Z, fm_add, fm_smul, R.D_add, R.D_smul, Matrix.add_mulVec, Matrix.smul_mulVec]
  rw [EcRep, dRep_πR R hB, dRep_πR R hB]
  rfl
end CompanionTheory.D.Inhab.TypeExists
