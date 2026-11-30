-- Prove2me | solution 1 for P2M_CompanionTheory_D_Inhab_TypeExists__R_isRepW_f9370f75e33e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T16:36:26.513786+00:00
-- url     : https://prove2.me/submissions/44fd7aca-0eab-4fb8-b235-00435e78ce51

import Definitions.hex_ae.hex_63.Def_CompanionTheory_HarishChandraModules_NonemptyRepresentations_HWRepD
import Definitions.hex_85.hex_35.Def_CompanionTheory_HarishChandraModules_NonemptyRepresentations_TypeHW
import Definitions.hex_39.hex_dc.Def_CompanionTheory_HarishChandraModules_NonemptyRepresentations_ExpEntry
import Definitions.hex_f6.hex_5e.Def_CompanionTheory_HarishChandraModules_NonemptyRepresentations_TypeExists
import Theorems.hex_8f.hex_b5.Thm_CompanionTheory_D_Inhab_TypeExists_continuous_fm
import Theorems.hex_94.hex_29.Thm_CompanionTheory_D_Inhab_TypeExists_fm_one
import Theorems.hex_22.hex_0f.Thm_CompanionTheory_D_Inhab_TypeExists_fm_mul
import Theorems.hex_85.hex_05.Thm_CompanionTheory_D_Inhab_TypeExists_fm_unitary
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp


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
theorem _root_.solution (hz : inWb k r z) (hT : 0 < Tz k r z) (hB : IsFrameOf k r [z] B) : IsRepW k r z (πR R B) := by
  refine ⟨⟨?_, fun a _ b hb => ?_⟩, ?_⟩
  · rw [πR, fm_one hB, R.map_one, map_one]
  · rw [πR, fm_mul hz hT hB a hb, R.map_mul, map_mul]; rfl
  · have h1 : ContinuousOn (fun g : Mx k r => R.ρ (fm B g)) (UWset k r z) := by
      refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => fun g hg => ?_
      have hd : (Matrix.of (fm B g : Fin k → Fin k → ℂ)).det ≠ 0 := by
        intro h0
        have := congrArg Matrix.det (fm_unitary hz hT hB hg)
        rw [Matrix.det_mul] at this
        have h0' : (fm B g).det = 0 := h0
        simp [h0'] at this
      exact ((R.diff _ hd i j).continuousAt.comp (f := fm B) (continuous_fm B).continuousAt).continuousWithinAt
    have h2 : Continuous (fun M : Matrix R.I R.I ℂ => Matrix.toEuclideanCLM (n := R.I) (𝕜 := ℂ) M) :=
      LinearMap.continuous_of_finiteDimensional
        (Matrix.toEuclideanCLM (n := R.I) (𝕜 := ℂ)).toAlgEquiv.toLinearMap
    exact h2.comp_continuousOn h1
end CompanionTheory.D.Inhab.TypeExists
