-- Prove2me | solution 1 for Formalism.MainNotions.S.Inh.amp_interlace_P
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:44:31.226248+00:00
-- url     : https://prove2.me/submissions/7a649190-ada4-45a4-b652-4d35ef8f909a

import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_27.hex_ea.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_AmpTensorDSdNonemptyOfSubsingleton
import Theorems.hex_ac.hex_6a.Thm_Formalism_MainNotions_S_Inh_amp_lamS_lo
import Theorems.hex_2c.hex_12.Thm_Formalism_MainNotions_S_Inh_amp_lamS_hi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ENNReal
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Inh
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB
namespace Formalism.MainNotions.S.Inh
theorem _root_.solution (R : Ranks) (P : HCParam R) :
    InterlaceS (by omega) (fun i => ((P.u i : ℚ) : ℝ)) (lamSH R P) := by
  have hk := R.m_add_three_le_k
  have hm := R.two_le_m
  have hd := dimS_eq R
  have hr : R.r = R.k + R.m - 1 := rfl
  refine ⟨fun i hi => ?_, fun h => ?_⟩
  · have e : lamSH R P ⟨i, by omega⟩ = (P.v ⟨i, by omega⟩ : ℝ) :=
      amp_lamS_lo R P (Fin.cast (dimS_eq R) ⟨i, by omega⟩) (show i < R.k - 1 by omega)
    rw [e]
    have c1 : ((P.v ⟨i, by omega⟩ : ℚ) : ℝ) < ((P.u ⟨i, by omega⟩ : ℚ) : ℝ) := by
      exact_mod_cast P.u_gt_v ⟨i, by omega⟩
    have c2 : ((P.u ⟨i + 1, hi⟩ : ℚ) : ℝ) < ((P.v ⟨i, by omega⟩ : ℚ) : ℝ) := by
      exact_mod_cast P.v_gt_u ⟨i, by omega⟩
    exact ⟨c1, c2⟩
  · have e : lamSH R P ⟨R.k - 1, by omega⟩ = -(P.b ⟨R.k - 1 - (R.k - 1), by omega⟩ : ℝ) :=
      amp_lamS_hi R P (Fin.cast (dimS_eq R) ⟨R.k - 1, by omega⟩) (show ¬ R.k - 1 < R.k - 1 by omega)
        (show R.k - 1 - (R.k - 1) < R.m by omega)
    have e0 : P.b ⟨R.k - 1 - (R.k - 1), by omega⟩ = P.b ⟨0, by omega⟩ :=
      congrArg P.b (Fin.ext (show R.k - 1 - (R.k - 1) = 0 by omega))
    rw [e, e0]
    have c3 : -((P.b ⟨0, by omega⟩ : ℚ) : ℝ) < ((P.u ⟨R.k - 1, by omega⟩ : ℚ) : ℝ) := by
      exact_mod_cast P.u_last_gt (by omega) (by omega)
    exact c3
end Formalism.MainNotions.S.Inh
