-- Prove2me | solution 1 for GlobalTheory.SeeSaw.Sized.castP_bijective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T02:03:48.903877+00:00
-- url     : https://prove2.me/submissions/557f5607-d10b-419e-bf72-b45da36a93d7

import Mathlib
import Definitions.hex_a4.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_StabOrd
import Definitions.hex_6c.hex_af.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_OnFramesRdApply
import Theorems.hex_cf.hex_20.Thm_GlobalTheory_SeeSaw_Sized_castP_rank
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_09.hex_86.Thm_GlobalTheory_Doubling_HasIwasawa_fin


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option genSizeOfSpec false
set_option genInjectivity false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.KJInf Formalism.L2.Forms
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SeeSaw
variable {D : D7}
attribute [instance] ClsK.fin
attribute [instance] ClsT.fin
open GlobalTheory.SeeSaw.Sized
namespace GlobalTheory.SeeSaw.Sized
theorem _root_.solution {p q a b : ℕ} (hp : p = a) (hq : q = b) : Function.Bijective (castP (D := D) hp hq) := by
  subst hp; subst hq
  have : (castP (D := D) (rfl : p = p) (rfl : q = q) : _ → _) = id := funext castP_rank
  rw [this]; exact Function.bijective_id
end GlobalTheory.SeeSaw.Sized
