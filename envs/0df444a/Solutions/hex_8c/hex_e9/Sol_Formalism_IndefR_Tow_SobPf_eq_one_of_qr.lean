-- Prove2me | solution 1 for Formalism.IndefR.Tow.SobPf.eq_one_of_qr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T15:25:40.971614+00:00
-- url     : https://prove2.me/submissions/37290b7a-75c4-4362-ab3c-df21c1b363bd

import Definitions.hex_75.hex_12.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_ArvOSobPfK
import Definitions.hex_92.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_ArvOSobPfAs
import Definitions.hex_7a.hex_40.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_ArvOSobPfKer

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.IndefR.Datum Matrix MeasureTheory Topology Filter
open Formalism Formalism.IndefR Formalism.IndefR.Tow Formalism.IndefR.Tow.SobPf
variable {n : ℕ}
namespace Formalism.IndefR.Tow.SobPf
theorem _root_.solution (k : Fin n → Fin n → ℂ) (h : qr k = 0) : k = Matrix.of.symm (1 : Matrix (Fin n) (Fin n) ℂ) := by

  unfold qr at h
  funext a j
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun a _ => Finset.sum_nonneg fun j _ => sq_nonneg _)).1 h a (Finset.mem_univ a)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).1 h1 j (Finset.mem_univ j)
  have h3 : k a j = (1 : Matrix (Fin n) (Fin n) ℂ) a j := by
    have h4 : ‖k a j - (1 : Matrix (Fin n) (Fin n) ℂ) a j‖ = 0 := by
      rwa [sq_eq_zero_iff] at h2
    exact sub_eq_zero.1 (norm_eq_zero.1 h4)
  exact h3
end Formalism.IndefR.Tow.SobPf
