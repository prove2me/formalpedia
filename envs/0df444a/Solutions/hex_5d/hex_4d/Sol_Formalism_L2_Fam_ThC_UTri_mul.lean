-- Prove2me | solution 1 for Formalism.L2.Fam.ThC.UTri.mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:57:22.013486+00:00
-- url     : https://prove2.me/submissions/99744d13-1604-4461-9da7-69ec6a32971a

import Definitions.hex_9d.hex_9f.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCG
import Definitions.hex_18.hex_13.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCR
import Definitions.hex_50.hex_25.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCN
import Theorems.hex_c1.hex_22.Thm_Formalism_L2_Fam_ThC_UTri_low
import Theorems.hex_75.hex_2a.Thm_Formalism_L2_Fam_ThC_UTri_diag
import Theorems.hex_88.hex_32.Thm_Formalism_L2_Fam_ThC_uTri_of
import Theorems.hex_40.hex_d8.Thm_Formalism_L2_Fam_ThC_tri_diag

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ContDiff
open Formalism Formalism.L2 Formalism.L2.Fam Formalism.L2.Fam.ThC
open Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {R : Type} [CommRing R] {ρ : ℕ}
namespace Formalism.L2.Fam.ThC
namespace UTri
theorem _root_.solution {T W : Matrix (Fin ρ) (Fin ρ) R} (h : UTri T) (h' : UTri W) : UTri (T * W) := by
  refine uTri_of (fun j i e => ?_) fun i => by rw [tri_diag (fun _ _ => h.low) (fun _ _ => h'.low), h.diag, h'.diag, one_mul]
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  rcases lt_or_ge k j with a | a
  · rw [h.low a, zero_mul]
  · rw [h'.low (lt_of_lt_of_le e a), mul_zero]
end UTri
end Formalism.L2.Fam.ThC
