-- Prove2me | solution 1 for Formalism.L2.Fam.ThC.UTri.sup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:57:40.082455+00:00
-- url     : https://prove2.me/submissions/f1cfab4c-c97a-4fae-9745-47ddb16e1a82

import Definitions.hex_9d.hex_9f.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCG
import Definitions.hex_18.hex_13.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCR
import Definitions.hex_50.hex_25.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCN
import Theorems.hex_c1.hex_22.Thm_Formalism_L2_Fam_ThC_UTri_low
import Theorems.hex_75.hex_2a.Thm_Formalism_L2_Fam_ThC_UTri_diag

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
theorem _root_.solution {T W : Matrix (Fin ρ) (Fin ρ) R} (h : UTri T) (h' : UTri W) {i j : Fin ρ} (e : j.1 = i.1 + 1) :
    (T * W) i j = T i j + W i j := by
  have hij : i ≠ j := fun a => by rw [a] at e; omega
  rw [Matrix.mul_apply, Finset.sum_eq_add i j hij, h.diag, h'.diag, one_mul, mul_one, add_comm]
  · intro k _ hk
    by_cases a : k < i
    · rw [h.low a, zero_mul]
    · have : j < k := by
        have h1 : k.1 ≠ i.1 := fun b => hk.1 (Fin.ext b)
        have h2 : k.1 ≠ j.1 := fun b => hk.2 (Fin.ext b)
        have h3 : ¬ k.1 < i.1 := a
        show j.1 < k.1
        omega
      rw [h'.low this, mul_zero]
  · exact fun h => absurd (Finset.mem_univ i) h
  · exact fun h => absurd (Finset.mem_univ j) h
end UTri
end Formalism.L2.Fam.ThC
