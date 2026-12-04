-- Prove2me | solution 1 for Formalism.L2.Fam.ThC.uTri_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:47:00.674486+00:00
-- url     : https://prove2.me/submissions/12ed51a5-1d0b-459d-82b6-748a27e749ef

import Definitions.hex_9d.hex_9f.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCG
import Definitions.hex_18.hex_13.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCR
import Definitions.hex_50.hex_25.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCN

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
theorem _root_.solution {T : Matrix (Fin ρ) (Fin ρ) R} (h1 : ∀ j i, i < j → T j i = 0) (h2 : ∀ i, T i i = 1) : UTri T := by
  intro j i e
  rcases e.lt_or_eq with e | rfl
  · rw [Matrix.sub_apply, Matrix.one_apply_ne e.ne', sub_zero, h1 j i e]
  · rw [Matrix.sub_apply, Matrix.one_apply_eq, h2, sub_self]
end Formalism.L2.Fam.ThC
