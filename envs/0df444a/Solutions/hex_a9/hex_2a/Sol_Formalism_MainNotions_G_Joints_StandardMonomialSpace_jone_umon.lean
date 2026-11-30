-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.StandardMonomialSpace.jone_umon
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:52:54.491223+00:00
-- url     : https://prove2.me/submissions/6e2cccf3-4cde-4828-a45a-e9e0bf75270f

import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
import Theorems.hex_5f.hex_7d.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_jone_stable
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints Formalism.MainNotions.G.Joints.StandardMonomialSpace
open Formalism.MainNotions.G
open Formalism.MainNotions.CovariantDegrees
variable {Fd : Type} [Field Fd] {N m k : ℕ}
namespace Formalism.MainNotions.G.Joints.StandardMonomialSpace
theorem _root_.solution (LL : Letters (Fin N)) (S : Set (Fin N)) (e : Fin m → Fin k) (t : ℤ)
    (u : Module.End Fd (MvPolynomial (Fin N × Fin k) Fd)) (hu : u ∈ Umon (glOpsE Fd LL S e)) :
    ∀ y : MvPolynomial (Fin N × Fin k) Fd, y.IsWeightedHomogeneous (jone_w LL S e) t →
      (u y).IsWeightedHomogeneous (jone_w LL S e) t := by
  unfold Umon at hu
  induction hu using Submonoid.closure_induction with
  | mem u hu =>
    obtain ⟨ab, rfl⟩ := hu
    exact fun y hy => jone_stable LL S e _ _ y t hy
  | one => exact fun y hy => hy
  | mul u1 u2 _ _ h1 h2 => exact fun y hy => h1 _ (h2 y hy)
end Formalism.MainNotions.G.Joints.StandardMonomialSpace
