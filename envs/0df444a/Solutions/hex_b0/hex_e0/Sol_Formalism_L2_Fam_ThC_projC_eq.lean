-- Prove2me | solution 1 for Formalism.L2.Fam.ThC.projC_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T00:06:12.932634+00:00
-- url     : https://prove2.me/submissions/65ce9b1d-0bf3-4ad7-a7e6-b30bdfa4df0c

import Definitions.hex_ce.hex_ff.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCW
import Definitions.hex_7e.hex_71.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCP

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
open Formalism.MainNotions.Inhab Formalism.BasicNotions.Examples₂
variable {D : D7}
namespace Formalism.L2.Fam.ThC
theorem _root_.solution (A : HSp D) (φ : afC D A) (h : φ ∈ cuspC D A) : (projC A φ).1 = φ := by
  have := LinearMap.congr_fun (proj_ex A).choose_spec ⟨φ, h⟩
  exact congrArg Subtype.val this
end Formalism.L2.Fam.ThC
