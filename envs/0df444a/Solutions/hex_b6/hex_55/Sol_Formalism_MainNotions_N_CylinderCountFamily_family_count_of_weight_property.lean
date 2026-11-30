-- Prove2me | solution 1 for Formalism.MainNotions.N.CylinderCountFamily.family_count_of_weight_property
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:02:43.477471+00:00
-- url     : https://prove2.me/submissions/f10a1c38-0950-4f40-ab2f-647e6ca723e2

import Definitions.hex_00.hex_84.Def_Formalism_SharpRestriction_LevelLetterCocycles_CylinderCountFamily
import Definitions.hex_e3.hex_67.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_JCount
import Theorems.hex_c5.hex_38.Thm_Formalism_MainNotions_N_CylinderCountFamily_family_count_of_uniform_local
import Theorems.hex_d2.hex_5c.Thm_Formalism_MainNotions_N_CylinderCountFamily_locU_of_propW


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.CylinderCountFamily
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ArithmeticCylinders Formalism.MainNotions.FamilyNumericLemmas Filter Topology Polynomial
variable (D : D7) {Dall Dgood : ℕ}
namespace Formalism.MainNotions.N.CylinderCountFamily
theorem _root_.solution {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (J : ∀ x, Fm.Ix x → Type) (Dall Dgood : ∀ x i, J x i → ℕ)
    (A : ∀ x (i : Fm.Ix x) (ι : J x i), AllRowsAt (Fm.D x i) (Dall x i ι) (Dgood x i ι))
    (x₃ : ℝ) (hW : ∀ x ≥ x₃, ∀ i : Fm.Ix x, Formalism.MainNotions.N.LocalShareBounds.PropW (Fm.D x i)) : FamilyDeficitBoundOfUniformAdmissibility Fm J Dall Dgood A :=
  family_count_of_uniform_local Fm J Dall Dgood A (Formalism.MainNotions.N.CylinderCountFamily.locU_of_propW Fm J A x₃ hW)
end Formalism.MainNotions.N.CylinderCountFamily
