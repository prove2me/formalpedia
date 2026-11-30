-- Prove2me | solution 1 for GlobalTheory.LocM.Loc.thetaExt_pi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:12:31.035348+00:00
-- url     : https://prove2.me/submissions/2784065a-d869-472d-99fe-26b1fbd61b77

import Mathlib
import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_09.hex_6e.Def_Formalism_SharpRestriction_Divisibility_BoundaryLocalData
import Definitions.hex_1c.hex_35.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExtensionPropertyPi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LocM
open Formalism.BasicNotions Formalism.MainNotions NumberField
variable {D : D7} {r j p : ℕ} {ι : Type}
variable (L : ι → ModuliIntegralCharts.Loc D r j p)
namespace GlobalTheory.LocM
namespace Loc
theorem _root_.solution (La : (Loc.pi L).Unim)
    (H : ∀ v, ∃ P : (L v).LBG (La v), (L v).resQ P = (L v).PPq (La v) ∧ (L v).symmG P ∧ (L v).rigG P ∧
      ∀ y, ∃ M : (L v).LBB y (La v), (L v).principal M ∧ (L v).resGt P y = (L v).prPull M) :
    ∃ P : (Loc.pi L).LBG La, (Loc.pi L).resQ P = (Loc.pi L).PPq La ∧ (Loc.pi L).symmG P ∧ (Loc.pi L).rigG P ∧
      ∀ y, ∃ M : (Loc.pi L).LBB y La, (Loc.pi L).principal M ∧ (Loc.pi L).resGt P y = (Loc.pi L).prPull M := by
  choose P h₁ h₂ h₃ h₄ using H
  exact ⟨P, funext h₁, h₂, h₃, fun y => h₄ y.1 y.2⟩
end Loc
end GlobalTheory.LocM
