-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.Kc_coe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:59:53.877183+00:00
-- url     : https://prove2.me/submissions/6948995e-f996-4342-9295-05f847d7a769

import Definitions.hex_35.hex_78.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TminusLinApply
import Definitions.hex_4d.hex_78.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_TheoremCIiiMulti
import Definitions.hex_bf.hex_eb.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_HeckeValueEstimateOfRecordValue
import Theorems.hex_6f.hex_ad.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_KkR_coe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
variable {p : ℕ} [Fact p.Prime] (X : Sys p)
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (h3b : ∀ j < X.mm, ∀ F ∈ X.FQ j, X.Kz j F ∈ X.FQ (j + 1)) (j : ℕ) (hj : j ≤ X.mm)
    (F : X.FQ 0) :
    ((Formalism.InvariantFactorPaths.G7.Kc (M := fun j => X.FQ j) (KkR X h3b) j F : X.FQ j) : X.Fm j) = X.chainK j F := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have h1 : Formalism.InvariantFactorPaths.G7.Kc (M := fun j => X.FQ j) (KkR X h3b) (j + 1) F =
        KkR X h3b j (Formalism.InvariantFactorPaths.G7.Kc (M := fun j => X.FQ j) (KkR X h3b) j F) := rfl
    rw [h1, KkR_coe X h3b (by omega), ih (by omega)]
    rfl
end Formalism.MainNotions.FormalGroupSystem.Pf
