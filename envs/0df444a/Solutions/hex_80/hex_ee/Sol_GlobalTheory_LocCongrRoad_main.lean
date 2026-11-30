-- Prove2me | solution 1 for GlobalTheory.LocCongrRoad.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T02:47:52.510633+00:00
-- url     : https://prove2.me/submissions/cd0aada7-4c97-450e-8c95-0b0cfe5e2347

import Mathlib
import Definitions.hex_ea.hex_48.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_HeckeSplitOne
import Definitions.hex_83.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_InjPrimeTo
import Definitions.hex_be.hex_9d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdmissibleIndexBoundAllPowers
import Definitions.hex_cd.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsoLocAppendSingleton
import Theorems.hex_ed.hex_d9.Thm_GlobalTheory_LocCongrRoad_isoLoc_twist
import Theorems.hex_1f.hex_37.Thm_GlobalTheory_LocCongrRoad_isoLoc_append_singleton

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LocCongrRoad
open GlobalTheory.LiftLeaf GlobalTheory.TypeLeaf Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) (A : NAut N)
namespace GlobalTheory.LocCongrRoad
theorem _root_.solution : ∀ (D : D7), CharSum D.nd D.naut → ∀ i : D.nd.Loc, LocCongr D.nd D.naut i := by
  intro D hL i Sig Sig' _ _ h w hw
  rw [isoLoc_twist D.nd D.naut hL, isoLoc_twist D.nd D.naut hL, isoLoc_append_singleton,
    isoLoc_append_singleton, h w hw]
end GlobalTheory.LocCongrRoad
