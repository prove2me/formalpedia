-- Prove2me | solution 1 for GlobalTheory.cechHEquivCoh_toCechH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T06:45:57.265188+00:00
-- url     : https://prove2.me/submissions/96f7f247-86c4-4ebe-8499-318670222585

import Mathlib
import Definitions.hex_37.hex_28.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_HigherDirectImagesVanishOfIsAffineHom
import Definitions.hex_95.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CechModulesFunctorShortExactOfIsAffineOpen
import Theorems.hex_44.hex_4c.Thm_GlobalTheory_cechHEquivCoh_def
import Theorems.hex_b1.hex_48.Thm_GlobalTheory_cechHEquivCohOn_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits TopologicalSpace Opposite
universe w t v u
noncomputable section
open GlobalTheory
variable {X : Scheme.{u}} {ι : Type} {V : X.Opens} {U : ι → X.Opens}
variable (R : Type v) [CommRing R] [Algebra R Γ(X, ⊤)] [LinearOrder ι] [Finite ι]
  (hc : ⨆ i, U i = ⊤) (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (⨅ i ∈ s, U i))
namespace GlobalTheory
theorem _root_.solution (F : X.Modules) [F.IsQuasicoherent] (x : sectionsOn F ⊤) :
    cechHEquivCoh R hc hU F 0 (toCechH R F ⊤ U x) = (cohOn.zeroEquiv R F ⊤).symm x := by
  rw [cechHEquivCoh_def, cechHEquivCohOn_zero, cechHZeroEquivCohOn, LinearEquiv.trans_apply,
    cechHZeroEquiv_toCechH]
end GlobalTheory
