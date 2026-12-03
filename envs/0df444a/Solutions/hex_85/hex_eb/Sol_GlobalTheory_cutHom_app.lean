-- Prove2me | solution 1 for GlobalTheory.cutHom_app
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T08:21:52.939299+00:00
-- url     : https://prove2.me/submissions/d8e8a76a-9660-42c4-a2e2-84c37eab2ca3

import Mathlib
import Definitions.hex_a8.hex_97.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_FiniteCohPushforwardIffOfIsClosedImmersion
import Definitions.hex_9b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsGloballyGeneratedIffGeneratingSections
import Definitions.hex_60.hex_17.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecEqZeroAndHomEqOfThickenings
import Definitions.hex_aa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsFiniteSubsetNonzeroLocus
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_1c.hex_2f.Thm_GlobalTheory_Twist_zchartEquiv_mulSecOfEq_app


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.LB (resG_resG resG_self toMod)
open GlobalTheory.QCoh GlobalTheory.Twist
open GlobalTheory.ThickeningDetermines (secIdeal exists_mem_chart associated_germ_sec)
universe v
open GlobalTheory
variable {X : Scheme.{0}} {L : LB X} (F : X.Modules) (hL : L.IsLB) (s : L.Sec)
namespace GlobalTheory
theorem _root_.solution (i : L.ι) {V : X.Opens} (h : V ≤ L.U i) (t : Γ(twistZ F L (-1), V)) :
    (cutHom F hL s).app V t = resG X h (s.f i) • zchartEquiv hL (-1) i h t := by
  have e : ∀ u : Γ(F, V), zchartEquiv hL 0 i h ((twistZZeroIso F hL).hom.app V u) = u := fun u => by
    rw [zchartEquiv_apply, zcoord_twistZZeroIso_hom_app, resM_resM, resM_self]
  rw [← e ((cutHom F hL s).app V t), app_app, cutHom, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, zchartEquiv_mulSecOfEq_app, zfun_zofSec]
end GlobalTheory
