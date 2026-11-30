-- Prove2me | solution 1 for GlobalTheory.ArcPull.isBC_pullArc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:45:00.803858+00:00
-- url     : https://prove2.me/submissions/f68ae52f-7374-44ed-add8-42d7aed9b96d

import Mathlib
import Definitions.hex_7c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsIsFibreIso
import Definitions.hex_6b.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPushEquiv
import Definitions.hex_6d.hex_41.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsIsPullQk
import Theorems.hex_85.hex_00.Thm_GlobalTheory_ArcPull_exists_oAct


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArcPull
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.PsiEvenPull (proj)
open scoped CategoryTheory.Obj
open NumberField GlobalTheory.TorusExt
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}
variable {l : Level H} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {O' O'' : Type} [CommRing O'] [IsDomain O']
  [CommRing O''] [IsDomain O''] {b : O →+* O'}
variable (hG : GlobalFnsSt) {f : O' →+* O''} (hf : Function.Injective f) (a : ArcIn D l β O' b) {D' : DegPre O''}
  (hD : IsPullDeg f a.D₀ D')
namespace GlobalTheory.ArcPull
theorem _root_.solution : IsBC f a (pullArc hG hf a hD) hD :=
  letI := H.starRing
  letI := pullModule a hD
  { xe_smul := pullModule_smul a hD
    be_eq := fun _ _ => rfl
    act := (exists_oAct hD hG hf a.oa (pullModule_smul a hD)).choose_spec
    eta := fun v => (exists_isPullQk hG hf hD a.bimult (a.eta v)).choose_spec
    etaA := fun v => (exists_isPullQk hG hf hD a.bimult (a.etaA v)).choose_spec }
end GlobalTheory.ArcPull
