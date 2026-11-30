-- Prove2me | solution 1 for GlobalTheory.ArcPull.IsFibreIso.fam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:05:19.822503+00:00
-- url     : https://prove2.me/submissions/a5b7ad40-90f7-4eaf-9dfd-ced0bb100d6e

import Mathlib
import Definitions.hex_60.hex_da.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PullQkSurjective
import Definitions.hex_7c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsIsFibreIso
import Theorems.hex_cb.hex_db.Thm_GlobalTheory_ArcPull_one_proj
import Theorems.hex_a7.hex_5b.Thm_GlobalTheory_ArcPull_IsFibreIso_base
import Theorems.hex_df.hex_6e.Thm_GlobalTheory_ArcPull_cPoint_proj
import Theorems.hex_be.hex_e1.Thm_GlobalTheory_ArcPull_mul_push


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
variable {R R' : Type} [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R'] {φ : R →+* R'} {D : DegPre R}
  {D' : DegPre R'} (hD : IsPullDeg φ D D') {F : Type} [Field F] [Algebra (FractionRing R) F]
  [Algebra (FractionRing R') F]
variable {hD} {κ : (DegPre.BF D' F).left ⟶ (DegPre.BF D F).left} {κ' : (DegPre.BF D F).left ⟶ (DegPre.BF D' F).left}
  (hκ : IsFibreIso hD κ κ')
include hκ
namespace GlobalTheory.ArcPull
namespace IsFibreIso
theorem _root_.solution (α : D'.X) (i : Fin 4) : DegPre.famφ D' F α i ≫ proj hD = κ ≫ DegPre.famφ D F (hD.xe α) i := by
  fin_cases i
  exacts [hκ.snd, mul_push (pull_grp hD) κ hκ.snd (cPoint_proj hD κ hκ.base α), cPoint_proj hD κ hκ.base α,
    one_proj hD κ hκ.base]
end IsFibreIso
end GlobalTheory.ArcPull
