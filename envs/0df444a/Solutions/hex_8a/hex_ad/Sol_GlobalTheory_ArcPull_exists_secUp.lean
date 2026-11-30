-- Prove2me | solution 1 for GlobalTheory.ArcPull.exists_secUp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:46:38.719285+00:00
-- url     : https://prove2.me/submissions/271600f4-8696-4099-a799-74874ee23c48

import Mathlib
import Definitions.hex_60.hex_da.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PullQkSurjective
import Definitions.hex_7c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsIsFibreIso
import Theorems.hex_a6.hex_09.Thm_GlobalTheory_ArcPull_exists_up_sec
import Theorems.hex_4d.hex_d5.Thm_GlobalTheory_ArcPull_IsFibreIso_fam
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff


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
theorem _root_.solution {k : ℕ} {α : D'.X} {β : D.X} (e : hD.xe α = β)
    (s' : LB.Sec (LB.LinComb D'.P.L (DegPre.famφ D' F α) (DegPre.famε k))) :
    ∃ s : LB.Sec (LB.LinComb D.P.L (DegPre.famφ D F β) (DegPre.famε k)), SecUp hD κ s' s := by
  subst e
  obtain ⟨s, hs⟩ := exists_up_sec ((isGen_iff _).1 hD.w_gen) D.P.isLB D'.P.isLB _ (DegPre.famφ D F (hD.xe α)) _ κ'
    (fun i => by rw [Category.assoc, hκ.fam, ← Category.assoc, hκ.inv_hom, Category.id_comp]) s'
  refine ⟨s, fun Z r z J J' hJ hJ' => ?_⟩
  have := hs Z (r ≫ κ) z J J' hJ hJ'
  rwa [Category.assoc r κ κ', hκ.hom_inv, Category.comp_id] at this
end GlobalTheory.ArcPull
