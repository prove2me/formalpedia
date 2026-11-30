-- Prove2me | solution 1 for GlobalTheory.AmpleLocal.sec_tr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T08:49:54.717357+00:00
-- url     : https://prove2.me/submissions/69a580ef-e039-439a-bdd9-a12dcbaa315c

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsOneAddKill
import Definitions.hex_97.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_RelAmpleOfLocallyOnBase
import Theorems.hex_fe.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_compat
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AmpleLocal
variable {X Y Z : Scheme.{0}}
variable {P : LB Y}
namespace GlobalTheory.AmpleLocal
theorem _root_.solution (s : LB.Sec P) (y : Y) {k k' : P.ι} (hk : y ∈ P.U k) (hk' : y ∈ P.U k') :
    gs (𝟙 Y) y _ (s.f k) = (gm (𝟙 Y) y _ (P.g k k')).val * gs (𝟙 Y) y _ (s.f k') := by
  have hm : (𝟙 Y : Y ⟶ Y) y ∈ P.U k ⊓ P.U k' := ⟨hk, hk'⟩
  exact (gs_res _ y _ hm _).symm.trans ((congrArg (gs (𝟙 Y) y _) (s.compat k k')).trans ((gs_mul _ y _ hm _ _).trans
    (congrArg₂ (· * ·) (gs_unit _ y _ hm _) (gs_res _ y _ hm _))))
end GlobalTheory.AmpleLocal
