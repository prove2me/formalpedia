-- Prove2me | solution 1 for GlobalTheory.AffineCover.exists_quotient
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:02:39.917877+00:00
-- url     : https://prove2.me/submissions/50847384-b76a-4149-8255-749ca0b08743

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_39.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqOfLbIso
import Definitions.hex_7f.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_RingKrullDimLeOfQuasiFinite
import Theorems.hex_47.hex_b3.Thm_GlobalTheory_LBGerm_isUnit_gs_iff
import Theorems.hex_d6.hex_48.Thm_GlobalTheory_basicOpen_le_nonzeroLocus
import Theorems.hex_13.hex_18.Thm_GlobalTheory_mem_nonzeroLocus_iff_basicOpen
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_39.hex_15.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_compat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open TopologicalSpace
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AffineCover
variable {Y : Scheme.{0}} {M : LB Y}
namespace GlobalTheory.AffineCover
theorem _root_.solution (s t : M.Sec) :
    ∃ r : Γ(Y, nonzeroLocus t), ∀ (y : Y) (k : M.ι), y ∈ nonzeroLocus t → y ∈ M.U k →
      gs (𝟙 Y) y _ (s.f k) = gs (𝟙 Y) y _ r * gs (𝟙 Y) y _ (t.f k) := by
  have loc : ∀ k, ∃ a : Γ(Y, Y.basicOpen (t.f k)), ∀ y ∈ Y.basicOpen (t.f k),
      gs (𝟙 Y) y _ (s.f k) = gs (𝟙 Y) y _ a * gs (𝟙 Y) y _ (t.f k) := fun k => by
    obtain ⟨b, hb⟩ := (show IsUnit (resG Y (Y.basicOpen_le (t.f k)) (t.f k)) from
      Y.toRingedSpace.isUnit_res_basicOpen (t.f k)).exists_left_inv
    refine ⟨resG Y (Y.basicOpen_le _) (s.f k) * b, fun y hy => ?_⟩
    have e : gs (𝟙 Y) y (Y.basicOpen (t.f k)) (b * resG Y (Y.basicOpen_le _) (t.f k)) =
        gs (𝟙 Y) y (Y.basicOpen (t.f k)) 1 := congrArg _ hb
    rw [gs_mul _ y _ hy, gs_res _ y _ hy, gs_eq _ y _ hy 1, map_one, map_one] at e
    rw [gs_mul _ y _ hy, gs_res _ y _ hy, _root_.mul_assoc, e, _root_.mul_one]
  choose a ha using loc
  obtain ⟨r, hr, -⟩ := Y.sheaf.existsUnique_gluing' (fun k => Y.basicOpen (t.f k)) (nonzeroLocus t)
    (fun k => homOfLE (basicOpen_le_nonzeroLocus t k)) le_rfl a (fun k l => fn_ext fun y hy => by
      have hk : y ∈ M.U k := Y.basicOpen_le _ hy.1
      have hl : y ∈ M.U l := Y.basicOpen_le _ hy.2
      refine (gs_res (𝟙 Y) y inf_le_left hy (a k)).trans
        (Eq.trans ?_ (gs_res (𝟙 Y) y inf_le_right hy (a l)).symm)
      have u : IsUnit (gs (𝟙 Y) y _ (t.f k)) := (LBGerm.isUnit_gs_iff (𝟙 Y) y _ hk _).2 hy.1
      refine u.mul_right_cancel ?_
      rw [← ha k y hy.1, gs_compat s (𝟙 Y) y hk hl, gs_compat t (𝟙 Y) y hk hl, ha l y hy.2, mul_left_comm])
  refine ⟨r, fun y k hy hk => ?_⟩
  have hy' := (mem_nonzeroLocus_iff_basicOpen t hk).1 hy
  rw [ha k y hy', ← hr k]
  exact congrArg (· * _) (gs_res (𝟙 Y) y (basicOpen_le_nonzeroLocus t k) hy' r)
end GlobalTheory.AffineCover
