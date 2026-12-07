-- Prove2me | solution 2 for GlobalTheory.ThetaExtend.exists_gen_root
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:26:12.628273+00:00
-- url     : https://prove2.me/submissions/b5c06bf7-80d6-4e5d-912c-069c8468c7ac

import Mathlib
import Definitions.hex_33.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsThetaSystemOfPolarisedLevel
import Definitions.hex_05.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UniversalBasisMoveBaseChange
import Definitions.hex_ae.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIsTorsFrameOfSymLift
import Definitions.hex_e2.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UtestGeomNonempty
import Definitions.hex_b4.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFramesOnUniformisedFibreThroughIso
import Definitions.hex_33.hex_af.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_IsOpenOfMemIrreducibleComponentsOfFinite
import Definitions.hex_7f.hex_70.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_ExistsGeneratorOfIsField
import Definitions.hex_8c.hex_dd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_GtPtsVal
import Definitions.hex_c9.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsoThrough
import Theorems.hex_12.hex_67.Thm_GlobalTheory_ThetaExtend_eq_of_gm
import Theorems.hex_86.hex_35.Thm_GlobalTheory_ThetaExtend_exists_unit_root
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_bd.hex_47.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_trF_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open ReciprocityTheory.ChartRestriction.G.Out
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.ThetaExtend
open GlobalTheory.ThetaPtMove GlobalTheory.CommPairing GlobalTheory.ConstFam GlobalTheory.GlobalLift
variable {X T Y : Scheme.{0}} [IsIntegral T] {f : Y ⟶ T} {y : Y}
namespace GlobalTheory.ThetaExtend
theorem _root_.solution [GlobalTheory.IsNormalScheme T] (hg : ∀ V : T.Opens, (V : Set T).Nonempty → f y ∈ V)
    (hf : ∀ t : Y.presheaf.stalk y, ∃ a b : Γ(T, ⊤), b ≠ 0 ∧ t * gs f y ⊤ b = gs f y ⊤ a) [IsDomain (Y.presheaf.stalk y)]
    {L : LB X} (hL : L.IsLB) (x : T ⟶ X) {q : ℕ} (hq : q ≠ 0)
    (β : LB.Gen (LB.LinComb L (fun _ : Fin 1 => x) (fun _ => (q : ℤ)))) (hβ : β.IsGen) {J} (hJ : Good L y J)
    (t : (Y.presheaf.stalk y)ˣ) (ht : t ^ q = val β f y J) :
    ∃ τ : LB.Gen (LB.LinComb L (fun _ : Fin 1 => x) (fun _ => 1)), τ.IsGen ∧ val τ f y J = t ∧
      ∀ (Z : Scheme.{0}) (r : Z ⟶ T) (z : Z) J', val τ r z J' ^ q = val β r z J' := by
  have m₀ := hJ.mem (fun _ : Fin 1 => x) f
  have tr : ∀ j j', trF (L := L) (fun _ : Fin 1 => x) (fun _ => 1) f y j j' ^ q =
      trF (fun _ : Fin 1 => x) (fun _ => (q : ℤ)) f y j j' := fun j j' => by
    rw [trF, trF, Fin.prod_univ_one, Fin.prod_univ_one, zpow_one, zpow_natCast]
  have h₁ : ∀ j, f y ∈ LB.wchart L (fun _ : Fin 1 => x) j →
      (trF (fun _ : Fin 1 => x) (fun _ => 1) f y j (fun _ => J (f ≫ x)) * t) ^ q =
        gm f y (LB.wchart L (fun _ : Fin 1 => x) j) (β.s j) := fun j hj => by
    rw [mul_pow, tr, ht]
    exact (gen_trans hβ f y hj m₀).symm
  choose s hs using fun j => exists_unit_root hg hf (W := LB.wchart L (fun _ : Fin 1 => x) j) (β.s j) hq _ (h₁ j)
  have e : ∀ j, s j ^ q = β.s j := fun j => eq_of_gm hg fun hj => by rw [map_pow, hs j hj, h₁ j hj]
  refine ⟨⟨s⟩, fun i j => eq_of_gm hg fun h => ?_, (hs _ m₀).trans ?_, fun Z r z J' => ?_⟩
  · refine (gm_res f y _ h _).trans (Eq.trans ?_ ((map_mul _ _ _).trans (congrArg₂ (· * ·)
      (gm_linComb L _ _ f y i j h.1 h.2) (gm_res f y _ h _))).symm)
    refine (hs i h.1).trans (Eq.trans ?_ (congrArg _ (hs j h.2)).symm)
    rw [← trF_trans hL _ _ f y h.1 h.2 m₀, _root_.mul_assoc]
    rfl
  · rw [mul_eq_left.1 (trF_trans hL _ _ f y m₀ m₀ m₀), _root_.one_mul]
  · exact (map_pow _ _ _).symm.trans (congrArg _ (e _))
end GlobalTheory.ThetaExtend
