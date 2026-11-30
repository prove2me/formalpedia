-- Prove2me | solution 1 for GlobalTheory.PrimSec.exists_eq_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T16:24:49.145621+00:00
-- url     : https://prove2.me/submissions/c492f1b7-d127-4967-b3cc-841181da8219

import Mathlib
import Definitions.hex_f6.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ValuationRingExistsAssociatedOfSumEqZero
import Definitions.hex_67.hex_de.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Clauses
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_77.hex_0c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_AlWellDefSt
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_c7.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSmulSecNonzeroOnSpecialFibre
import Theorems.hex_f2.hex_c3.Thm_GlobalTheory_PrimSec_app_rs
import Theorems.hex_25.hex_bf.Thm_GlobalTheory_PrimSec_app_cst
import Theorems.hex_55.hex_da.Thm_GlobalTheory_PrimSec_mem_basicOpen_rs
import Theorems.hex_95.hex_53.Thm_GlobalTheory_PrimSec_mem_basicOpen_cst
import Theorems.hex_30.hex_c1.Thm_GlobalTheory_PrimSec_app_injective
import Theorems.hex_b1.hex_f4.Thm_GlobalTheory_PrimSec_rs_loc
import Theorems.hex_f3.hex_20.Thm_GlobalTheory_PrimSec_loc_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Pdiv GlobalTheory.AbLaw
open scoped CategoryTheory.Obj TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.PrimSec
variable {O K : Type} [CommRing O] [IsDomain O] [ValuationRing O] [Field K] [Algebra O K] [IsFractionRing O K]
  {X XK : Scheme.{0}} {f : X ⟶ Sp O} {j : XK ⟶ X} {fK : XK ⟶ Sp K}
  (H : IsPullback j fK f (spMap (algebraMap O K))) {M : LB X} (σ : LB.Sec (M.pull j))
include H
namespace GlobalTheory.PrimSec
theorem _root_.solution [Smooth f] [GeometricallyIntegral f] {i k : M.ι} {V W : X.Opens} (hV : V ≤ M.U i)
    (hW : W ≤ M.U k) {c d : K} (hd : d ≠ 0) {a : Γ(X, V)} {b : Γ(X, W)}
    (ha : (j.app V).hom a = AbLaw.cst fK (j ⁻¹ᵁ V) c * loc σ i hV)
    (hb : (j.app W).hom b = AbLaw.cst fK (j ⁻¹ᵁ W) d * loc σ k hW)
    (hx : ∃ x ∈ V, f x = IsLocalRing.closedPoint O)
    (hy : ∃ y ∈ X.basicOpen b, f y = IsLocalRing.closedPoint O) :
    ∃ r : O, c = algebraMap O K r * d := by
  rcases ValuationRing.isInteger_or_isInteger O (c / d) with ⟨r, hr⟩ | ⟨r, hr⟩
  · exact ⟨r, by rw [hr, div_mul_cancel₀ _ hd]⟩
  by_cases hc : c = 0
  · exact ⟨0, by rw [hc, map_zero, zero_mul]⟩
  have hr' : d = algebraMap O K r * c := by rw [hr, inv_div, div_mul_cancel₀ _ hc]
  have hirr' : ∀ p : Sp O, IsIrreducible (f ⁻¹' {p}) := fun p => by
    rw [← f.range_fiberι, ← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ _).image _ (f.fiberι _).continuous.continuousOn
  have hirr := hirr' (IsLocalRing.closedPoint O)
  obtain ⟨x, hx, hfx⟩ := hx
  obtain ⟨y, hy, hfy⟩ := hy
  obtain ⟨z, hfz, hzV, hzb⟩ := hirr.isPreirreducible _ _ V.isOpen (X.basicOpen b).isOpen ⟨x, hfx, hx⟩ ⟨y, hfy, hy⟩
  have hz : z ∈ V ⊓ W := ⟨hzV, X.basicOpen_le b hzb⟩
  have e : rs X (inf_le_right : V ⊓ W ≤ W) b = AbLaw.cst f (V ⊓ W) r *
      (rs X (le_inf (inf_le_right.trans hW) (inf_le_left.trans hV)) (M.g k i).val *
        rs X (inf_le_left : V ⊓ W ≤ V) a) := by
    apply app_injective H
    rw [app_rs, hb, map_mul, rs_cst, rs_loc σ _ _ inf_le_right, map_mul, map_mul,
      app_cst H.w, app_rs j inf_le_left, ha, map_mul,
      rs_cst, rs_loc σ _ _ inf_le_left, loc_trans σ k i _ (inf_le_left.trans hV), hr', map_mul]
    ring
  have h1 := (mem_basicOpen_rs (inf_le_right : V ⊓ W ≤ W) b hz).2 hzb
  rw [e, Scheme.basicOpen_mul] at h1
  have h2 := (mem_basicOpen_cst f _ r hz).1 h1.1
  rw [show f z = IsLocalRing.closedPoint O from hfz] at h2
  obtain ⟨u, rfl⟩ : IsUnit r := by
    by_contra h
    exact h2 h
  exact ⟨u⁻¹.val, by rw [hr', ← _root_.mul_assoc, ← map_mul, Units.inv_mul, map_one, _root_.one_mul]⟩
end GlobalTheory.PrimSec
