-- Prove2me | solution 1 for GlobalTheory.EndOnTorsion.point_eq_of_minors
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T00:44:48.989576+00:00
-- url     : https://prove2.me/submissions/91df3da1-f467-431d-bb7f-d8ced59902e0

import Mathlib
import Definitions.hex_71.hex_89.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_EndDeterminedOnTorsion
import Definitions.hex_12.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsIntegralOfIsAbelianSchemeField
import Definitions.hex_20.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_AppLESurjective
import Definitions.hex_2a.hex_25.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_CardZerosOnTorsionCosetLe
import Definitions.hex_c6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHeckeQuotientTriple
import Definitions.hex_d5.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueDescendOfTorsionInvariant
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_8e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_EqOfAgreeOnTorsion
import Theorems.hex_0c.hex_19.Thm_GlobalTheory_EndOnTorsion_val_appLE
import Theorems.hex_c3.hex_c3.Thm_GlobalTheory_EndOnTorsion_le_nonzeroLocus_iff
import Theorems.hex_ba.hex_ee.Thm_GlobalTheory_TorsionZero_point_ext
import Theorems.hex_40.hex_58.Thm_GlobalTheory_TorsionZero_top_le_iff
import Theorems.hex_5e.hex_c6.Thm_GlobalTheory_TorsionZero_val_res
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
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
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.EndOnTorsion
open CechPic LBGerm TorsionZero
variable {X Y : Scheme.{0}}
variable {F : Type} [Field F]
namespace GlobalTheory.EndOnTorsion
theorem _root_.solution {K : Type} [Field K] (p : X ⟶ Sp K) {M : LB X} {σ : Type} (s : σ → M.Sec)
    (hcov : ⨆ i, nonzeroLocus (s i) = ⊤) (haff : ∀ i, IsAffineOpen (nonzeroLocus (s i)))
    (r : ∀ i, σ → Γ(X, nonzeroLocus (s i)))
    (hr : ∀ i j k, resG X (inf_le_right : nonzeroLocus (s i) ⊓ M.U k ≤ _) ((s j).f k) =
      resG X inf_le_left (r i j) * resG X inf_le_right ((s i).f k))
    (hgen : ∀ i (f : Γ(X, nonzeroLocus (s i))), ∃ G : MvPolynomial σ K,
      f = MvPolynomial.eval₂ (constHom p _) (r i) G)
    (x x' : Sp F ⟶ X) (hp : x ≫ p = x' ≫ p) (k k' : M.ι) (hk : ⊤ ≤ x ⁻¹ᵁ M.U k) (hk' : ⊤ ≤ x' ⁻¹ᵁ M.U k')
    (h : ∀ i j, val x _ hk ((s i).f k) * val x' _ hk' ((s j).f k') =
      val x _ hk ((s j).f k) * val x' _ hk' ((s i).f k')) : x = x' := by
  have hmem : ∀ z : Sp F ⟶ X, ∃ i, ⊤ ≤ z ⁻¹ᵁ nonzeroLocus (s i) := fun z => by
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1
      (show z (default : PrimeSpectrum F) ∈ ⨆ i, nonzeroLocus (s i) by rw [hcov]; trivial)
    exact ⟨i, (TorsionZero.top_le_iff z _).2 hi⟩
  have hval : ∀ (z : Sp F ⟶ X) i j k (hi : ⊤ ≤ z ⁻¹ᵁ nonzeroLocus (s i)) (hk : ⊤ ≤ z ⁻¹ᵁ M.U k),
      val z _ hk ((s j).f k) = val z _ hi (r i j) * val z _ hk ((s i).f k) := fun z i j k hi hk => by
    have hW : ⊤ ≤ z ⁻¹ᵁ (nonzeroLocus (s i) ⊓ M.U k) := fun y hy => ⟨hi hy, hk hy⟩
    have h1 := congrArg (val z _ hW) (hr i j k)
    rw [map_mul] at h1
    exact (val_res z _ hW hk _).symm.trans (h1.trans
      (congrArg₂ (· * ·) (val_res z _ hW hi _) (val_res z _ hW hk _)))
  obtain ⟨i, hi⟩ := hmem x
  obtain ⟨j, hj⟩ := hmem x'
  have a := (le_nonzeroLocus_iff _ x k hk).1 hi
  have b := (le_nonzeroLocus_iff _ x' k' hk').1 hj
  have c : val x' _ hk' ((s i).f k') ≠ 0 := fun h0 => mul_ne_zero a b (by rw [h i j, h0, mul_zero])
  have hi' := (le_nonzeroLocus_iff _ x' k' hk').2 c
  refine point_ext (haff i) hi hi' (RingHom.ext fun f => ?_)
  obtain ⟨G, rfl⟩ := hgen i f
  rw [MvPolynomial.eval₂_comp_left, MvPolynomial.eval₂_comp_left]
  congr 1
  · refine RingHom.ext fun t => (val_appLE x p ⊤ _ le_top hi le_top _).trans
      (Eq.trans ?_ (val_appLE x' p ⊤ _ le_top hi' le_top _).symm)
    have aux : ∀ {u u' : Sp F ⟶ Sp K} (_ : u = u') h h', val u ⊤ h = val u' ⊤ h' := by
      rintro _ _ rfl _ _; rfl
    exact congrArg (fun q : _ →+* F => q _) (aux hp _ _)
  · funext l
    have e := h i l
    rw [hval x i l k hi hk, hval x' i l k' hi' hk'] at e
    refine mul_right_cancel₀ (mul_ne_zero a c) ?_
    change val x _ hi (r i l) * _ = val x' _ hi' (r i l) * _
    linear_combination -e
end GlobalTheory.EndOnTorsion
