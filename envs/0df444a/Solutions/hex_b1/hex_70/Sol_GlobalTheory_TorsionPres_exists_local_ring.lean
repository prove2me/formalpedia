-- Prove2me | solution 1 for GlobalTheory.TorsionPres.exists_local_ring
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T05:47:19.371962+00:00
-- url     : https://prove2.me/submissions/28d48348-af88-4e03-a8cb-c1c69b58b70f

import Mathlib
import Definitions.hex_67.hex_de.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Clauses
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_77.hex_0c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_AlWellDefSt
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_bd.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_NilpotentCoordinates
import Definitions.hex_b3.hex_53.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PowEqScaleAndExistsUniqueTorsion
import Definitions.hex_03.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TorsionLocalPresentationSmoothGroup
import Theorems.hex_35.hex_23.Thm_GlobalTheory_TorsionPres_exists_lift_atPrime
import Theorems.hex_23.hex_db.Thm_GlobalTheory_TorsionPres_isUnit_of_aug
import Theorems.hex_61.hex_7b.Thm_GlobalTheory_TorsionPres_exists_coords
import Theorems.hex_d3.hex_ea.Thm_GlobalTheory_TorsionPres_exists_pt_of_aug
import Theorems.hex_17.hex_36.Thm_GlobalTheory_NilCoord_exists_etale_chart
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_33.hex_e3.Thm_ReciprocityTheory_ChartRestriction_G_Chart_pt_eps
import Theorems.hex_1c.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_Chart_pt_injective
import Theorems.hex_27.hex_6a.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_pt
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr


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
open GlobalTheory GlobalTheory.TorsionPres
variable {O : Type} [CommRing O] [IsLocalRing O] {G : Over (Sp O)} [GrpObj G]
namespace GlobalTheory.TorsionPres
theorem _root_.solution (G : Over (Sp O)) [GrpObj G] (g : ℕ)
    (hG : SmoothOfRelativeDimension g G.hom) :
    ∃ (S : Type) (_ : CommRing S) (_ : Algebra O S) (u : specO O S ⟶ G) (eS : S →ₐ[O] O)
      (x : Fin g → S),
      (∀ s, IsUnit (eS s) → IsUnit s) ∧
      (∀ (A : Type) [CommRing A] [Algebra O A], ptMap ((Algebra.ofId O A).comp eS) ≫ u = 1) ∧
      (∀ (A : Type) [CommRing A] [Algebra O A] (φ ψ : S →ₐ[O] A),
        ptMap φ ≫ u = ptMap ψ ≫ u → φ = ψ) ∧
      (∀ (A : Type) [CommRing A] [Algebra O A] (α : A →ₐ[O] O), (∀ a, IsUnit (α a) → IsUnit a) →
        ∀ z : specO O A ⟶ G, ptMap α ≫ z = 1 → ∃ φ : S →ₐ[O] A, ptMap φ ≫ u = z) ∧
      RingHom.ker eS = Ideal.span (Set.range x) ∧
      (∀ j, ∃ v : S →ₐ[O] DualNumber O, (TrivSqZeroExt.fstHom O O O).comp v = eS ∧
        ∀ i, v (x i) = TrivSqZeroExt.inr (if i = j then 1 else 0)) ∧
      ∃ ρ : S →ₐ[O] MvPowerSeries (Fin g) (IsLocalRing.ResidueField O),
        ∀ i, ρ (x i) = MvPowerSeries.X i := by
  obtain ⟨C, π, hπ⟩ := GlobalTheory.NilCoord.exists_etale_chart G g hG
  let e := Chart.eps C
  let S := Localization.AtPrime ((IsLocalRing.maximalIdeal O).comap e)
  obtain ⟨eS, he⟩ := exists_lift_atPrime e S e (fun _ h => h)
  obtain ⟨x, hx⟩ := exists_coords π hπ e S eS he
  let κ : Γ(G.left, C.U) →ₐ[O] S := IsScalarTower.toAlgHom O _ S
  have hpt : ∀ (A : Type) [CommRing A] [Algebra O A] (φ : S →ₐ[O] A),
      ptMap φ ≫ Chart.pt C κ = Chart.pt C (φ.comp κ) := fun A _ _ φ => Chart.spMap_pt C φ κ
  refine ⟨S, inferInstance, inferInstance, Chart.pt C κ, eS, x, isUnit_of_aug e S eS he,
    fun A _ _ => ?_, fun A _ _ φ ψ h => ?_, fun A _ _ α hα z hz => ?_, hx⟩
  · rw [hpt, ← Chart.pt_eps C A]
    congr 1
    ext b
    exact congrArg (algebraMap O A) (he b)
  · rw [hpt, hpt] at h
    have h1 := Chart.pt_injective C h
    refine AlgHom.coe_ringHom_injective (IsLocalization.ringHom_ext
      ((IsLocalRing.maximalIdeal O).comap e).primeCompl ?_)
    ext b
    exact AlgHom.congr_fun h1 b
  · obtain ⟨h, rfl, hh⟩ := exists_pt_of_aug C α hα z hz
    obtain ⟨φ, hφ⟩ := exists_lift_atPrime e S h (fun b hb => hα _ (by
      rwa [← AlgHom.comp_apply, hh]))
    refine ⟨φ, ?_⟩
    rw [hpt]
    congr 1
    ext b
    exact hφ b
end GlobalTheory.TorsionPres
