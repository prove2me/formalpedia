-- Prove2me | solution 1 for GlobalTheory.cubWeil_perfect_of_generic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T07:23:26.166734+00:00
-- url     : https://prove2.me/submissions/cfe550c0-ff7e-4d62-91e8-c97ebb11ac52

import Mathlib
import Definitions.hex_67.hex_de.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Clauses
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_77.hex_0c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_AlWellDefSt
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_2d.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CubWeilOneLeft
import Definitions.hex_a0.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsReducedTorsionGeometricFibre
import Definitions.hex_f2.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_FinRepExistsIsPullbackSpec
import Definitions.hex_03.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsAlgHomLocalizationAugmentation
import Definitions.hex_b1.hex_15.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CardAlgHomReducedTraceSum
import Definitions.hex_ec.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsUnitDetPairingOfBicharacterOfDvdTraceStatement
import Definitions.hex_0b.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CubWeilPerfectOfGeneric
import Theorems.hex_ab.hex_e2.Thm_GlobalTheory_PerfectPairing_exists_rep
import Theorems.hex_30.hex_a4.Thm_GlobalTheory_PerfectPairing_isReduced_rep
import Theorems.hex_51.hex_2a.Thm_GlobalTheory_PerfectPairing_eq_one_of_affine
import Theorems.hex_19.hex_08.Thm_GlobalTheory_PerfectPairing_Val_exists
import Theorems.hex_bc.hex_b4.Thm_GlobalTheory_PerfectPairing_Val_unique
import Theorems.hex_0d.hex_d8.Thm_GlobalTheory_PerfectPairing_Val_isUnit
import Theorems.hex_85.hex_83.Thm_GlobalTheory_PerfectPairing_val_one_iff
import Theorems.hex_fe.hex_74.Thm_GlobalTheory_PerfectPairing_Val_mul_left
import Theorems.hex_ef.hex_10.Thm_GlobalTheory_PerfectPairing_Val_mul_right
import Theorems.hex_ed.hex_b0.Thm_GlobalTheory_PerfectPairing_Val_comp
import Theorems.hex_fe.hex_ca.Thm_GlobalTheory_PerfectPairing_exists_matrix
import Theorems.hex_d4.hex_3b.Thm_GlobalTheory_PerfectPairing_algHom_eq_of_isUnit_det
import Theorems.hex_5c.hex_d2.Thm_GlobalTheory_T_isUnit_det_pairing_of_bicharacter_of_dvd_trace
import Theorems.hex_b2.hex_a3.Thm_GlobalTheory_TangentPow_ptMap_comp_ptMap
import Theorems.hex_c7.hex_c1.Thm_GlobalTheory_TorsionTheta_ptMap_comp_ptMap
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_8c.hex_65.Thm_GlobalTheory_UU_CubWeil_mul_left
import Theorems.hex_66.hex_da.Thm_GlobalTheory_UU_CubWeil_unique
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_7f.hex_54.Thm_GlobalTheory_UU_TorusCompat_unique
import Theorems.hex_1b.hex_f7.Thm_GlobalTheory_UU_cubWeil_one_left
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_22.hex_88.Thm_GlobalTheory_finite_card_trace_algHom_of_isReduced_baseChange
import Theorems.hex_68.hex_60.Thm_GlobalTheory_pow_dvd_trace_torsion
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Pdiv GlobalTheory.AbLaw
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory
open PerfectPairing
namespace GlobalTheory
theorem _root_.solution : ∀ (O K : Type) [CommRing O] [IsDomain O] [IsLocalRing O] [Field K] [IsAlgClosed K] [CharZero K] [Algebra O K], Function.Injective (algebraMap O K) → ∀ (A : Over (Sp O)) [GrpObj A] [IsCommMonObj A] (g : ℕ), SmoothOfRelativeDimension g A.hom → ∀ (L : RigLB A) (c : CubicalStr A L) (n : ℕ), 1 ≤ n → IsFinite ((𝟙 A) ^ n : A ⟶ A).left → Flat ((𝟙 A) ^ n : A ⟶ A).left → Nat.card {x : specO O K ⟶ A // x ^ n = 1} = n ^ (2 * g) → (∀ x : specO O K ⟶ A, x ^ n = 1 → (∀ y : specO O K ⟶ A, y ^ n = 1 → GlobalTheory.UU.CubWeil c n x y 1) → x = 1) → ∀ (T : Over (Sp O)) (x : T ⟶ A), x ^ n = 1 → (∀ (T' : Over (Sp O)) (ρ : T' ⟶ T) (y : T' ⟶ A), y ^ n = 1 → GlobalTheory.UU.CubWeil c n (ρ ≫ x) y 1) → x = 1 := by
  intro O K _ _ _ _ _ _ _ hinj A _ _ g hsm L c n hn hfin hflat hcard hK T x hx hT
  obtain ⟨H, _, _, _, _, y, hy, hu⟩ := exists_rep A n hfin hflat
  have hnK : (n : K) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hred := isReduced_rep hy hu K hnK
  let b := Module.finBasis O H
  obtain ⟨D, hD⟩ := exists_matrix c b hy
  have hz : ∀ {S : Type} [CommRing S] [Algebra O S] (χ : H →ₐ[O] S), (ptMap χ ≫ y) ^ n = 1 := fun χ => by
    rw [← MonObj.comp_pow, hy, MonObj.comp_one]
  let Γ : Subgroup (specO O K ⟶ A) := (powMonoidHom n).ker
  choose pt hpt using fun a : Γ => (hu K a.1 a.2).exists
  have hbij : Function.Bijective pt := by
    refine ⟨fun a a' e => Subtype.ext (by rw [← hpt, ← hpt, e]), fun χ => ⟨⟨ptMap χ ≫ y, hz χ⟩, ?_⟩⟩
    exact (hu K _ (hz χ)).unique (hpt _) rfl
  let X : Γ → Γ → K := fun a a' => ∑ i, ∑ j, algebraMap O K (D i j) * pt a (b i) * pt a' (b j)
  have hX : ∀ a a' : Γ, Val c n a.1 a'.1 (X a a') := fun a a' => by
    have := hD K (pt a) (pt a')
    rwa [hpt, hpt] at this
  have hr : Module.finrank O H = n ^ (2 * g) := by
    rw [← (GlobalTheory.finite_card_trace_algHom_of_isReduced_baseChange O H K hred).2.1, ← Nat.card_eq_of_bijective pt hbij]
    exact hcard
  have hdet : IsUnit D.det := by
    refine GlobalTheory.T.isUnit_det_pairing_of_bicharacter_of_dvd_trace O H K Γ _ b D pt X ((n : O) ^ g) hinj hred hbij (fun _ _ => rfl)
      (fun a a' => (hX a a').isUnit.ne_zero) (fun a a' d => (hX _ _).unique ((hX a d).mul_left (hX a' d)))
      (fun a d d' => (hX _ _).unique ((hX a d).mul_right (hX a d'))) (fun a ha => Subtype.ext ?_) (fun h0 => ?_) ?_
      (GlobalTheory.pow_dvd_trace_torsion O A n H y g hsm hy hu)
    · refine hK a.1 a.2 fun z hz => val_one_iff.1 ?_
      have := hX a ⟨z, hz⟩
      rwa [ha] at this
    · have := congrArg (algebraMap O K) h0
      rw [map_pow, map_natCast, map_zero] at this
      exact pow_ne_zero g hnK this
    · rw [hr, Nat.cast_pow, mul_comm, pow_mul]
  refine eq_one_of_affine x fun S _ _ ρ => ?_
  obtain ⟨φ, hφ, -⟩ := hu S (ρ ≫ x) (by rw [← MonObj.comp_pow, hx, MonObj.comp_one])
  obtain ⟨φ', hφ', -⟩ := hu S 1 (one_pow n)
  let l : S →ₐ[O] S ⊗[O] H := Algebra.TensorProduct.includeLeft
  let m : H →ₐ[O] S ⊗[O] H := Algebra.TensorProduct.includeRight
  have h1 := hD _ (l.comp φ) m
  have h2 := hD _ (l.comp φ') m
  rw [← TangentPow.ptMap_comp_ptMap, Category.assoc] at h1 h2
  rw [hφ, ← Category.assoc] at h1
  rw [hφ', MonObj.comp_one] at h2
  have e1 := h1.unique (val_one_iff.2 (hT _ _ _ (hz m)))
  have e2 := h2.unique (val_one_iff.2 (GlobalTheory.UU.cubWeil_one_left c (hz m)))
  rw [← hφ, ← hφ', algHom_eq_of_isUnit_det b D hdet φ φ' (e1.trans e2.symm)]
end GlobalTheory
