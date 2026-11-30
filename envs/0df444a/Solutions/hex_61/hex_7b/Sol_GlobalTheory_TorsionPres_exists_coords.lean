-- Prove2me | solution 1 for GlobalTheory.TorsionPres.exists_coords
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T05:32:43.599805+00:00
-- url     : https://prove2.me/submissions/8ef499d3-1933-46d0-a4c1-d2d0293578dc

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
import Theorems.hex_34.hex_b7.Thm_GlobalTheory_TorsionPres_exists_smul_ker_le
import Theorems.hex_96.hex_de.Thm_GlobalTheory_NilCoord_exists_of_nil
import Theorems.hex_35.hex_80.Thm_GlobalTheory_NilCoord_ext_of_nil
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Pdiv GlobalTheory.AbLaw
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory GlobalTheory.TorsionPres
variable {O : Type} [CommRing O] [IsLocalRing O] {B : Type} [CommRing B] [Algebra O B]
variable {g : ℕ}
namespace GlobalTheory.TorsionPres
theorem _root_.solution (π : MvPolynomial (Fin g) O →ₐ[O] B) (hπ : π.toRingHom.Etale)
    (e : B →ₐ[O] O) (S : Type) [CommRing S] [Algebra B S] [Algebra O S]
    [IsScalarTower O B S] [IsLocalization.AtPrime S ((IsLocalRing.maximalIdeal O).comap e)]
    (eS : S →ₐ[O] O) (he : ∀ b, eS (algebraMap B S b) = e b) :
    ∃ x : Fin g → S, RingHom.ker eS = Ideal.span (Set.range x) ∧
      (∀ j, ∃ v : S →ₐ[O] DualNumber O, (TrivSqZeroExt.fstHom O O O).comp v = eS ∧
        ∀ i, v (x i) = TrivSqZeroExt.inr (if i = j then 1 else 0)) ∧
      ∃ ρ : S →ₐ[O] MvPowerSeries (Fin g) (IsLocalRing.ResidueField O),
        ∀ i, ρ (x i) = MvPowerSeries.X i := by
  let x : Fin g → S := fun i =>
    algebraMap B S (π (MvPolynomial.X i) - algebraMap O B (e (π (MvPolynomial.X i))))
  letI : Algebra (MvPolynomial (Fin g) O) B := π.toRingHom.toAlgebra
  haveI : Algebra.Etale (MvPolynomial (Fin g) O) B := hπ
  haveI : IsScalarTower O (MvPolynomial (Fin g) O) B :=
    IsScalarTower.of_algebraMap_eq fun r => (π.commutes r).symm
  refine ⟨x, le_antisymm ?_ ?_, fun j => ?_, ?_⟩
  · obtain ⟨r, hr1, hr2⟩ := exists_smul_ker_le π hπ e
    intro s hs
    have hs' : eS s = 0 := hs
    obtain ⟨⟨b, t⟩, h⟩ :=
      IsLocalization.surj ((IsLocalRing.maximalIdeal O).comap e).primeCompl s
    have hb : e b = 0 := by
      have := congrArg eS h
      simp only [map_mul, he, hs', zero_mul] at this
      exact this.symm
    have h3 : algebraMap B S (r * b) ∈ Ideal.span (Set.range x) := by
      have := Ideal.mem_map_of_mem (algebraMap B S) (hr2 b hb)
      rwa [Ideal.map_span, ← Set.range_comp] at this
    have hr : IsUnit (algebraMap B S r) := isUnit_of_aug e S eS he _ (by rw [he, hr1]; exact isUnit_one)
    have ht : IsUnit (algebraMap B S t) := IsLocalization.map_units S t
    rw [map_mul, ← h, Ideal.unit_mul_mem_iff_mem _ hr, Ideal.mul_unit_mem_iff_mem _ ht] at h3
    exact h3
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    simp [x, he, RingHom.mem_ker]
  · obtain ⟨φ, h1, h2⟩ := GlobalTheory.NilCoord.exists_of_nil π hπ
      ((Algebra.ofId O (DualNumber O)).comp e)
      (fun i => TrivSqZeroExt.inr (if i = j then (1 : O) else 0))
      (fun i => ⟨2, by rw [pow_two, TrivSqZeroExt.inr_mul_inr]⟩)
    have h3 : (TrivSqZeroExt.fstHom O O O).comp φ = e := by
      refine GlobalTheory.NilCoord.ext_of_nil π hπ _ _ (fun b => ?_) (fun i => ?_)
      · simpa [Algebra.ofId_apply, TrivSqZeroExt.algebraMap_eq_inl] using (h1 b).map (TrivSqZeroExt.fstHom O O O)
      · rw [AlgHom.comp_apply, h2, map_add]
        exact add_zero _
    obtain ⟨v, hv⟩ := exists_lift_atPrime e S φ (fun b hb => by
      rw [TrivSqZeroExt.isUnit_iff_isUnit_fst]
      rwa [← h3] at hb)
    refine ⟨v, ?_, fun i => ?_⟩
    · refine IsLocalization.algHom_ext ((IsLocalRing.maximalIdeal O).comap e).primeCompl ?_
      ext b
      show (v (algebraMap B S b)).fst = eS (algebraMap B S b)
      rw [hv, he]
      exact AlgHom.congr_fun h3 b
    · simp [x, hv, h2, Algebra.ofId_apply]
  · let A := MvPowerSeries (Fin g) (IsLocalRing.ResidueField O)
    let ρ : MvPolynomial (Fin g) O →ₐ[O] A :=
      MvPolynomial.aeval (fun j => algebraMap O A (e (π (MvPolynomial.X j))) + MvPowerSeries.X j)
    letI : Algebra (MvPolynomial (Fin g) O) A := ρ.toRingHom.toAlgebra
    let J : Ideal A := Ideal.span (Set.range MvPowerSeries.X)
    have hf₀ : ((Ideal.Quotient.mkₐ O J).comp ((Algebra.ofId O A).comp e)).comp π =
        (Ideal.Quotient.mkₐ O J).comp ρ := by
      apply MvPolynomial.algHom_ext
      intro j
      simp only [AlgHom.coe_comp, Function.comp_apply, Ideal.Quotient.mkₐ_eq_mk, ρ,
        MvPolynomial.aeval_X, Algebra.ofId_apply]
      rw [eq_comm, Ideal.Quotient.eq, add_sub_cancel_left]
      exact Ideal.subset_span ⟨j, rfl⟩
    let f₀ : B →ₐ[MvPolynomial (Fin g) O] A ⧸ J :=
      { ((Ideal.Quotient.mkₐ O J).comp ((Algebra.ofId O A).comp e)).toRingHom with
        commutes' := fun p => AlgHom.congr_fun hf₀ p }
    obtain ⟨φ', hφ'⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete (I := J) f₀
    have hc : ∀ p, φ' (π p) = ρ p := fun p => φ'.commutes p
    let φ : B →ₐ[O] A := { φ'.toRingHom with
      commutes' := fun r => by
        show φ' (algebraMap O B r) = _
        rw [← π.commutes, hc, ρ.commutes] }
    have hφ : ∀ b, φ b = φ' b := fun _ => rfl
    have hJ : J ≤ RingHom.ker (MvPowerSeries.constantCoeff) := by
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      exact MvPowerSeries.constantCoeff_X i
    obtain ⟨v, hv⟩ := exists_lift_atPrime e S φ (fun b hb => by
      have e1 : Ideal.Quotient.mk J (φ' b) = Ideal.Quotient.mk J (algebraMap O A (e b)) :=
        AlgHom.congr_fun hφ' b
      rw [Ideal.Quotient.eq] at e1
      have e2 := hJ e1
      rw [RingHom.mem_ker, map_sub, sub_eq_zero] at e2
      rw [hφ, MvPowerSeries.isUnit_iff_constantCoeff, e2]
      exact (hb.map _).map _)
    refine ⟨v, fun i => ?_⟩
    simp only [x]
    rw [hv, map_sub, AlgHom.commutes, hφ, hc]
    simp [ρ]
end GlobalTheory.TorsionPres
