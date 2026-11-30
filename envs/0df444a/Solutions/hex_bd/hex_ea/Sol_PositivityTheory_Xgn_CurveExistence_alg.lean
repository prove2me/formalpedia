-- Prove2me | solution 1 for PositivityTheory.Xgn.CurveExistence.alg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:00:57.984542+00:00
-- url     : https://prove2.me/submissions/24d0c9df-4ce8-4207-ad74-0c67642be80d

import Mathlib
import Definitions.hex_47.hex_6f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GenericCentreSpecializes
import Definitions.hex_0f.hex_6c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LocalComponentsSurjective
import Definitions.hex_a6.hex_16.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_PropZ
import Definitions.hex_28.hex_18.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsCurveOfFunctionField
import Definitions.hex_b4.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueValuationRingLift
import Definitions.hex_1d.hex_e0.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ExistsPrimeDimOneAvoiding
import Definitions.hex_90.hex_75.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_JacobianSmoothness_RingKrullDimLeRingKrullDimQuotientAddOne
import Definitions.hex_5e.hex_a1.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ExistsCurveThroughSpecialPoint
import Theorems.hex_88.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_Flat_OrderAt_ne_zero
import Theorems.hex_24.hex_e5.Thm_GroundTheory_Arith_Abelian_Jacobian_exists_ringKrullDim_eq_trdeg
import Theorems.hex_df.hex_fc.Thm_GroundTheory_Arith_Abelian_Jacobian_height_add_ringKrullDim_quotient
import Theorems.hex_cd.hex_41.Thm_GroundTheory_Arith_Abelian_Jacobian_trdeg_eq_of_isFractionRing


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.CurveExistence
open IsLocalRing
namespace PositivityTheory.Xgn.CurveExistence
theorem _root_.solution (O B S D : Type) [CommRing O] [IsLocalRing O] [CommRing B] [Algebra O B] [Algebra.FiniteType O B]
    (m : Ideal B) [hm : m.IsMaximal] [CommRing S] [Algebra B S] [IsLocalization.AtPrime S m]
    [CommRing D] [IsDomain D] (π : S →+* D) (hπ : Function.Surjective π) (hd : ringKrullDim D = 1)
    (h0 : ∀ o ∈ maximalIdeal O, π (algebraMap B S (algebraMap O B o)) = 0) :
    ∃ (_ : Algebra (ResidueField O) (FractionRing D)),
      (∀ o, algebraMap (ResidueField O) (FractionRing D) (residue O o) =
        algebraMap D (FractionRing D) (π (algebraMap B S (algebraMap O B o)))) ∧
      (⊤ : IntermediateField (ResidueField O) (FractionRing D)).FG ∧
      Algebra.trdeg (ResidueField O) (FractionRing D) = 1 := by
  let χ : B →+* D := π.comp (algebraMap B S)
  let p : Ideal B := RingHom.ker χ
  haveI hp : p.IsPrime := RingHom.ker_isPrime χ
  have hpm : p ≤ m := fun b hb => by
    by_contra hbm
    have hu : IsUnit (algebraMap B S b) := IsLocalization.map_units S (⟨b, hbm⟩ : m.primeCompl)
    exact (hu.map π).ne_zero hb
  let B' := B ⧸ p
  let c : ResidueField O →+* B' := Ideal.Quotient.lift (maximalIdeal O)
    ((Ideal.Quotient.mk p).comp (algebraMap O B)) fun o ho => Ideal.Quotient.eq_zero_iff_mem.2 (h0 o ho)
  letI : Algebra (ResidueField O) B' := c.toAlgebra
  haveI : IsScalarTower O (ResidueField O) B' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Algebra.FiniteType O B' := inferInstanceAs (Algebra.FiniteType O (B ⧸ p))
  haveI : Algebra.FiniteType (ResidueField O) B' := Algebra.FiniteType.of_restrictScalars_finiteType O _ _
  letI : Algebra B' D := (RingHom.kerLift χ).toAlgebra
  have hinj : Function.Injective (algebraMap B' D) := RingHom.kerLift_injective χ
  have hab : ∀ b : B, algebraMap B' D (Ideal.Quotient.mk p b) = π (algebraMap B S b) := fun _ => rfl
  let m' : Ideal B' := m.map (Ideal.Quotient.mk p)
  have hcm : m'.comap (Ideal.Quotient.mk p) = m := by
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker,
      sup_eq_left.2 hpm]
  haveI hm' : m'.IsMaximal :=
    (Ideal.map_eq_top_or_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective hm).resolve_left fun h => by
      apply hm.ne_top
      rw [← hcm]
      change Ideal.comap _ (Ideal.map _ _) = _
      rw [h, Ideal.comap_top]
  have hmem : ∀ b : B, Ideal.Quotient.mk p b ∈ m' ↔ b ∈ m := fun b => by
    rw [← Ideal.mem_comap, hcm]
  haveI : IsLocalization.AtPrime D m' := by
    refine ⟨⟨?_, ?_, ?_⟩⟩
    · rintro ⟨y, hy⟩
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      have hb : b ∉ m := fun h => hy ((hmem b).2 h)
      exact (IsLocalization.map_units S (⟨b, hb⟩ : m.primeCompl)).map π
    · intro z
      obtain ⟨t, rfl⟩ := hπ z
      obtain ⟨⟨a, b⟩, e⟩ := IsLocalization.surj m.primeCompl t
      refine ⟨⟨Ideal.Quotient.mk p a, ⟨Ideal.Quotient.mk p b, fun h => b.2 ((hmem b).1 h)⟩⟩, ?_⟩
      change π t * π (algebraMap B S b) = π (algebraMap B S a)
      rw [← map_mul, e]
    · intro a b e
      exact ⟨1, by rw [hinj e]⟩
  have hht : (m'.height : WithBot ℕ∞) = 1 := by
    rw [← IsLocalization.AtPrime.ringKrullDim_eq_height m' D, hd]
  have hB' : ringKrullDim B' = 1 := by
    rw [← GroundTheory.Arith.Abelian.Jacobian.height_add_ringKrullDim_quotient (ResidueField O) m', hht,
      ringKrullDim_eq_zero_of_isField ((Ideal.Quotient.maximal_ideal_iff_isField_quotient m').1 hm'), add_zero]
  obtain ⟨n, hn, htr⟩ := GroundTheory.Arith.Abelian.Jacobian.exists_ringKrullDim_eq_trdeg (ResidueField O) (A := B')
  have hn1 : n = 1 := by
    rw [hB'] at hn
    exact_mod_cast hn.symm
  subst hn1
  letI : Algebra (ResidueField O) D := ((algebraMap B' D).comp c).toAlgebra
  haveI : IsScalarTower (ResidueField O) B' D := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : FaithfulSMul B' D := (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  haveI : Algebra.IsAlgebraic B' D := IsLocalization.isAlgebraic D m'.primeCompl
  haveI : FaithfulSMul (ResidueField O) B' := (faithfulSMul_iff_algebraMap_injective _ _).2 c.injective
  have hD : Algebra.trdeg (ResidueField O) D = 1 := by
    rw [← trdeg_add_eq (ResidueField O) B' (A := D), trdeg_eq_zero (R := B') (A := D), add_zero, htr, Nat.cast_one]
  refine ⟨inferInstance, fun o => rfl, ?_, ?_⟩
  · rw [IntermediateField.fg_top_iff]
    haveI : Algebra.EssFiniteType B' D := Algebra.EssFiniteType.of_isLocalization D m'.primeCompl
    haveI : Algebra.EssFiniteType D (FractionRing D) :=
      Algebra.EssFiniteType.of_isLocalization _ (nonZeroDivisors D)
    haveI := Algebra.EssFiniteType.comp (ResidueField O) B' D
    exact Algebra.EssFiniteType.comp (ResidueField O) D _
  · rw [GroundTheory.Arith.Abelian.Jacobian.trdeg_eq_of_isFractionRing (ResidueField O) (A := D), hD]
end PositivityTheory.Xgn.CurveExistence
