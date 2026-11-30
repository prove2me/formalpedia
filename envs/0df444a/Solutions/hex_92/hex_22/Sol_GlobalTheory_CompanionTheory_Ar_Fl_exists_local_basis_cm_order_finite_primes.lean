-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Fl.exists_local_basis_cm_order.finite_primes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:50:43.344249+00:00
-- url     : https://prove2.me/submissions/dcb8c3f6-3814-422d-bd0b-bd4b5a994eac

import Definitions.hex_b9.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsTransition
import Definitions.hex_9a.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IntegersOfCmFieldConjStructure
import Definitions.hex_1e.hex_ea.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_DOkBasis
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_b2.hex_b2.Thm_GlobalTheory_Forms_coe_levelEquiv
import Theorems.hex_80.hex_53.Thm_GlobalTheory_Retract_isIntegral
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_f3.hex_80.Thm_GlobalTheory_coe_symplecticGroupMap
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.Forms.coe_levelEquiv
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.coe_symplecticGroupMap
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Fl.exists_local_basis_cm_order
variable (R : Type) [CommRing R] [IsDomain R] [CharZero R] (ℓ : ℕ) (hℓ : ℓ.Prime)
namespace GlobalTheory.CompanionTheory.Ar.Fl.exists_local_basis_cm_order
theorem _root_.solution [IsDedekindDomain R] [Module.Finite ℤ R] :
    {I : Ideal (Localization (primeTo R ℓ hℓ)) | I.IsPrime}.Finite := by
  have hint : ∀ P : Ideal R, P.IsPrime → Disjoint (primeTo R ℓ hℓ : Set R) P → P ≠ ⊥ → Ideal.span {(ℓ : R)} ≤ P := by
    intro P hP hdis hne
    obtain ⟨x, hxP, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hc := Ideal.comap_ne_bot_of_integral_mem (R := ℤ) hx0 hxP (Algebra.IsIntegral.isIntegral x)
    obtain ⟨m, hmP, hm0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hc
    have hN : ((m.natAbs : ℕ) : R) ∈ P := by
      rw [Ideal.mem_comap] at hmP
      rcases Int.natAbs_eq m with h | h
      · rw [h] at hmP
        simpa using hmP
      · rw [h] at hmP
        have := P.neg_mem_iff.mpr hmP
        simpa using this
    obtain ⟨e, n, hn, hmn⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Int.natAbs_ne_zero.mpr hm0) ℓ hℓ.one_lt.ne'
    rw [hmn, Nat.cast_mul, Nat.cast_pow] at hN
    rcases hP.mem_or_mem hN with h | h
    · rw [Ideal.span_singleton_le_iff_mem]
      exact hP.mem_of_pow_mem _ h
    · exact absurd h (Set.disjoint_left.mp hdis ⟨n, hn, rfl⟩)
  have hfree : Module.Free ℤ R := Module.free_of_finite_type_torsion_free'
  have hℓ0 : Ideal.span {(ℓ : R)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact_mod_cast hℓ.ne_zero
  haveI := Ideal.finiteQuotientOfFreeOfNeBot _ hℓ0
  have hfinI : Finite (Ideal (R ⧸ Ideal.span {(ℓ : R)})) :=
    Finite.of_injective (fun I : Ideal (R ⧸ Ideal.span {(ℓ : R)}) => (I : Set (R ⧸ Ideal.span {(ℓ : R)}))) SetLike.coe_injective
  have hfinU : {P : Ideal R | Ideal.span {(ℓ : R)} ≤ P}.Finite := by
    refine (Set.finite_range (fun K : Ideal (R ⧸ Ideal.span {(ℓ : R)}) => K.comap (Ideal.Quotient.mk _))).subset ?_
    intro P hP
    refine ⟨P.map (Ideal.Quotient.mk _), ?_⟩
    simp only
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
    exact sup_eq_left.mpr hP
  refine ((hfinU.insert ⊥).image (fun P => P.map (algebraMap R (Localization (primeTo R ℓ hℓ))))).subset ?_
  intro Q hQ
  have hQ' := (IsLocalization.isPrime_iff_isPrime_disjoint (primeTo R ℓ hℓ) _ Q).mp hQ
  refine ⟨Ideal.under R Q, ?_, IsLocalization.map_comap (primeTo R ℓ hℓ) _ Q⟩
  by_cases h0 : Ideal.under R Q = ⊥
  · exact Or.inl h0
  · exact Or.inr (hint _ hQ'.1 hQ'.2 h0)
end GlobalTheory.CompanionTheory.Ar.Fl.exists_local_basis_cm_order
