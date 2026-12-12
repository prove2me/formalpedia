-- Prove2me | solution 1 for GlobalTheory.T.exists_inclusion_cyclotomicAwayRing_finite_etale
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T20:55:29.509542+00:00
-- url     : https://prove2.me/submissions/843f4b5e-abb2-4808-a4ec-96fe645aaa77

import Mathlib
import Definitions.hex_98.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInclusionCyclotomicAwayRingFiniteEtale
import Definitions.hex_3f.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SRelOneOneIff
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_5b.hex_d7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__SiegelToroidalIntegral_e42d91fa8fb07a06
import Definitions.hex_07.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInclusionCyclotomicAwayRingFiniteEtaleStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZM GlobalTheory.SiegLev GlobalTheory.SiegelTor
open scoped CategoryTheory.Obj
set_option maxHeartbeats 1000000

noncomputable section

open Polynomial

private def invNatAway (m : ℕ) : cycAway m :=
  ⟨(m : ℂ)⁻¹, Subring.subset_closure (Or.inr rfl)⟩

private lemma mul_invNatAway {m : ℕ} (hm : m ≠ 0) :
    (m : cycAway m) * invNatAway m = 1 := by
  apply Subtype.ext
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hm : (m : ℂ) ≠ 0)

private lemma pow_zetaAway {m : ℕ} (hm : m ≠ 0) : zetaAway m ^ m = 1 := by
  apply Subtype.ext
  exact (Complex.isPrimitiveRoot_exp m hm).pow_eq_one

private lemma map_invNatAway {R : Type*} [CommRing R] {m : ℕ} (hm : m ≠ 0)
    (f : R →+* cycAway m) {y : R} (hy : (m : R) * y = 1) : f y = invNatAway m := by
  have h : (m : cycAway m) * f y = 1 := by simpa using congrArg f hy
  calc
    f y = 1 * f y := by rw [_root_.one_mul]
    _ = invNatAway m * ((m : cycAway m) * f y) := by
      rw [← _root_.mul_assoc, _root_.mul_comm (invNatAway m), mul_invNatAway hm]
    _ = invNatAway m := by rw [h, _root_.mul_one]

private lemma surjective_cycAway {R : Type*} [CommRing R] {m : ℕ}
    (f : R →+* cycAway m) (hz : zetaAway m ∈ f.range) (hi : invNatAway m ∈ f.range) :
    Function.Surjective f := by
  have h : cycAway m ≤ f.range.map (cycAway m).subtype := by
    apply Subring.closure_le.mpr
    rintro _ (rfl | rfl)
    · exact ⟨zetaAway m, hz, rfl⟩
    · exact ⟨invNatAway m, hi, rfl⟩
  intro x
  obtain ⟨b, hb, he⟩ := h x.property
  obtain ⟨a, ha⟩ := hb
  exact ⟨a, ha.trans (Subtype.ext he)⟩

private lemma etale_int_cycAway {m : ℕ} (hm : m ≠ 0) : Algebra.Etale ℤ (cycAway m) := by
  let P : StandardEtalePair ℤ :=
    { f := X ^ m - C 1
      monic_f := monic_X_pow_sub_C 1 hm
      g := C (m : ℤ)
      cond := by
        refine ⟨X, - C (m : ℤ), 1, ?_⟩
        rw [derivative_sub, derivative_C, sub_zero, derivative_X_pow,
          _root_.mul_assoc, ← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hm), pow_one]
        simp only [map_one]
        ring }
  have hx : P.HasMap (zetaAway m) := by
    constructor
    · simp [P, pow_zetaAway hm]
    · simpa [P] using (GlobalTheory.SiegelTor.isUnit_natCast hm)
  let f := P.lift (zetaAway m) hx
  have hf : Function.Surjective f := by
    apply surjective_cycAway f.toRingHom
    · exact ⟨P.X, P.lift_X _ _⟩
    · have hUnit : IsUnit (m : P.Ring) := by
        simpa [P] using P.hasMap_X.2
      exact ⟨↑(hUnit.unit⁻¹), map_invNatAway hm f.toRingHom (by
        simpa only [hUnit.unit_spec] using Units.mul_inv hUnit.unit)⟩
  let _ : Algebra.FormallyUnramified ℤ (cycAway m) := .of_surjective f hf
  let _ : Algebra.FiniteType ℤ (cycAway m) := .of_surjective f hf
  let _ : Algebra.FinitePresentation ℤ (cycAway m) :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  exact Algebra.Etale.of_formallyUnramified_of_flat

private lemma finite_cycAway {n N : ℕ} (hN : N ≠ 0) {j : cycAway n →+* cycAway N}
    (hu : IsUnit (N : cycAway n)) : j.Finite := by
  let _ : Algebra (cycAway n) (cycAway N) := j.toAlgebra
  let p : (cycAway n)[X] := X ^ N - C 1
  let f : AdjoinRoot p →ₐ[cycAway n] cycAway N :=
    AdjoinRoot.liftAlgHom p (Algebra.ofId _ _) (zetaAway N) (by simp [p, pow_zetaAway hN])
  have hf : Function.Surjective f := by
    apply surjective_cycAway f.toRingHom
    · exact ⟨AdjoinRoot.root p, AdjoinRoot.liftAlgHom_root p _ _ _⟩
    · refine ⟨algebraMap (cycAway n) (AdjoinRoot p) ↑(hu.unit⁻¹), ?_⟩
      rw [show f.toRingHom (algebraMap (cycAway n) (AdjoinRoot p) ↑(hu.unit⁻¹)) =
        j ↑(hu.unit⁻¹) from f.commutes _]
      exact map_invNatAway hN j (by simpa only [hu.unit_spec] using Units.mul_inv hu.unit)
  let _ : Module.Finite (cycAway n) (AdjoinRoot p) := (monic_X_pow_sub_C 1 hN).finite_adjoinRoot
  exact Module.Finite.of_surjective f.toLinearMap hf

theorem solution : ∀ n N : ℕ, N ≠ 0 → n ∣ N →
    ∃ j : cycAway n →+* cycAway N, Function.Injective j ∧
      j (zetaAway n) = zetaAway N ^ (N / n) ∧
      ((∃ a, N ∣ n ^ a) → IsFinite (spMap j) ∧ Etale (spMap j) ∧ Surjective (spMap j)) := by
  intro n N hN hd
  have hn : n ≠ 0 := fun h ↦ hN (by simpa [h] using hd)
  let j := Subring.inclusion (cycAway_le_of_dvd hN hd)
  have hj : Function.Injective j := Subring.inclusion_injective _
  refine ⟨j, hj, Subtype.ext (zeta_pow_div_of_dvd hN hd).symm, ?_⟩
  rintro ⟨a, ha⟩
  have hu : IsUnit (N : cycAway n) :=
    isUnit_of_dvd_unit (Nat.cast_dvd_cast ha) (by
      simpa only [Nat.cast_pow] using (GlobalTheory.SiegelTor.isUnit_natCast hn).pow a)
  have hfin := finite_cycAway hN (j := j) hu
  have het : j.Etale := by
    let _ : Algebra (cycAway n) (cycAway N) := j.toAlgebra
    let _ : Algebra.Etale ℤ (cycAway n) := etale_int_cycAway hn
    let _ : Algebra.Etale ℤ (cycAway N) := etale_int_cycAway hN
    exact Algebra.Etale.of_restrictScalars ℤ (cycAway n) (cycAway N)
  exact ⟨(IsFinite.SpecMap_iff (CommRingCat.ofHom j)).mpr hfin,
    (HasRingHomProperty.Spec_iff (P := @Etale)).mpr het,
    ⟨hfin.to_isIntegral.comap_surjective hj⟩⟩
