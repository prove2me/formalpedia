-- Prove2me | solution 1 for GlobalTheory.OriginCohom.finrank_homology
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T19:57:08.730154+00:00
-- url     : https://prove2.me/submissions/fa2a7dbb-dc06-4738-9652-6a86266b0157

import Mathlib
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_57.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_ExistsAwayFracOfMemHomLoc
import Definitions.hex_df.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CubeTotalComplexAcyclicOfSlicesInductionOnCard
import Definitions.hex_cf.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsLocalizedModuleResBasicOpenOfQcqs
import Definitions.hex_1b.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AcyclicityLemmaDepthDifferentialCokernelsFiniteL
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_db.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsFiniteProjectiveComplexQuasiIso
import Definitions.hex_7d.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MumfordBundleCechFiniteVanishesOffOrigin
import Definitions.hex_4e.hex_80.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthBallQuotientEqSumMulFdeg
import Definitions.hex_ab.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CokerDualMapEquivResidueFieldOfOrigin
import Definitions.hex_f2.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsRegularLocalRingAndRingKrullDimEqOfPolAV
import Definitions.hex_2f.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_FinrankMumfordBundleCechHomologyOrigin
import Theorems.hex_c7.hex_44.Thm_GlobalTheory_OriginCohom_nonempty_extendScalars_equiv
import Theorems.hex_68.hex_7d.Thm_GlobalTheory_OriginCohom_nonempty_homology_extendScalars_equiv
import Theorems.hex_81.hex_4b.Thm_GlobalTheory_AbLaw_SecOnR_flat
import Theorems.hex_05.hex_db.Thm_GlobalTheory_AbLaw_SecOnR_smul_def
import Theorems.hex_71.hex_f6.Thm_GlobalTheory_AbLaw_SecOn_flat
import Theorems.hex_03.hex_77.Thm_GlobalTheory_Descent_flat
import Theorems.hex_5c.hex_ca.Thm_GlobalTheory_IsQuasiRegularSeq_of_linearEquiv
import Theorems.hex_da.hex_f4.Thm_GlobalTheory_PointSupport_finiteLength_and_finrank_eq_length
import Theorems.hex_42.hex_03.Thm_GlobalTheory_exists_finite_projective_complex_quasiIso
import Theorems.hex_b1.hex_84.Thm_GlobalTheory_homology_of_free_complex_of_isFiniteLength
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry DirectSum TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AbLaw
open GlobalTheory GlobalTheory.OriginCohom
namespace GlobalTheory.OriginCohom
theorem _root_.solution (K : Type) [Field K] [IsAlgClosed K] (R : Type) [CommRing R] [Algebra K R]
    [Algebra.FiniteType K R] (χ₀ : R →ₐ[K] K) (O : Type) [CommRing O] [Algebra R O]
    [(RingHom.ker χ₀).IsPrime] [IsLocalization.AtPrime O (RingHom.ker χ₀)] [IsRegularLocalRing O]
    (g : ℕ) (hg : ringKrullDim O = g) (C : CochainComplex (ModuleCat.{0} R) ℕ)
    (hz : ∀ p, g < p → IsZero (C.X p)) (hflat : ∀ p, Module.Flat R (C.X p))
    (hfin : ∀ p, Module.Finite R (C.homology p))
    (hsupp : ∀ χ : R →ₐ[K] K, χ ≠ χ₀ → ∀ p, ∃ r : R, χ r ≠ 0 ∧ ∀ z : C.homology p, r • z = 0)
    (C' : CochainComplex (ModuleCat.{0} O) ℕ)
    (e : ((ModuleCat.extendScalars.{0, 0, 0} (algebraMap R O)).mapHomologicalComplex _).obj C ≅ C')
    (hq : ∀ (E : CochainComplex (ModuleCat.{0} O) ℕ) (φ : E ⟶ C'),
      (∀ p, Module.Free O (E.X p) ∧ Module.Finite O (E.X p)) →
      (∀ (R' : Type) [CommRing R'] [Algebra O R'], QuasiIso
        (((ModuleCat.extendScalars.{0, 0, 0} (algebraMap O R')).mapHomologicalComplex _).map φ)) →
      Nonempty ((Module.Dual O (E.X 0) ⧸ LinearMap.range (E.d 0 1).hom.dualMap) ≃ₗ[O]
        IsLocalRing.ResidueField O)) (n : ℕ) :
    Module.Finite K ((ModuleCat.restrictScalars (algebraMap K R)).obj (C.homology n)) ∧
      Module.finrank K ((ModuleCat.restrictScalars (algebraMap K R)).obj (C.homology n)) =
        if n = g then 1 else 0 := by
  have : Module.Flat R O := IsLocalization.flat O (RingHom.ker χ₀).primeCompl
  have hX (p : ℕ) : Nonempty (C'.X p ≃ₗ[O] O ⊗[R] C.X p) := by
    obtain ⟨e₁⟩ := nonempty_extendScalars_equiv O (C.X p)
    exact ⟨((HomologicalComplex.eval _ _ p).mapIso e.symm).toLinearEquiv ≪≫ₗ e₁⟩
  have hH (p : ℕ) : Nonempty (C'.homology p ≃ₗ[O] O ⊗[R] C.homology p) := by
    obtain ⟨e₁⟩ := nonempty_homology_extendScalars_equiv O C p
    exact ⟨(HomologicalComplex.homologyMapIso e.symm p).toLinearEquiv ≪≫ₗ e₁⟩
  obtain ⟨E, φ, hE0, hEfin, -, hEproj, hφ, -, hφ'⟩ :=
    exists_finite_projective_complex_quasiIso.{0, 0} C' g
      (fun p hp => by
        obtain ⟨e₁⟩ := hX p
        have := ModuleCat.isZero_iff_subsingleton.1 (hz p hp)
        exact ModuleCat.isZero_iff_subsingleton.2 e₁.toEquiv.subsingleton)
      (fun p => by
        obtain ⟨e₁⟩ := hX p
        have := hflat p
        exact Module.Flat.of_linearEquiv e₁)
      (fun p => by
        obtain ⟨e₁⟩ := hH p
        have := hfin p
        exact Module.Finite.equiv e₁.symm)
  have hfree (p : ℕ) : Module.Free O (E.X p) ∧ Module.Finite O (E.X p) := by
    have := hEfin p
    have := hEproj p
    exact ⟨Module.free_of_flat_of_isLocalRing, inferInstance⟩
  have hEH (p : ℕ) : Nonempty (E.homology p ≃ₗ[O] O ⊗[R] C.homology p) := by
    obtain ⟨e₁⟩ := hH p
    exact ⟨(asIso (HomologicalComplex.homologyMap φ p)).toLinearEquiv ≪≫ₗ e₁⟩
  have hlen (p : ℕ) :=
    letI : Module K (C.homology p) := Module.compHom _ (algebraMap K R)
    haveI : IsScalarTower K R (C.homology p) :=
      ⟨fun a r z => by rw [Algebra.smul_def, mul_smul]; rfl⟩
    haveI := hfin p
    PointSupport.finiteLength_and_finrank_eq_length K R χ₀ O (C.homology p)
      fun χ hχ => hsupp χ hχ p
  obtain ⟨h₁, h₂⟩ := homology_of_free_complex_of_isFiniteLength O g hg E hfree hE0
    (fun p => by
      obtain ⟨e₁⟩ := hEH p
      exact (hlen p).1.of_injective (f := e₁.toLinearMap) e₁.injective)
    (hq E φ hfree hφ')
  obtain ⟨e₁⟩ := hEH n
  obtain ⟨-, h₃, h₄⟩ := hlen n
  refine ⟨h₃, ?_⟩
  rw [← e₁.length_eq] at h₄
  split_ifs with hn
  · subst hn
    rw [h₂] at h₄
    exact_mod_cast h₄
  · have := ModuleCat.isZero_iff_subsingleton.1 (h₁ n hn)
    rw [Module.length_eq_zero] at h₄
    exact_mod_cast h₄
end GlobalTheory.OriginCohom
