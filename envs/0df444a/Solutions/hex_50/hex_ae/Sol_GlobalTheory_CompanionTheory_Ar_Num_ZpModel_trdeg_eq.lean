-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.ZpModel.trdeg_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T09:49:39.057302+00:00
-- url     : https://prove2.me/submissions/95390397-6b58-4d29-a92d-1bfda004f1b5

import Mathlib
import Definitions.hex_78.hex_97.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_LocalAtPlaces
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_9a.hex_34.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PDvrConeDimTrdeg
import Definitions.hex_33.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_AssemblyDimensionInequality
import Definitions.hex_84.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_IsVerticalDivOfIsVerticalDivisorAlt
import Definitions.hex_59.hex_01.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_IsMultiProjPrimeExtTo
import Theorems.hex_16.hex_0a.Thm_GlobalTheory_CompanionTheory_Ar_Num_ZpModel_algebraMap_eq
import Theorems.hex_09.hex_ca.Thm_GlobalTheory_CompanionTheory_Ar_Num_ZpModel_disjoint_consts
import Theorems.hex_f1.hex_d1.Thm_GlobalTheory_CompanionTheory_Ar_Num_ZpModel_isPrime_extTo
import Theorems.hex_20.hex_45.Thm_GlobalTheory_CompanionTheory_Ar_Num_ZpModel_comap_extTo
import Theorems.hex_42.hex_50.Thm_GlobalTheory_CompanionTheory_Ar_Num_ZpModel_comap_C_extTo
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top GroundTheory.Heights₂.Heights.ModelLeaves
open ReciprocityTheory.ChartRestriction.G.Geo (HermLine IsSmoothHerm IsArithVar IsHorizontal mcPts mCoordIdeal IsIntersectionFamily IsIntersectionSystem IntersectionSystem ptsIntegral geoNum charOf recR arInt ChartBundle chartRing)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.ZpModel
noncomputable section
attribute [local instance] MvPolynomial.algebraMvPolynomial
variable {K : Type} (ι : K → Type) (p : Nat.Primes)
attribute [local instance] isLocalization_consts
variable {ι} {P : Ideal (MRing ι ℤ)}
namespace GlobalTheory.CompanionTheory.Ar.Num.ZpModel
theorem _root_.solution (hP : P.IsPrime) (hC : P.comap (C : ℤ →+* MRing ι ℤ) = ⊥) :
    Algebra.trdeg (ZP p) (MRing ι (ZP p) ⧸ extTo (ZP p) P) = Algebra.trdeg ℤ (MRing ι ℤ ⧸ P) := by
  haveI : (extTo (ZP p) P).IsPrime := isPrime_extTo p hP hC
  haveI := hP
  have hφ : Function.Injective (quotHom p P) :=
    Ideal.quotientMap_injective' (comap_extTo p hP hC).le
  let _ : Algebra (MRing ι ℤ ⧸ P) (MRing ι (ZP p) ⧸ extTo (ZP p) P) := (quotHom p P).toAlgebra
  have : @IsScalarTower ℤ (MRing ι ℤ ⧸ P) (MRing ι (ZP p) ⧸ extTo (ZP p) P)
      Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq' (RingHom.ext_int _ _)
  have : @IsScalarTower ℤ (ZP p) (MRing ι (ZP p) ⧸ extTo (ZP p) P)
      Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq' (RingHom.ext_int _ _)
  have : FaithfulSMul (MRing ι ℤ ⧸ P) (MRing ι (ZP p) ⧸ extTo (ZP p) P) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 hφ
  have : @FaithfulSMul ℤ (MRing ι ℤ ⧸ P) Algebra.toSMul := by
    refine (faithfulSMul_iff_algebraMap_injective ℤ (MRing ι ℤ ⧸ P)).2
      ((injective_iff_map_eq_zero (algebraMap ℤ (MRing ι ℤ ⧸ P))).2 fun a ha => ?_)
    have h : (C a : MRing ι ℤ) ∈ P := Ideal.Quotient.eq_zero_iff_mem.1 (by simpa using ha)
    have h' : a ∈ P.comap (C : ℤ →+* MRing ι ℤ) := h
    rw [hC] at h'
    exact (Submodule.mem_bot _).1 h'
  have : FaithfulSMul (ZP p) (MRing ι (ZP p) ⧸ extTo (ZP p) P) := by
    refine (faithfulSMul_iff_algebraMap_injective _ _).2
      ((injective_iff_map_eq_zero (algebraMap (ZP p) (MRing ι (ZP p) ⧸ extTo (ZP p) P))).2 fun a ha => ?_)
    have h : (C a : MRing ι (ZP p)) ∈ extTo (ZP p) P :=
      Ideal.Quotient.eq_zero_iff_mem.1 (show Ideal.Quotient.mk (extTo (ZP p) P) (C a) = 0 from ha)
    have h' : a ∈ (extTo (ZP p) P).comap (C : ZP p →+* MRing ι (ZP p)) := h
    rw [comap_C_extTo p hP hC] at h'
    exact (Submodule.mem_bot _).1 h'
  have : @FaithfulSMul ℤ (ZP p) Algebra.toSMul :=
    (faithfulSMul_iff_algebraMap_injective ℤ (ZP p)).2
      (IsLocalization.injective (ZP p) (M := (Ideal.span {((p : ℕ) : ℤ)}).primeCompl)
        (Ideal.primeCompl_le_nonZeroDivisors _))
  have : Algebra.IsAlgebraic ℤ (ZP p) :=
    IsLocalization.isAlgebraic (ZP p) (Ideal.span {((p : ℕ) : ℤ)}).primeCompl
  have : Algebra.IsAlgebraic (MRing ι ℤ ⧸ P) (MRing ι (ZP p) ⧸ extTo (ZP p) P) := by
    refine ⟨fun b => ?_⟩
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective b
    obtain ⟨⟨s, m⟩, rfl⟩ := IsLocalization.mk'_surjective (consts ι p) g
    have hspec := IsLocalization.mk'_spec (MRing ι (ZP p)) s m
    let y := algebraMap (MRing ι ℤ ⧸ P) (MRing ι (ZP p) ⧸ extTo (ZP p) P)
      (Ideal.Quotient.mk P (m : MRing ι ℤ))
    have hy0 : y ≠ 0 := by
      refine (map_ne_zero_iff _ hφ).2 fun h => ?_
      exact Set.disjoint_left.1 (disjoint_consts p hC) m.2 (Ideal.Quotient.eq_zero_iff_mem.1 h)
    refine IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero hy0) (isAlgebraic_algebraMap _) ?_
    have : y * Ideal.Quotient.mk (extTo (ZP p) P) (IsLocalization.mk' (MRing ι (ZP p)) s m) =
        algebraMap (MRing ι ℤ ⧸ P) (MRing ι (ZP p) ⧸ extTo (ZP p) P) (Ideal.Quotient.mk P s) := by
      change quotHom p P _ * _ = quotHom p P _
      have e : ∀ t : MRing ι ℤ, quotHom p P (Ideal.Quotient.mk P t) =
          Ideal.Quotient.mk (extTo (ZP p) P) (algebraMap (MRing ι ℤ) (MRing ι (ZP p)) t) := by
        intro t
        rw [algebraMap_eq]
        exact Ideal.quotientMap_mk
      rw [e, e, ← map_mul, mul_comm, hspec]
    rw [this]
    exact isAlgebraic_algebraMap _
  have h1 := trdeg_add_eq ℤ (ZP p) (A := MRing ι (ZP p) ⧸ extTo (ZP p) P)
  have h2 := trdeg_add_eq ℤ (MRing ι ℤ ⧸ P) (A := MRing ι (ZP p) ⧸ extTo (ZP p) P)
  rw [trdeg_eq_zero (R := ℤ) (A := ZP p), zero_add] at h1
  rw [trdeg_eq_zero (R := MRing ι ℤ ⧸ P) (A := MRing ι (ZP p) ⧸ extTo (ZP p) P), add_zero] at h2
  exact h1.trans h2.symm
end GlobalTheory.CompanionTheory.Ar.Num.ZpModel
