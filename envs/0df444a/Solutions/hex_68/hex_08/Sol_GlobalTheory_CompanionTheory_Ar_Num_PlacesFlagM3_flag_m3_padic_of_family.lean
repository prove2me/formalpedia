-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.PlacesFlagM3.flag_m3_padic_of_family
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T06:33:04.263353+00:00
-- url     : https://prove2.me/submissions/043c052d-8ada-44c0-9d96-a8e06cc1eabe

import Mathlib
import Definitions.hex_78.hex_97.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_LocalAtPlaces
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_74.hex_02.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_CycNumIntAndComb
import Definitions.hex_cc.hex_90.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FinitePlacesModelFamilyStatement
import Definitions.hex_c1.hex_36.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FlagM3PadicGlobal
import Theorems.hex_04.hex_20.Thm_GlobalTheory_CompanionTheory_Ar_Num_PlacesFlagM3_flag_m3_of_places
import Theorems.hex_55.hex_ab.Thm_GlobalTheory_CompanionTheory_Ar_Num_PlacesFlagM3_C_prime_notMem
import Theorems.hex_dd.hex_b4.Thm_GlobalTheory_T_finite_places_model_family
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_71.hex_47.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inl_cf800eeefdc0
import Theorems.hex_df.hex_31.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inr_5752766cb86f
import Theorems.hex_9a.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inl_e5151bbcbb99
import Theorems.hex_be.hex_39.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inr_05307116a180
import Theorems.hex_d2.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
import Theorems.hex_6e.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inr_d374066e8f0f
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inl_cf800eeefdc0
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inr_5752766cb86f
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inl_e5151bbcbb99
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inr_05307116a180
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inr_d374066e8f0f



set_option autoImplicit false
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top GroundTheory.Heights₂.Heights.ModelLeaves
open ReciprocityTheory.ChartRestriction.G.Geo (HermLine IsSmoothHerm IsArithVar IsHorizontal mcPts mCoordIdeal IsIntersectionFamily IsIntersectionSystem IntersectionSystem ptsIntegral geoNum charOf recR arInt ChartBundle chartRing)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.PlacesFlagM3
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {Ω : Type} [Field Ω] {y : (Σ k, ι k) → Ω}
variable {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Num.PlacesFlagM3
theorem _root_.solution {A : Type} [CommRing A] [Algebra A Ω] [IsDedekindDomain A] [Module.Finite ℤ A]
    (hinj : Function.Injective (algebraMap A Ω)) (hc : HasConstants ℤ A y) (D : ℕ)
    (hv : IsArithVar (mCoordIdeal y) (D + 1)) (p : Nat.Primes) (j : ℕ) (φ : Equiv.Perm (Ψ ⊕ Ψ))
    (S : Finset Nat.Primes) (T : LocPair ι ℤ (Ψ × Fin N)) (hT : T.IsVertOff (mCoordIdeal y) S)
    (Λ : Type) [Fintype Λ] (m : Λ → Ideal A) [∀ l, (m l).IsPrime] (hm : Function.Injective m)
    (hcov : ∀ n : Ideal A, n.IsPrime → (((p : ℕ) : A) ∈ n ↔ n ∈ Set.range m))
    (O : Λ → Type) [∀ l, CommRing (O l)] [∀ l, IsDomain (O l)] [∀ l, IsDiscreteValuationRing (O l)]
    [∀ l, Algebra A (O l)] [∀ l, IsLocalization.AtPrime (O l) (m l)] [∀ l, Algebra (O l) Ω]
    [∀ l, IsScalarTower A (O l) Ω] (fd : Λ → ℕ) (hfd : ∀ l, Nat.card (A ⧸ m l) = (p : ℕ) ^ fd l)
    (hloc : ∀ l, FlagChernComparison (pointIdeal (O l) y) D p j φ (T.map (Int.castRingHom (O l)))) :
    FlagChernComparison (extTo (ZP p) (mCoordIdeal y)) D p j φ (T.map (Int.castRingHom (ZP p))) := by
  have hnum := GlobalTheory.T.finite_places_model_family K ι Ω y A hinj hc D hv p Λ m hm hcov O fd hfd
  have hCp := C_prime_notMem hv.2.2.1 p
  have hconst : ∀ (R : Type) [CommRing R], MvPolynomial.map (Int.castRingHom R)
      (C ((p : ℕ) : ℤ) : MvPolynomial (Σ k, ι k) ℤ) = C ((p : ℕ) : R) := by
    intro R _
    simp
  refine flag_m3_of_places _ (fun l => pointIdeal (O l) y) fd D p j φ _
    (fun l => T.map (Int.castRingHom (O l))) (fun _ => rfl) (fun _ => rfl) ?_ ?_ ?_ hloc
  · intro i L hL
    obtain ⟨⟨bf, _, hbf, _, _⟩, hf, _, _⟩ := hT i
    exact hnum bf (T.f i) hbf hf L hL
  · intro i L hL
    obtain ⟨⟨_, bg, _, hbg, _⟩, _, hg, _⟩ := hT i
    exact hnum bg (T.g i) hbg hg L hL
  · intro L hL
    have h := hnum 0 (C ((p : ℕ) : ℤ)) (isWeightedHomogeneous_C _ _) hCp L hL
    simp only [hconst] at h
    exact h
end GlobalTheory.CompanionTheory.Ar.Num.PlacesFlagM3
