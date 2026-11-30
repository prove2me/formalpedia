-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.vertAt_eq_cycList
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:54:42.076923+00:00
-- url     : https://prove2.me/submissions/d1468a13-3aee-49de-9494-90c078ece983

import Mathlib
import Definitions.hex_78.hex_97.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_LocalAtPlaces
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_56.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_IntersectionNumberFieldEquiv
import Definitions.hex_f0.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_DivCycleMapLocalisation
import Definitions.hex_59.hex_01.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_IsMultiProjPrimeExtTo
import Definitions.hex_fd.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_VerticalNumberZeroOfHorizontalStatement
import Definitions.hex_70.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_VerticalNumberLocalCycle
import Theorems.hex_a8.hex_71.Thm_GlobalTheory_CompanionTheory_Ar_Num_ZpVert_vNumL_extTo
import Theorems.hex_c2.hex_a4.Thm_GlobalTheory_CompanionTheory_Ar_Num_ZpVert_divCycle_extTo
import Theorems.hex_5f.hex_7b.Thm_GlobalTheory_CompanionTheory_Ar_Num_ZpVert_isPrime_of_ne
import Theorems.hex_3e.hex_6d.Thm_GlobalTheory_CompanionTheory_Ar_Num_ZpVert_finsum_eq_mem
import Theorems.hex_0c.hex_d3.Thm_GlobalTheory_CompanionTheory_Ar_Num_ZpVert_extTo_comap
import Theorems.hex_a7.hex_da.Thm_GlobalTheory_CompanionTheory_Ar_Num_ZpVert_bijOn_comap
import Theorems.hex_dd.hex_8c.Thm_GlobalTheory_CompanionTheory_Ar_Num_ZpModel_mem_of_map_mem
import Theorems.hex_fe.hex_64.Thm_GlobalTheory_CompanionTheory_Ar_Num_zp_model
import Theorems.hex_4f.hex_ac.Thm_GlobalTheory_T_vertical_number_zero_of_horizontal
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_67.hex_41.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_mem_of_map_mem_a8a861175ce6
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
open GlobalTheory.CompanionTheory.Ar.Num.ZpVert
namespace GlobalTheory.CompanionTheory.Ar.Num
theorem _root_.solution : ∀ (K : Type) [Fintype K] [DecidableEq K] (ι : K → Type) [∀ k, Fintype (ι k)] (P : Ideal (MRing ι ℤ)) (D : ℕ), IsArithVar P (D + 1) → ∀ (p : Nat.Primes) (a : K → ℕ) (f : MRing ι ℤ), IsMultiHomog f a → f ∉ P → ∀ l : List (K → ℤ), l.length = D → vertAt p P f l = cycList (divCycle (extTo (ZP p) P) (MvPolynomial.map (Int.castRingHom (ZP p)) f)) l := by
  intro K _ _ ι _ P D hP p a f hf hfP l hl
  classical
  haveI : Fact (p : ℕ).Prime := ⟨p.2⟩
  obtain ⟨hirr, hmodel, -⟩ := zp_model K ι P D hP p
  have hfP' : MvPolynomial.map (Int.castRingHom (ZP p)) f ∉ extTo (ZP p) P :=
    fun h => hfP (ZpModel.mem_of_map_mem p hP.2.1.1 hP.2.2.1 h)
  have hf' : IsMultiHomog (MvPolynomial.map (Int.castRingHom (ZP p)) f) a := by
    intro d hd
    refine hf fun h0 => hd ?_
    rw [coeff_map, h0, map_zero]
  unfold vertAt cycList cycEval
  rw [finsum_eq_mem _ {W | divCycle P f W ≠ 0 ∧ (C ((p : ℕ) : ℤ) : MRing ι ℤ) ∈ W},
    finsum_eq_mem _ {W' | divCycle (extTo (ZP p) P) (MvPolynomial.map (Int.castRingHom (ZP p)) f) W' ≠ 0 ∧
        (C ((p : ℕ) : ZP p) : MRing ι (ZP p)) ∈ W'}]
  · symm
    refine finsum_mem_eq_of_bijOn _ (bijOn_comap p P f) ?_
    rintro W' ⟨hW', hp⟩
    have hWp : W'.IsPrime := isPrime_of_ne hW'
    have hQp : (C ((p : ℕ) : ℤ) : MRing ι ℤ) ∈ W'.comap (MvPolynomial.map (Int.castRingHom (ZP p))) := by
      show MvPolynomial.map (Int.castRingHom (ZP p)) (C ((p : ℕ) : ℤ) : MRing ι ℤ) ∈ W'
      rw [map_C]
      simpa using hp
    rw [divCycle_extTo p P f W' hWp]
    beta_reduce
    rw [if_pos hQp]
    congr 1
    have h := vNumL_extTo p (W'.comap (MvPolynomial.map (Int.castRingHom (ZP p)))) l
    rw [extTo_comap] at h
    exact h
  · intro W' hW'
    have h1 := left_ne_zero_of_mul hW'
    refine ⟨h1, ?_⟩
    by_contra hp
    have h0 := GlobalTheory.T.vertical_number_zero_of_horizontal (ZP p) ((p : ℕ) : ZP p) hirr K ι (extTo (ZP p) P) D hmodel a _ hf' hfP' W' h1 hp l hl
    exact right_ne_zero_of_mul hW' h0
  · intro W hW
    have h1 := left_ne_zero_of_mul hW
    refine ⟨h1, ?_⟩
    by_contra hp
    exact right_ne_zero_of_mul hW (if_neg hp)
end GlobalTheory.CompanionTheory.Ar.Num
