-- Prove2me | solution 1 for SymBoolFunc.isResilient_iff_cubeFourierCoeff
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T20:49:16.446378+00:00
-- url     : https://prove2.me/submissions/d4b86b05-e0d9-48fc-acbe-11c191bddd2d

import Mathlib
import Definitions.hex_47.hex_94.Def_SymBoolFunc_Basic
import Definitions.hex_38.hex_e7.Def_SymBoolFunc_Moments
import Definitions.hex_42.hex_d2.Def_SymBoolFunc_Cube
import Definitions.hex_87.hex_21.Def_SymBoolFunc_Multilinear
import Definitions.hex_38.hex_90.Def_SymBoolFunc_Degree
import Definitions.hex_7c.hex_80.Def_SymBoolFunc_BinomialTransform
import Definitions.hex_b0.hex_d4.Def_SymBoolFunc_DegreeMoments
import Definitions.hex_8b.hex_f0.Def_SymBoolFunc_BinomialTilt
import Definitions.hex_18.hex_a6.Def_SymBoolFunc_BinomialWeights
import Definitions.hex_71.hex_b6.Def_SymBoolFunc_Coordinates
import Definitions.hex_98.hex_4c.Def_SymBoolFunc_StandingParameters
import Definitions.hex_3f.hex_7c.Def_SymBoolFunc_HankelRank
import Definitions.hex_f8.hex_27.Def_SymBoolFunc_FiniteRecurrence
import Definitions.hex_cf.hex_7a.Def_SymBoolFunc_TwoSidedRecurrence
import Definitions.hex_97.hex_af.Def_SymBoolFunc_SequencePolynomial
import Definitions.hex_34.hex_21.Def_SymBoolFunc_MinimalPolynomial
import Definitions.hex_62.hex_9b.Def_SymBoolFunc_CircleCoefficients
import Definitions.hex_f5.hex_8c.Def_SymBoolFunc_FlatWindow
import Definitions.hex_4d.hex_bd.Def_SymBoolFunc_FlatteningPolynomial
import Definitions.hex_ea.hex_38.Def_SymBoolFunc_DeterminantSize
import Definitions.hex_e5.hex_2c.Def_SymBoolFunc_AsymptoticParameters
import Definitions.hex_f9.hex_b9.Def_SymBoolFunc_CentralRationalStructure
import Definitions.hex_f8.hex_c3.Def_SymBoolFunc_CentralRecurrenceTheorem
import Definitions.hex_ca.hex_9d.Def_SymBoolFunc_AgreementInterval
import Definitions.hex_b9.hex_ef.Def_SymBoolFunc_AnalyticCircleSeries
import Definitions.hex_62.hex_2a.Def_SymBoolFunc_Companion
import Definitions.hex_24.hex_f3.Def_SymBoolFunc_CoefficientNorm
import Definitions.hex_ab.hex_57.Def_SymBoolFunc_ConfluentProducts
import Definitions.hex_f7.hex_3d.Def_SymBoolFunc_CyclotomicFactorization
import Definitions.hex_aa.hex_09.Def_SymBoolFunc_PadicBounds
import Definitions.hex_e6.hex_69.Def_SymBoolFunc_RecurrenceArithmetic
import Definitions.hex_09.hex_6a.Def_SymBoolFunc_AngularCount
import Definitions.hex_20.hex_b5.Def_SymBoolFunc_RationalCoeff
import Definitions.hex_2f.hex_0a.Def_SymBoolFunc_CoefficientHilbertSpace
import Definitions.hex_d8.hex_a9.Def_SymBoolFunc_ModelSpace
import Definitions.hex_d4.hex_9b.Def_SymBoolFunc_GeometricTails
import Definitions.hex_07.hex_86.Def_SymBoolFunc_EndpointTest
import Definitions.hex_4f.hex_ec.Def_SymBoolFunc_Prediction
import Definitions.hex_65.hex_ad.Def_SymBoolFunc_RationalFilter
import Definitions.hex_e5.hex_8c.Def_SymBoolFunc_Separation
import Definitions.hex_8e.hex_e9.Def_SymBoolFunc_Heights
import Definitions.hex_f3.hex_33.Def_SymBoolFunc_CircleWeights
import Definitions.hex_0b.hex_01.Def_SymBoolFunc_ContourIdentity
import Definitions.hex_d4.hex_6e.Def_SymBoolFunc_AveragedRays
import Definitions.hex_c4.hex_04.Def_SymBoolFunc_AnnihilatorApprox
import Definitions.hex_b2.hex_1e.Def_SymBoolFunc_FarSector
import Definitions.hex_ae.hex_18.Def_SymBoolFunc_ElementaryEndpointTest
import Definitions.hex_4f.hex_90.Def_SymBoolFunc_EndpointComparison
import Definitions.hex_6c.hex_28.Def_SymBoolFunc_RectangleResidues
import Definitions.hex_b1.hex_b1.Def_SymBoolFunc_RootCountPairing
import Definitions.hex_c4.hex_c8.Def_SymBoolFunc_RootCountFactors
import Definitions.hex_38.hex_a8.Def_SymBoolFunc_RootCountContour
import Definitions.hex_44.hex_2b.Def_SymBoolFunc_RootCountCore
import Definitions.hex_05.hex_1d.Def_SymBoolFunc_BooleanFourier
import Definitions.hex_64.hex_30.Def_SymBoolFunc_ResilientFunctions

section

theorem ite_eq_left {α : Sort*} {p : Prop} [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := if_pos h

theorem ite_eq_right {α : Sort*} {p : Prop} [Decidable p] {a b : α} (h : ¬p) :
    (if p then a else b) = b := if_neg h

end

section

namespace SymBoolFunc

open Finset

variable {n : ℕ}

/-- A character supported in `S` is constant on each subcube fixing `S`. -/
theorem cubeCharacter_of_inter_eq {T S a V : Cube n} (hT : T ⊆ S) (hV : V ∩ S = a) :
    cubeCharacter T V = cubeCharacter T a := by
  subst hV
  have he : T ∩ (V ∩ S) = T ∩ V := by
    ext i
    have hi := @hT i
    simp only [mem_inter]
    tauto
  simp only [cubeCharacter_eq_neg_one_pow, he]

/-- The characters supported in `S` detect each subcube fixing `S`. -/
theorem sum_powerset_cubeCharacter_mul (S a V : Cube n) (ha : a ⊆ S) :
    ∑ T ∈ S.powerset, cubeCharacter T V * cubeCharacter T a =
      if V ∩ S = a then (2 : ℝ) ^ S.card else 0 := by
  have he := prod_one_add (s := S) (f := fun i ↦ signedCoordinate V i * signedCoordinate a i)
  simp only [prod_mul_distrib] at he
  change (∏ i ∈ S, (1 + signedCoordinate V i * signedCoordinate a i)) =
    ∑ T ∈ S.powerset, cubeCharacter T V * cubeCharacter T a at he
  rw [← he]
  by_cases h : V ∩ S = a
  · rw [ite_eq_left h]
    have hfactor : ∀ i ∈ S, 1 + signedCoordinate V i * signedCoordinate a i = 2 := by
      intro i hi
      have hiff : i ∈ V ↔ i ∈ a := by rw [← h]; simp [hi]
      unfold signedCoordinate
      by_cases hv : i ∈ V
      · simp only [hv, hiff.mp hv, ite_true]; norm_num
      · have hna : i ∉ a := fun hia ↦ hv (hiff.mpr hia)
        simp only [hv, hna, ite_false]; norm_num
    rw [prod_congr rfl hfactor, prod_const]
  · rw [ite_eq_right h]
    have hex : ∃ i ∈ S, ¬(i ∈ V ↔ i ∈ a) := by
      by_contra hc
      push Not at hc
      apply h
      ext i
      simp only [mem_inter]
      constructor
      · rintro ⟨hv, hs⟩
        exact (hc i hs).mp hv
      · intro hia
        exact ⟨(hc i (ha hia)).mpr hia, ha hia⟩
    obtain ⟨i, hi, hne⟩ := hex
    apply prod_eq_zero hi
    unfold signedCoordinate
    by_cases hv : i ∈ V <;> by_cases hia : i ∈ a <;> simp_all

/-- Resilience as the vanishing of the low Fourier coefficients. -/
theorem isResilient_iff_cubeFourierCoeff__sol {t : ℕ} (ht : t ≤ n) (u : Cube n → ℝ) :
    IsResilient t u ↔ ∀ S : Cube n, S.card ≤ t → cubeFourierCoeff u S = 0 := by
  constructor
  · intro hres T hT
    obtain ⟨S, hsub, -, hcard⟩ := exists_subsuperset_card_eq (subset_univ T) hT (by simpa using ht)
    unfold cubeFourierCoeff
    have hfib : (∑ V : Cube n, u V * cubeCharacter T V) =
        ∑ a ∈ S.powerset, ∑ V ∈ univ.filter (fun V ↦ V ∩ S = a),
          u V * cubeCharacter T V :=
      (sum_fiberwise_of_maps_to (fun V _ ↦ mem_powerset.mpr inter_subset_right) _).symm
    rw [hfib, sum_eq_zero, mul_zero]
    intro a ha
    calc
      _ = ∑ V ∈ univ.filter (fun V ↦ V ∩ S = a), u V * cubeCharacter T a :=
        sum_congr rfl fun V hV ↦ by
          rw [cubeCharacter_of_inter_eq hsub (mem_filter.mp hV).2]
      _ = (∑ V ∈ univ.filter (fun V ↦ V ∩ S = a), u V) * cubeCharacter T a :=
        (sum_mul _ _ _).symm
      _ = 0 := by rw [hres S hcard a ha, zero_mul]
  · intro hF S hS a ha
    have ha' : a ⊆ S := mem_powerset.mp ha
    have hsum (T : Cube n) (hT : T ∈ S.powerset) :
        (∑ V : Cube n, u V * cubeCharacter T V) = 0 := by
      have hc := hF T ((card_le_card (mem_powerset.mp hT)).trans hS.le)
      unfold cubeFourierCoeff at hc
      exact (mul_eq_zero.mp hc).resolve_left (by positivity)
    have hkey : (2 : ℝ) ^ S.card * ∑ V ∈ univ.filter (fun V ↦ V ∩ S = a), u V = 0 := by
      calc
        _ = ∑ V : Cube n, u V * (if V ∩ S = a then (2 : ℝ) ^ S.card else 0) := by
          rw [sum_filter, mul_sum]
          apply sum_congr rfl
          intro V _
          split_ifs <;> ring
        _ = ∑ V : Cube n, u V *
            ∑ T ∈ S.powerset, cubeCharacter T V * cubeCharacter T a := by
          simp only [sum_powerset_cubeCharacter_mul S a _ ha']
        _ = ∑ T ∈ S.powerset, (∑ V : Cube n, u V * cubeCharacter T V) *
            cubeCharacter T a := by
          simp only [mul_sum, sum_mul]
          rw [sum_comm]
          apply sum_congr rfl
          intro T _
          apply sum_congr rfl
          intro V _
          ring
        _ = 0 := sum_eq_zero fun T hT ↦ by rw [hsum T hT, zero_mul]
    exact (mul_eq_zero.mp hkey).resolve_left (by positivity)

end SymBoolFunc

end

theorem solution : type_of% @SymBoolFunc.isResilient_iff_cubeFourierCoeff__sol := @SymBoolFunc.isResilient_iff_cubeFourierCoeff__sol
