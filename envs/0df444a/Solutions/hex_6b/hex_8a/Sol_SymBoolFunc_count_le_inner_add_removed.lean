-- Prove2me | solution 1 for SymBoolFunc.count_le_inner_add_removed
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T20:49:13.739051+00:00
-- url     : https://prove2.me/submissions/b85cfa12-31d6-49f8-814d-6ac38a89a041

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

section

namespace SymBoolFunc

open Complex
open scoped Real

theorem rootDrift_eq (lam : ℂ) : rootDrift lam = |(rootZeta lam).re| := by
  rw [rootDrift, rootZeta, Complex.log_re, norm_neg]

theorem rootAngle_eq (lam : ℂ) : rootAngle lam = |(rootZeta lam).im| := by
  rw [rootAngle, rootZeta, Complex.log_im]

end SymBoolFunc

end

section

namespace SymBoolFunc

open Filter Polynomial Finset
open scoped ComplexConjugate

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n} {C : CentralData S}

namespace FilterData

variable {W : WorkingBlock C} {η : ℝ} (F : FilterData C W η)

theorem mem_retained {a : ℂ} : a ∈ F.retained ↔ a ∈ C.Pc.roots ∧ rootDrift a ≤ η := by
  simp [FilterData.retained]

end FilterData

end SymBoolFunc

end

section

namespace SymBoolFunc

open Filter Polynomial Finset

theorem rootMultiplicity_rootPart {P : ℂ[X]} {Z : Finset ℂ} {a : ℂ} (ha : a ∈ Z) :
    (rootPart P Z).rootMultiplicity a = P.rootMultiplicity a := by
  classical
  rw [rootPart, ← count_roots, roots_prod _ _ (prod_ne_zero_iff.mpr fun b _ ↦
    pow_ne_zero _ (X_sub_C_ne_zero b))]
  simp only [roots_pow, roots_X_sub_C]
  rw [Multiset.count_bind, ← Finset.sum_eq_multiset_sum,
    sum_eq_single a (fun b _ hb ↦ by simp [Ne.symm hb])
      (fun h ↦ (h ha).elim)]
  simp [Multiset.count_nsmul]

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n} {C : CentralData S} {W : WorkingBlock C} {η : ℝ}

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Finset

open scoped Real

theorem mem_rectSet_iff {z w ζ : ℂ} (h1 : z.re ≤ w.re) (h2 : z.im ≤ w.im) :
    ζ ∈ rectSet z w ↔ z.re ≤ ζ.re ∧ ζ.re ≤ w.re ∧ z.im ≤ ζ.im ∧ ζ.im ≤ w.im := by
  rw [rectSet, Complex.mem_reProdIm, Set.uIcc_of_le h1, Set.uIcc_of_le h2, Set.mem_Icc,
    Set.mem_Icc, and_assoc]

theorem mem_rectBdry_of_not_inRect {z w ζ : ℂ} (h1 : z.re ≤ w.re) (h2 : z.im ≤ w.im)
    (h : ζ ∈ rectSet z w) (hn : ¬ InRect z w ζ) : ζ ∈ rectBdry z w := by
  rw [mem_rectSet_iff h1 h2] at h
  obtain ⟨a1, a2, a3, a4⟩ := h
  have hre : ζ.re ∈ Set.uIcc z.re w.re := by rw [Set.uIcc_of_le h1]; exact ⟨a1, a2⟩
  have him : ζ.im ∈ Set.uIcc z.im w.im := by rw [Set.uIcc_of_le h2]; exact ⟨a3, a4⟩
  unfold InRect at hn
  by_cases b1 : z.re < ζ.re
  · by_cases b2 : ζ.re < w.re
    · by_cases b3 : z.im < ζ.im
      · have b4 : ¬ ζ.im < w.im := fun b4 ↦ hn ⟨b1, b2, b3, b4⟩
        exact Or.inl ⟨Or.inr (by linarith [not_lt.mp b4]), hre⟩
      · exact Or.inl ⟨Or.inl (by linarith [not_lt.mp b3]), hre⟩
    · exact Or.inr ⟨Or.inr (by linarith [not_lt.mp b2]), him⟩
  · exact Or.inr ⟨Or.inl (by linarith [not_lt.mp b1]), him⟩

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n} {C : CentralData S} {W : WorkingBlock C} {η : ℝ}

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Finset

open scoped Real

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n} {C : CentralData S} {W : WorkingBlock C} {η : ℝ}

theorem mem_zoneNear (F : FilterData C W η) {α : ℝ} {a : ℂ} :
    a ∈ zoneNear F α ↔ a ∈ F.Pret.roots ∧ rootAngle a < α := by
  rw [zoneNear, Finset.mem_filter, Multiset.mem_toFinset]

theorem mem_zoneIn (F : FilterData C W η) {α θ : ℝ} {a : ℂ} :
    a ∈ zoneIn F α θ ↔ a ∈ zoneNear F α ∧ InRect ⟨-η, -θ⟩ ⟨η, θ⟩ (rootZeta a) := by
  classical
  rw [zoneIn, Finset.mem_filter]

end SymBoolFunc

end

section

namespace SymBoolFunc

open Filter Polynomial

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n} {C : CentralData S} {W : WorkingBlock C} {η : ℝ}

theorem retained_mem_Pret_roots (F : FilterData C W η) {a : ℂ} (ha : a ∈ F.retained) :
    a ∈ F.Pret.roots := by
  have hm := rootMultiplicity_rootPart (P := C.Pc) ha
  have hr : a ∈ C.Pc.roots := (F.mem_retained.mp ha).1
  rw [← Multiset.count_pos, count_roots]
  change 0 < (rootPart C.Pc F.retained).rootMultiplicity a
  rw [hm, ← count_roots]
  exact Multiset.count_pos.mpr hr

/-- The final count of Lemma `lem:root-count`: the roots of angle at most `α₂ - 16τ` are inner
or removed. -/
theorem count_le_inner_add_removed__sol (F : FilterData C W η) {α θ θ₁ : ℝ} (hθ0 : 0 < θ)
    (hθ₁ : θ₁ ≤ θ) (hθ₁α : θ₁ < α)
    (hbd : ∀ a ∈ C.Pc.roots, rootDrift a ≤ η → rootAngle a ≤ θ₁ →
      rootZeta a ∉ rectBdry ⟨-η, -θ⟩ ⟨η, θ⟩) :
    ((C.Pc.roots.filter (fun a ↦ rootAngle a ≤ θ₁)).card : ℝ) ≤
      (∑ a ∈ zoneIn F α θ, C.Pc.rootMultiplicity a : ℕ) + F.K := by
  classical
  have hη0 := F.eta_pos
  have hle : C.Pc.roots.filter (fun a ↦ rootAngle a ≤ θ₁) ≤
      C.Pc.roots.filter (fun a ↦ a ∈ zoneIn F α θ) +
        C.Pc.roots.filter (fun a ↦ η < rootDrift a) := by
    rw [Multiset.le_iff_count]
    intro a
    rw [Multiset.count_add]
    by_cases hq : rootAngle a ≤ θ₁
    · rw [Multiset.count_filter_of_pos (p := fun a ↦ rootAngle a ≤ θ₁) hq]
      by_cases hr : a ∈ C.Pc.roots
      · by_cases hd : η < rootDrift a
        · rw [Multiset.count_filter_of_pos (p := fun a ↦ η < rootDrift a) hd]; omega
        · push Not at hd
          have hret : a ∈ F.retained := F.mem_retained.mpr ⟨hr, hd⟩
          have hZ : a ∈ zoneNear F α :=
            (mem_zoneNear F).mpr ⟨retained_mem_Pret_roots F hret, by linarith⟩
          have hin : InRect ⟨-η, -θ⟩ ⟨η, θ⟩ (rootZeta a) := by
            by_contra hni
            refine hbd a hr hd hq (mem_rectBdry_of_not_inRect (by change -η ≤ η; linarith)
              (by change -θ ≤ θ; linarith) ?_ hni)
            rw [mem_rectSet_iff (by change -η ≤ η; linarith) (by change -θ ≤ θ; linarith)]
            have h1 : |(rootZeta a).re| ≤ η := by rw [← rootDrift_eq]; exact hd
            have h2 : |(rootZeta a).im| ≤ θ := by rw [← rootAngle_eq]; linarith
            obtain ⟨h1a, h1b⟩ := abs_le.mp h1
            obtain ⟨h2a, h2b⟩ := abs_le.mp h2
            exact ⟨h1a, h1b, h2a, h2b⟩
          rw [Multiset.count_filter_of_pos (p := fun a ↦ a ∈ zoneIn F α θ)
            ((mem_zoneIn F).mpr ⟨hZ, hin⟩)]
          omega
      · rw [Multiset.count_eq_zero_of_notMem hr]; omega
    · rw [Multiset.count_filter_of_neg (p := fun a ↦ rootAngle a ≤ θ₁) hq]; omega
  have hcard := Multiset.card_le_card hle
  rw [Multiset.card_add] at hcard
  have h1 : Multiset.card (C.Pc.roots.filter (fun a ↦ a ∈ zoneIn F α θ)) =
      ∑ a ∈ zoneIn F α θ, C.Pc.rootMultiplicity a := by
    rw [← Multiset.sum_count_eq_card (s := zoneIn F α θ)
      (fun a ha ↦ (Multiset.mem_filter.mp ha).2)]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [Multiset.count_filter_of_pos ha, count_roots]
  have h2 : Multiset.card (C.Pc.roots.filter (fun a ↦ η < rootDrift a)) = F.K := by
    rw [← F.lam_spec, Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin]
  rw [h1, h2] at hcard
  exact_mod_cast hcard

end SymBoolFunc

end

theorem solution : type_of% @SymBoolFunc.count_le_inner_add_removed__sol := @SymBoolFunc.count_le_inner_add_removed__sol
