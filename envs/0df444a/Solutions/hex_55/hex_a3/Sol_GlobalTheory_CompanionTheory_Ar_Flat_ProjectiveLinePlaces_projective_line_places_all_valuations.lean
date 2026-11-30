-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.ProjectiveLinePlaces.projective_line_places_all_valuations
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:03:19.449621+00:00
-- url     : https://prove2.me/submissions/e2d4c1c4-9f2b-401b-a701-f32dbd5362d3

import Mathlib
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_47.hex_28.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsSplitGaussChars
import Definitions.hex_ee.hex_ec.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsCoordsAtOfCoordTie
import Definitions.hex_b8.hex_05.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ZarhinBundleKernelFirstCoordEquations
import Definitions.hex_b2.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsVBOneOfChartGenerators
import Definitions.hex_3f.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ProjectiveLinePlaceTrivialOnConstants

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.ProjectiveLinePlaces
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar
open IsDedekindDomain Polynomial Crv.Inhab
open scoped Classical
variable (k : Type) [Field k]
namespace GlobalTheory.CompanionTheory.Ar.Flat.ProjectiveLinePlaces
theorem _root_.solution (W : ValuationSubring (RatFunc k)) (hW : W ≠ ⊤) (hk : ∀ a : k, algebraMap k (RatFunc k) a ∈ W) :
    ∃! i, ((projLine k).v i).valuationSubring = W := by
  have ex : ∃ i, ((projLine k).v i).valuationSubring = W := by
    haveI : W.valuation.IsTrivialOn k := ⟨fun a ha => by
      have a1 := (W.valuation_le_one_iff _).2 (hk a)
      have a2 := (W.valuation_le_one_iff _).2 (hk a⁻¹)
      rw [map_inv₀, map_inv₀, inv_le_one₀ (by simpa [zero_lt_iff] using ha)] at a2
      exact le_antisymm a1 a2⟩
    rcases lt_or_ge 1 (W.valuation RatFunc.X) with hlt | hle
    · refine ⟨none, ?_⟩
      have := RatFunc.valuation_isEquiv_inftyValuation_of_one_lt_valuation_X hlt
      rw [Valuation.isEquiv_iff_valuationSubring, W.valuationSubring_valuation] at this
      exact this.symm
    · haveI : W.valuation.IsNontrivial := by
        obtain ⟨y, hy⟩ : ∃ y, y ∉ W := by
          by_contra h
          push Not at h
          exact hW (eq_top_iff.2 fun y _ => h y)
        refine ⟨y, ?_, ?_⟩
        · intro h; exact hy ((W.valuation_le_one_iff _).1 (by rw [h]; exact zero_le_one))
        · intro h; exact hy ((W.valuation_le_one_iff _).1 h.le)
      let q := RatFunc.valuationIdeal hle
      refine ⟨some q, ?_⟩
      have hp : ∀ a : k[X], W.valuation (algebraMap k[X] (RatFunc k) a) ≤ 1 :=
        Polynomial.valuation_le_one_of_valuation_X_le_one k hle
      have hq : ∀ a ∈ q.asIdeal, W.valuation (algebraMap k[X] (RatFunc k) a) < 1 := by
        intro a ha
        obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
        rw [map_mul, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' (hp c)) (RatFunc.valuation_uniformizingPolynomial_lt_one hle)
      have hle' : (q.valuation (RatFunc k)).valuationSubring ≤ W := by
        intro x hx
        obtain ⟨n, d, h⟩ := q.exists_primeCompl_mul_eq_of_integer x hx
        have hd : W.valuation (algebraMap k[X] (RatFunc k) d) = 1 := by
          by_contra hne
          obtain ⟨y, i, hi, e⟩ := q.isMaximal.exists_inv d.2
          have h1 : W.valuation (algebraMap k[X] (RatFunc k) (y * d)) < 1 := by
            rw [map_mul, map_mul]
            exact lt_of_le_of_lt (mul_le_of_le_one_left' (hp y)) (lt_of_le_of_ne (hp d) hne)
          have h2 := W.valuation.map_add_lt h1 (hq i hi)
          rw [← map_add, e, map_one, map_one] at h2
          exact lt_irrefl _ h2
        have h3 := hp n
        rw [← h, map_mul, hd, mul_one] at h3
        exact (W.valuation_le_one_iff _).1 h3
      rw [← HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring] at hle'
      exact (HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring q).symm.trans
        (ValuationSubring.eq_of_le_of_ne_top _ hle' hW)
  obtain ⟨i, hi⟩ := ex
  refine ⟨i, hi, fun j hj => ?_⟩
  have e : ((projLine k).v j).IsEquiv ((projLine k).v i) := by
    rw [Valuation.isEquiv_iff_valuationSubring, hi, hj]
  rcases i with _ | p <;> rcases j with _ | q
  · rfl
  · exact absurd e (RatFunc.adicValuation_not_isEquiv_infty_valuation q)
  · exact absurd e.symm (RatFunc.adicValuation_not_isEquiv_infty_valuation p)
  · exact congrArg some (HeightOneSpectrum.eq_of_valuation_isEquiv_valuation e)
end GlobalTheory.CompanionTheory.Ar.Flat.ProjectiveLinePlaces
