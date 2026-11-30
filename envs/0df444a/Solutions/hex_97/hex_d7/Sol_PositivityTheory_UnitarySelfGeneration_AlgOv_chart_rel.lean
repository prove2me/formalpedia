-- Prove2me | solution 1 for PositivityTheory.UnitarySelfGeneration.AlgOv.chart_rel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:09:57.225308+00:00
-- url     : https://prove2.me/submissions/4b72d613-cf4d-4143-a9f7-fc180cfab589

import Definitions.hex_45.hex_ad.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ConjugateHermitianLineIsometries
import Definitions.hex_07.hex_28.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HodgeIPIffHodgeFormConj
import Definitions.hex_b3.hex_04.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_OAlgoverAlg
import Theorems.hex_5d.hex_f8.Thm_PositivityTheory_UnitarySelfGeneration_AlgOv_evC_eq
import Theorems.hex_3c.hex_23.Thm_PositivityTheory_UnitarySelfGeneration_AlgOv_coord_ne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp
open ReciprocityTheory.ChartRestriction.G.AI.I4 (imageZ)
open scoped TensorProduct
open PositivityTheory PositivityTheory.UnitarySelfGeneration PositivityTheory.UnitarySelfGeneration.AlgOv
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
namespace PositivityTheory.UnitarySelfGeneration.AlgOv
theorem _root_.solution {y : (Σ k, ι k) → Ω} {z : (Σ k, ι k) → ℂ} (hz : z ∈ mcPts (mCoordIdeal y)) (c : ∀ k, ι k)
    (hc : ∀ k, z ⟨k, c k⟩ ≠ 0) (g : MRing ι) (hg : aeval (fun p : Σ k, ι k => y p / y ⟨p.1, c p.1⟩) g = 0) :
    aeval (fun p : Σ k, ι k => z p / z ⟨p.1, c p.1⟩) g = 0 := by
  have hy : ∀ k, y ⟨k, c k⟩ ≠ 0 := fun k => coord_ne hz (hc k)
  have key : ∀ g : MRing ι, ∃ (n : ℕ) (h : MRing ι),
      mConeMap y h = (∏ k, C (y ⟨k, c k⟩) * X k) ^ n * C (aeval (fun p : Σ k, ι k => y p / y ⟨p.1, c p.1⟩) g) ∧
      aeval z h = (∏ k, z ⟨k, c k⟩) ^ n * aeval (fun p : Σ k, ι k => z p / z ⟨p.1, c p.1⟩) g := by
    classical
    have s1 : mConeMap y (∏ k, X ⟨k, c k⟩) = ∏ k, C (y ⟨k, c k⟩) * X k := by simp [mConeMap]
    have s2 : aeval z (∏ k, X ⟨k, c k⟩ : MRing ι) = ∏ k, z ⟨k, c k⟩ := by simp
    intro g
    induction g using MvPolynomial.induction_on with
    | C n => exact ⟨0, C n, by simp, by simp⟩
    | add p q hp hq =>
      obtain ⟨n, h, h1, h2⟩ := hp
      obtain ⟨n', h', h1', h2'⟩ := hq
      refine ⟨n + n', h * (∏ k, X ⟨k, c k⟩) ^ n' + h' * (∏ k, X ⟨k, c k⟩) ^ n, ?_, ?_⟩
      · simp only [map_add, map_mul, map_pow, s1, h1, h1']
        ring
      · simp only [map_add, map_mul, map_pow, s2, h2, h2']
        ring
    | mul_X g p hp =>
      obtain ⟨n, h, h1, h2⟩ := hp
      refine ⟨n + 1, h * (X p * ∏ k ∈ Finset.univ.erase p.1, X ⟨k, c k⟩), ?_, ?_⟩
      · rw [map_mul, h1, pow_succ, ← Finset.mul_prod_erase _ _ (Finset.mem_univ p.1)]
        have e : (C (y p) : MvPolynomial K Ω) = C (y ⟨p.1, c p.1⟩) * C (y p / y ⟨p.1, c p.1⟩) := by
          rw [← map_mul, mul_div_cancel₀ _ (hy _)]
        simp only [mConeMap, map_mul, map_prod, aeval_X]
        rw [e]
        ring
      · rw [map_mul, h2, pow_succ, ← Finset.mul_prod_erase _ _ (Finset.mem_univ p.1)]
        simp only [map_mul, map_prod, aeval_X]
        have := hc p.1
        field_simp
  obtain ⟨n, h, h1, h2⟩ := key g
  rw [hg, map_zero, mul_zero] at h1
  have h3 := hz.2 h h1
  rw [evC_eq, h2] at h3
  exact (mul_eq_zero.1 h3).resolve_left (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun k _ => hc k))
end PositivityTheory.UnitarySelfGeneration.AlgOv
