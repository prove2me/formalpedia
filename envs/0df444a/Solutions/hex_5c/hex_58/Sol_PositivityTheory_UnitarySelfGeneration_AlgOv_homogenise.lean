-- Prove2me | solution 1 for PositivityTheory.UnitarySelfGeneration.AlgOv.homogenise
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T00:17:24.260688+00:00
-- url     : https://prove2.me/submissions/6d4e7761-4fa1-4907-b01f-34392d8961d8

import Definitions.hex_45.hex_ad.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ConjugateHermitianLineIsometries
import Definitions.hex_07.hex_28.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HodgeIPIffHodgeFormConj
import Definitions.hex_b3.hex_04.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_OAlgoverAlg
import Theorems.hex_fc.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_mul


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
variable {I : Type} [Fintype I] (k₀ : K) (ix : I ≃ ι k₀)
namespace PositivityTheory.UnitarySelfGeneration.AlgOv
theorem _root_.solution (i₀ : I) (r : MRing (fun _ : Unit => I)) : ∃ (n : ℕ) (s : MRing (fun _ : Unit => I)),
    s.IsHomogeneous n ∧ ∀ (F : Type) [Field F] (x : (Σ _ : Unit, I) → F), x ⟨(), i₀⟩ ≠ 0 →
      aeval x s = x ⟨(), i₀⟩ ^ n * aeval (fun p => x p / x ⟨(), i₀⟩) r := by
  induction r using MvPolynomial.induction_on with
  | C n => exact ⟨0, C n, isHomogeneous_C _ _, fun F _ x _ => by simp⟩
  | add p q hp hq =>
    obtain ⟨n, s, h1, h2⟩ := hp
    obtain ⟨n', s', h1', h2'⟩ := hq
    refine ⟨n + n', s * X ⟨(), i₀⟩ ^ n' + X ⟨(), i₀⟩ ^ n * s',
      (h1.mul (isHomogeneous_X_pow _ _)).add ((isHomogeneous_X_pow _ _).mul h1'), fun F _ x hx => ?_⟩
    simp only [map_add, map_mul, map_pow, aeval_X, h2 F x hx, h2' F x hx]
    ring
  | mul_X g p hp =>
    obtain ⟨n, s, h1, h2⟩ := hp
    refine ⟨n + 1, s * X p, h1.mul (isHomogeneous_X _ _), fun F _ x hx => ?_⟩
    simp only [map_mul, aeval_X, h2 F x hx]
    rw [pow_succ, mul_assoc, mul_assoc, mul_left_comm (x ⟨(), i₀⟩), mul_div_cancel₀ _ hx]
end PositivityTheory.UnitarySelfGeneration.AlgOv
