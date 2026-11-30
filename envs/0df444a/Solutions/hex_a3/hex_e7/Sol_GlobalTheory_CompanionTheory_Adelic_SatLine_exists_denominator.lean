-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Adelic.SatLine.exists_denominator
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:15:03.02612+00:00
-- url     : https://prove2.me/submissions/f7ec5141-7e27-4a63-85df-3763eb827093

import Mathlib
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_b7.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PIdealIndexPlaces
import Definitions.hex_bd.hex_7c.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SchwartzBilinear_IntegerSmulEqAlgebraMapSmul
import Definitions.hex_a1.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_IdealLineLatticeIndex
import Theorems.hex_03.hex_c6.Thm_GlobalTheory_CompanionTheory_Adelic_SatLine_smul_coord

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GroundTheory.Heights₂.Heights
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Adelic GlobalTheory.CompanionTheory.Adelic.SatLine
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
namespace GlobalTheory.CompanionTheory.Adelic.SatLine
theorem _root_.solution {M : Submodule (𝓞 K) (Fin n → K)} (hM : M.FG) (j : Fin n) (a : K) :
    ∃ d : 𝓞 K, d ≠ 0 ∧ ∀ x ∈ M, ∃ t : 𝓞 K, (d : K) * (a * x j) = t := by
  classical
  obtain ⟨S, hS⟩ := hM
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset (𝓞 K)⁰
    (S.image fun x : Fin n → K => a * x j)
  refine ⟨b, nonZeroDivisors.ne_zero b.2, fun x hx => ?_⟩
  rw [← hS] at hx
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨t, ht⟩ := hb _ (Finset.mem_image_of_mem _ (Finset.mem_coe.mp h))
    refine ⟨t, ?_⟩
    have h1 : algebraMap (𝓞 K) K t = (b : 𝓞 K) • (a * x j) := ht
    rw [Algebra.smul_def] at h1
    exact h1.symm
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨s, hs⟩ := hx
    obtain ⟨t, ht⟩ := hy
    refine ⟨s + t, ?_⟩
    have : ((s + t : 𝓞 K) : K) = (s : K) + (t : K) := rfl
    rw [this, ← hs, ← ht, Pi.add_apply]
    ring
  | smul r x _ hx =>
    obtain ⟨s, hs⟩ := hx
    refine ⟨r * s, ?_⟩
    have : ((r * s : 𝓞 K) : K) = (r : K) * (s : K) := rfl
    rw [this, ← hs, smul_coord]
    ring
end GlobalTheory.CompanionTheory.Adelic.SatLine
