-- Prove2me | solution 1 for GlobalTheory.integral_translate_mem_of_finiteDimensional
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T13:14:31.849044+00:00
-- url     : https://prove2.me/submissions/1648c909-b73b-4e6a-8897-80fae975466f

import Mathlib
import Definitions.hex_fb.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StoneWeierstrassFiniteRep

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (Q : Subgroup G) [CompactSpace Q] [MeasurableSpace Q]
    [OpensMeasurableSpace Q] (μ : Measure Q) [IsProbabilityMeasure μ]
    (V : Submodule ℂ (G → ℂ)) [FiniteDimensional ℂ V]
    (hV : ∀ w ∈ V, ∀ q ∈ Q, (fun g => w (q * g)) ∈ V) (P : G → ℂ) (hP : P ∈ V)
    (hPc : Continuous P) (c : Q → ℂ) (hc : Continuous c) :
    (fun g => ∫ q, c q * P (((q⁻¹ : Q) : G) * g) ∂μ) ∈ V := by
  let b := Module.finBasis ℂ V
  let φ : Q → V := fun q => ⟨fun g => P (((q⁻¹ : Q) : G) * g), hV P hP _ (q⁻¹).2⟩
  have hφ : Continuous φ := by
    refine Continuous.subtype_mk (continuous_pi fun g => hPc.comp ?_) _
    fun_prop
  have hco : ∀ l, Continuous fun q => b.coord l (φ q) := fun l =>
    (LinearMap.continuous_of_finiteDimensional (b.coord l)).comp hφ
  have hexp : ∀ q g, P (((q⁻¹ : Q) : G) * g) = ∑ l, b.coord l (φ q) * (b l : G → ℂ) g := by
    intro q g
    have h := congrArg (fun w : V => (w : G → ℂ) g) (b.sum_repr (φ q))
    simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply,
      smul_eq_mul] at h
    exact h.symm
  have key : (fun g => ∫ q, c q * P (((q⁻¹ : Q) : G) * g) ∂μ) =
      ∑ l, (∫ q, c q * b.coord l (φ q) ∂μ) • (b l : G → ℂ) := by
    funext g
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hexp, Finset.mul_sum]
    rw [integral_finset_sum]
    · refine Finset.sum_congr rfl fun l _ => ?_
      rw [← integral_mul_const]
      simp only [mul_assoc]
    · intro l _
      exact (hc.mul ((hco l).mul continuous_const)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  rw [key]
  exact V.sum_mem fun l _ => V.smul_mem _ (b l).2
end GlobalTheory
