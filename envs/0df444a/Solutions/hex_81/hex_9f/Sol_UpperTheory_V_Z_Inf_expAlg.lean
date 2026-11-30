-- Prove2me | solution 1 for UpperTheory.V.Z.Inf.expAlg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:58:46.077135+00:00
-- url     : https://prove2.me/submissions/9be1b1a1-1d36-4f33-8121-95b7741015d1

import Definitions.hex_2e.hex_cb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ArchimedeanSchwartz_ExpIndep
import Definitions.hex_f6.hex_5a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ArchimedeanSchwartz_ArchimedeanDerivatives_ExpAlg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open Polynomial
namespace UpperTheory.V.Z.Inf
private theorem isExp_of_sum {ι : Type} (S : Finset ι) (t : ι → ℝ) (a : ι → ℂ) (f : ℂ → ℂ)
    (h : ∀ s, f s = ∑ i ∈ S, a i * Complex.exp (t i * s)) : IsExp f := by
  classical
  refine ⟨S.image t, fun r => ∑ i ∈ S.filter (fun i => t i = r), a i, fun s => ?_⟩
  rw [h s]
  simp_rw [Finset.sum_mul]
  rw [← Finset.sum_fiberwise_of_maps_to (g := t) (fun i hi => Finset.mem_image_of_mem t hi)]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i hi => ?_
  rw [(Finset.mem_filter.mp hi).2]
end UpperTheory.V.Z.Inf
end
end

set_option autoImplicit false
noncomputable section
open Polynomial
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Inf
namespace UpperTheory.V.Z.Inf
theorem _root_.solution : ExpAlg := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro f ⟨T, a, h⟩
    have : f = fun s => ∑ t ∈ T, a t * Complex.exp (t * s) := funext h
    rw [this]
    fun_prop
  · rintro f g ⟨T, a, h⟩ ⟨U, b, h'⟩
    refine isExp_of_sum (T ×ˢ U) (fun p => p.1 + p.2) (fun p => a p.1 * b p.2) _ fun s => ?_
    rw [h, h', Finset.sum_mul_sum, Finset.sum_product]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun u _ => ?_
    push_cast
    rw [add_mul, Complex.exp_add]
    ring
  · intro c
    exact ⟨{0}, fun _ => c, fun s => by simp⟩
  · rintro f z ⟨T, a, h⟩
    refine ⟨T, fun t => a t * Complex.exp (t * z), fun s => ?_⟩
    simp only [h]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [mul_add, Complex.exp_add]
    ring
  · intro p t z
    refine isExp_of_sum (Finset.range (p.natDegree + 1)) (fun n => n * t)
      (fun n => p.coeff n * Complex.exp (n * (t * z))) _ fun s => ?_
    rw [eval_eq_sum_range]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← Complex.exp_nat_mul, mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
end UpperTheory.V.Z.Inf
