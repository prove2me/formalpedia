-- Prove2me | solution 1 for Formalism.L2.Th1.B.Fib.sum_reps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:01:20.869437+00:00
-- url     : https://prove2.me/submissions/243bc96d-97fe-4d36-a0a3-0a49da761e48

import Mathlib
import Definitions.hex_d9.hex_de.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_GoodModelLattice
import Definitions.hex_f2.hex_f6.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_AnalyticIdentityTheorems_IntegerEndomorphismInstance
import Definitions.hex_b7.hex_4c.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_FinalI
import Definitions.hex_87.hex_b4.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_AtVariableWeierstrassDerivative
import Definitions.hex_74.hex_f5.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_StatementJ
import Definitions.hex_9a.hex_49.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_FibreIntegerInstanceHolds
import Theorems.hex_7c.hex_3c.Thm_Formalism_L2_Th1_F_halfShift
import Theorems.hex_fd.hex_3e.Thm_Formalism_L2_Th1_F_isogenyP
import Theorems.hex_e2.hex_f5.Thm_Formalism_L2_Th1_F_taylor_ring


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Filter Topology
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.B Formalism.L2.Th1.B.Fib
open PowerSeries
open Formalism.L2.Th1.F (MulStable IsKerReps taylor0 pSeries taylor_ring isogenyP halfShift)
open Formalism.L2.Th1.F.TaylorWp
open Formalism.L2.Th1.F.EndoZ
namespace Formalism.L2.Th1.B.Fib
theorem _root_.solution {ι κ M : Type} [AddCommMonoid M] (L : PeriodPair) (s : Finset ι) (t : Finset κ)
    (a : ι → ℂ) (b : κ → ℂ)
    (hA : ∀ i ∈ s, ∀ i' ∈ s, a i - a i' ∈ L.lattice → i = i')
    (hB : ∀ j ∈ t, ∀ j' ∈ t, b j - b j' ∈ L.lattice → j = j')
    (hAB : ∀ i ∈ s, ∃ j ∈ t, a i - b j ∈ L.lattice)
    (hBA : ∀ j ∈ t, ∃ i ∈ s, b j - a i ∈ L.lattice)
    (f : ℂ → M) (hf : ∀ x y, x - y ∈ L.lattice → f x = f y) :
    ∑ i ∈ s, f (a i) = ∑ j ∈ t, f (b j) := by
  choose φ hφ using hAB
  refine Finset.sum_bij φ (fun i hi => (hφ i hi).1) ?_ ?_ (fun i hi => hf _ _ (hφ i hi).2)
  · intro i hi i' hi' h
    apply hA i hi i' hi'
    have h1 := L.lattice.sub_mem (hφ i hi).2 (hφ i' hi').2
    rw [h] at h1
    have e : a i - b (φ i' hi') - (a i' - b (φ i' hi')) = a i - a i' := by ring
    rwa [e] at h1
  · intro j hj
    obtain ⟨i, hi, h⟩ := hBA j hj
    refine ⟨i, hi, ?_⟩
    apply hB _ (hφ i hi).1 j hj
    have h1 := L.lattice.neg_mem (L.lattice.add_mem h (hφ i hi).2)
    have e : -(b j - a i + (a i - b (φ i hi))) = b (φ i hi) - b j := by ring
    rwa [e] at h1
end Formalism.L2.Th1.B.Fib
