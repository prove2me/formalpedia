-- Prove2me | solution 1 for Formalism.L2.Th1.B.Fib.fibre_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:16:27.772787+00:00
-- url     : https://prove2.me/submissions/e3ad750a-5986-46da-8c7a-b032e9d129ad

import Mathlib
import Definitions.hex_d9.hex_de.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_GoodModelLattice
import Definitions.hex_f2.hex_f6.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_AnalyticIdentityTheorems_IntegerEndomorphismInstance
import Definitions.hex_b7.hex_4c.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_FinalI
import Definitions.hex_87.hex_b4.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_AtVariableWeierstrassDerivative
import Definitions.hex_74.hex_f5.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_StatementJ
import Definitions.hex_9a.hex_49.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_FibreIntegerInstanceHolds
import Theorems.hex_82.hex_f3.Thm_Formalism_L2_Th1_B_Fib_sum_reps
import Theorems.hex_da.hex_91.Thm_Formalism_ELL_FormalGroupPointsTorsion_key
import Theorems.hex_ed.hex_1e.Thm_Formalism_FG_FormalGroupCoefficients_key
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_94.hex_ac.Thm_Formalism_L2_Th1_B_Jets_key
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
import Theorems.hex_48.hex_e5.Thm_Formalism_L2_Th1_F_LegendreModelEllipticTorsion_key
import Theorems.hex_3d.hex_1c.Thm_Formalism_L2_Th1_F_TaylorWp_T_id
import Theorems.hex_fc.hex_9e.Thm_Formalism_L2_Th1_F_Universal_IsU_congr
import Theorems.hex_7c.hex_3c.Thm_Formalism_L2_Th1_F_halfShift
import Theorems.hex_fd.hex_3e.Thm_Formalism_L2_Th1_F_isogenyP
import Theorems.hex_e2.hex_f5.Thm_Formalism_L2_Th1_F_taylor_ring
import Theorems.hex_86.hex_18.Thm_Formalism_LT_InvIntP_key
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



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
theorem _root_.solution {M : Type} [AddCommMonoid M] (L : PeriodPair) (α ω₀ : ℂ) (S Sq : Finset ℂ)
    (hα : α ≠ 0) (hS : IsKerReps L α S) (hω : ω₀ ∈ L.lattice)
    (hq : IsHalfFibre L α (ω₀ / 2) Sq)
    (f : ℂ → M) (hf : ∀ x y, x - y ∈ L.lattice → f x = f y) :
    f (ω₀ / 2 / α) + ∑ P ∈ S, f (ω₀ / 2 / α + P) = ∑ Q ∈ Sq, f Q + ∑ Q ∈ Sq, f (-Q) := by
  have key := sum_reps L (Finset.insertNone S) (Sq.disjSum Sq) (repA (ω₀ / 2 / α)) repB
    ?_ ?_ ?_ ?_ f hf
  · rw [Finset.sum_insertNone, Finset.sum_disjSum] at key
    simpa [repA, repB] using key
  · intro i hi i' hi' h
    rcases i with _ | P <;> rcases i' with _ | P'
    · rfl
    · exfalso
      have hP' : P' ∈ S := by simpa using hi'
      apply (hS.1 P' hP').2
      have h1 := L.lattice.neg_mem h
      simpa [repA] using h1
    · exfalso
      have hP : P ∈ S := by simpa using hi
      apply (hS.1 P hP).2
      simpa [repA] using h
    · have hP : P ∈ S := by simpa using hi
      have hP' : P' ∈ S := by simpa using hi'
      congr 1
      apply hS.2.1 P hP P' hP'
      simpa [repA] using h
  · intro j hj j' hj' h
    rcases j with Q | Q <;> rcases j' with Q' | Q'
    · have hQ : Q ∈ Sq := by simpa using hj
      have hQ' : Q' ∈ Sq := by simpa using hj'
      congr 1
      exact hq.2.1 Q hQ Q' hQ' (Or.inl (by simpa [repB] using h))
    · exfalso
      have hQ : Q ∈ Sq := by simpa using hj
      have hQ' : Q' ∈ Sq := by simpa using hj'
      have h1 : Q + Q' ∈ L.lattice := by simpa [repB] using h
      have e := hq.2.1 Q hQ Q' hQ' (Or.inr h1)
      subst e
      apply (hq.1 Q hQ).2
      rwa [two_mul]
    · exfalso
      have hQ : Q ∈ Sq := by simpa using hj
      have hQ' : Q' ∈ Sq := by simpa using hj'
      have h1 : Q + Q' ∈ L.lattice := by
        have h2 := L.lattice.neg_mem h
        have e : -(repB (Sum.inr Q) - repB (Sum.inl Q')) = Q + Q' := by simp [repB]; ring
        rwa [e] at h2
      have e := hq.2.1 Q hQ Q' hQ' (Or.inr h1)
      subst e
      apply (hq.1 Q hQ).2
      rwa [two_mul]
    · have hQ : Q ∈ Sq := by simpa using hj
      have hQ' : Q' ∈ Sq := by simpa using hj'
      congr 1
      refine hq.2.1 Q hQ Q' hQ' (Or.inl ?_)
      have h2 := L.lattice.neg_mem h
      have e : -(repB (Sum.inr Q) - repB (Sum.inr Q')) = Q - Q' := by simp [repB]; ring
      rwa [e] at h2
  · intro i hi
    have h1 : α * repA (ω₀ / 2 / α) i - ω₀ / 2 ∈ L.lattice := by
      rcases i with _ | P
      · have e : α * repA (ω₀ / 2 / α) none - ω₀ / 2 = 0 := by
          simp only [repA, Option.elim_none, add_zero]
          field_simp
          ring
        rw [e]
        exact L.lattice.zero_mem
      · have hP : P ∈ S := by simpa using hi
        have e : α * repA (ω₀ / 2 / α) (some P) - ω₀ / 2 = α * P := by
          simp only [repA, Option.elim_some, id]
          field_simp
          ring
        rw [e]
        exact (hS.1 P hP).1
    obtain ⟨Q, hQ, h2 | h2⟩ := hq.2.2 _ h1
    · exact ⟨Sum.inl Q, by simpa using hQ, by simpa [repB] using h2⟩
    · exact ⟨Sum.inr Q, by simpa using hQ, by simpa [repB] using h2⟩
  · intro j hj
    have h1 : α * repB j - ω₀ / 2 ∈ L.lattice := by
      rcases j with Q | Q
      · have hQ : Q ∈ Sq := by simpa using hj
        simpa [repB] using (hq.1 Q hQ).1
      · have hQ : Q ∈ Sq := by simpa using hj
        have h2 := L.lattice.sub_mem (L.lattice.neg_mem (hq.1 Q hQ).1) hω
        have e : -(α * Q - ω₀ / 2) - ω₀ = α * repB (Sum.inr Q) - ω₀ / 2 := by
          simp only [repB, Sum.elim_inr]
          ring
        rwa [e] at h2
    have h3 : α * (repB j - ω₀ / 2 / α) ∈ L.lattice := by
      have e : α * (repB j - ω₀ / 2 / α) = α * repB j - ω₀ / 2 := by
        field_simp
      rwa [e]
    by_cases h4 : repB j - ω₀ / 2 / α ∈ L.lattice
    · exact ⟨none, by simp, by simpa [repA] using h4⟩
    · obtain ⟨P, hP, h5⟩ := hS.2.2 _ h3 h4
      refine ⟨some P, by simpa using hP, ?_⟩
      have e : repB j - repA (ω₀ / 2 / α) (some P) = repB j - ω₀ / 2 / α - P := by
        simp only [repA, Option.elim_some, id]
        ring
      rwa [e]
end Formalism.L2.Th1.B.Fib
