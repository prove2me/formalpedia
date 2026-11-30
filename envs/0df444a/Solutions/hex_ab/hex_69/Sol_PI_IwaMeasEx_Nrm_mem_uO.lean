-- Prove2me | solution 1 for PI.IwaMeasEx.Nrm.mem_uO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:50:31.503309+00:00
-- url     : https://prove2.me/submissions/cc61f008-39a7-4e6a-831a-c5af442a4b61

import Definitions.hex_96.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_T2SpaceFiniteAdelesExt
import Definitions.hex_d6.hex_4f.Def_Formalism_LocalToGlobal_GlobalTheory_GL1_CompactFixesLattice_AdeleIntA
import Definitions.hex_6a.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_AlgebraMapIntMemIntAd
import Theorems.hex_fc.hex_53.Thm_PI_IwaMeasEx_Nrm_IntAf_approx
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_d8.hex_6c.Thm_PI_IwaMeasEx_AfT_isUnit_natCast


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.IwaMeasEx PI.IwaMeasEx.Nrm
open NumberField IsDedekindDomain
open scoped TensorProduct nonZeroDivisors
open Formalism.MainNotions.S
open Formalism.L2.S.S7.GLOne
variable (I : AutInst)
namespace PI.IwaMeasEx.Nrm
theorem _root_.solution (u : (AEf I)ˣ) : ∃ N : ℕ, 1 ≤ N ∧ (N : I.E) ∈ cid I u ∧ ∀ x : AEf I,
    ((u⁻¹ : (AEf I)ˣ) : AEf I) * x ∈ IntAf I.F I.E →
    ∃ b ∈ cid I u, ∃ z ∈ IntAf I.F I.E, x = iE I b + iE I N * z := by
  obtain ⟨N, hN, hu, hui⟩ := exists_nat_two I u
  refine ⟨N, hN, ?_, fun x hx => ?_⟩
  · show ((u⁻¹ : (AEf I)ˣ) : AEf I) * iE I N ∈ IntAf I.F I.E
    rw [map_natCast, mul_comm]
    exact hui
  · have hNx : (N : AEf I) * x ∈ IntAf I.F I.E := by
      have e : (N : AEf I) * x = ((N : AEf I) * u) * (((u⁻¹ : (AEf I)ˣ) : AEf I) * x) := by
        rw [mul_assoc, ← mul_assoc (u : AEf I), Units.mul_inv, one_mul]
      rw [e]
      exact mul_mem hu hx
    obtain ⟨a, -, z, hz, he⟩ := IntAf_approx (N * N) (Nat.mul_pos hN hN) _ hNx
    have hNE : (N : I.E) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hNA : IsUnit (N : AEf I) := AfT.isUnit_natCast I N hN
    have h1 : (N : AEf I) * iE I (a / N) = iE I a := by
      have : (N : I.E) * (a / N) = a := by field_simp
      rw [← map_natCast (iE I) N, ← map_mul, this]
    have hx' : x = iE I (a / N) + (N : AEf I) * z := by
      apply hNA.mul_left_cancel
      rw [he, mul_add, h1, Nat.cast_mul]
      ring
    refine ⟨a / N, ?_, z, hz, by rw [map_natCast]; exact hx'⟩
    show ((u⁻¹ : (AEf I)ˣ) : AEf I) * iE I (a / N) ∈ IntAf I.F I.E
    have e : ((u⁻¹ : (AEf I)ˣ) : AEf I) * iE I (a / N) =
        ((u⁻¹ : (AEf I)ˣ) : AEf I) * x - ((N : AEf I) * ((u⁻¹ : (AEf I)ˣ) : AEf I)) * z := by
      rw [hx']; ring
    rw [e]
    exact sub_mem hx (mul_mem hui hz)
end PI.IwaMeasEx.Nrm
