-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.natDegree_LPolynomial_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:21:31.760535+00:00
-- url     : https://prove2.me/submissions/0bc8e93b-9d1b-4cc4-9b7f-45520572aa7c

import Mathlib
import Definitions.hex_12.hex_1f.Def_GroundTheory_AutomorphicForms_GL2_GJLocalZeta
import Definitions.hex_ec.hex_86.Def_GroundTheory_AutomorphicForms_GL2_GJUnramifiedDegree
import Theorems.hex_c7.hex_46.Thm_GroundTheory_Automorphic_GodementJacquet_exists_denominator_zetaIdeal_natDegree
import Theorems.hex_66.hex_21.Thm_GroundTheory_Automorphic_GodementJacquet_LPolynomial_dvd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
open Matrix GLnLocal Parabolic MeasureTheory Polynomial
variable [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
  {V : Type*} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (GL (Fin n) F) V}
namespace GroundTheory.Automorphic.GodementJacquet
theorem _root_.solution [NeZero n] [π.IsIrreducible] (hπ : IsAdmissible π) :
    (LPolynomial π).natDegree ≤ n := by
  obtain ⟨D, hD0, hDn, hD⟩ :=
    exists_denominator_zetaIdeal_natDegree hπ (Measure.haar : Measure (GL (Fin n) F))
  have hDne : D ≠ 0 := fun h => by rw [h, eval_zero] at hD0; exact zero_ne_one hD0
  exact (natDegree_le_of_dvd (LPolynomial_dvd hπ Measure.haar hDne hD) hDne).trans hDn
end GroundTheory.Automorphic.GodementJacquet
