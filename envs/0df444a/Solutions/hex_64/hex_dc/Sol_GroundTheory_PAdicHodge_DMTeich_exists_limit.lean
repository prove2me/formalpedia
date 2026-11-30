-- Prove2me | solution 1 for GroundTheory.PAdicHodge.DMTeich.exists_limit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T00:34:32.499997+00:00
-- url     : https://prove2.me/submissions/74c7e34f-64e7-4c56-8d68-398b14aa1f0b

import Mathlib
import Definitions.hex_ff.hex_13.Def_GroundTheory_PAdicHodge_ExtRobbaDMRankOne
import Definitions.hex_02.hex_80.Def_GroundTheory_PAdicHodge_SemilinearResidue
import Definitions.hex_f9.hex_18.Def_GroundTheory_PAdicHodge_DMTeichBasic
import Theorems.hex_03.hex_59.Thm_GroundTheory_PAdicHodge_DMTeich_sMod_iff
import Theorems.hex_f1.hex_68.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_ofCoeff
import Theorems.hex_cc.hex_81.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_zero_elem
import Theorems.hex_8a.hex_9e.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_ofCoeff
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_zero_elem
attribute [local simp] P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.DMTeich
open TeichLift Finset Matrix
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
variable {F : T.TeichFrob} (U : FixedUnif F)
open FixedUnif
namespace GroundTheory.PAdicHodge.DMTeich
theorem _root_.solution (a : ℕ → Γ) (h : ∀ n, a (n + 1) - a n ∈ Ideal.span {U.ϖ0 ^ n}) :
    ∃ y : Γ, ∀ n, y - a n ∈ Ideal.span {U.ϖ0 ^ n} := by
  have := T.isAdicComplete
  have hmono : ∀ m n, m ≤ n → a n - a m ∈ Ideal.span {U.ϖ0 ^ m} := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => simp
    | succ n hmn ih =>
      have h1 : a (n + 1) - a n ∈ Ideal.span {U.ϖ0 ^ m} :=
        Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow _ hmn) (h n)
      have := Ideal.add_mem _ ih h1
      convert this using 1
      abel
  obtain ⟨y, hy⟩ := IsPrecomplete.prec' (I := Ideal.span {T.π}) a (fun {m n} hmn => by
    rw [sMod_iff U, ← neg_sub]
    exact neg_mem (hmono m n hmn))
  refine ⟨y, fun n => ?_⟩
  have := (sMod_iff U _ _ _).mp (hy n)
  rw [← neg_sub]
  exact neg_mem this
end GroundTheory.PAdicHodge.DMTeich
