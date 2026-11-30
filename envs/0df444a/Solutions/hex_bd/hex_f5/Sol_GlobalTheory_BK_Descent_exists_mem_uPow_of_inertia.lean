-- Prove2me | solution 1 for GlobalTheory.BK.Descent.exists_mem_uPow_of_inertia
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:55:18.881621+00:00
-- url     : https://prove2.me/submissions/194eed7b-a7e9-4e11-ba0d-d3234620256c

import Mathlib
import Definitions.hex_39.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsAlgebraMapEqRoot
import Definitions.hex_60.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSmulMemMMOfEqLphiUAdd
import Definitions.hex_56.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowSmulPhiMemMM
import Definitions.hex_3c.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrimePowSmulDescentPhiMemLatticeOfOrbitBound
import Theorems.hex_18.hex_76.Thm_GlobalTheory_BK_Descent_mem_uPow_succ_of_inertia
import Theorems.hex_0e.hex_8c.Thm_GlobalTheory_BK_le_mul_pow_of_frobPeriod_le
import Theorems.hex_86.hex_e3.Thm_GlobalTheory_BK_Hom_onPol_cls
import Theorems.hex_34.hex_0d.Thm_GlobalTheory_BK_coe_Eunit
import Theorems.hex_3a.hex_31.Thm_GlobalTheory_BK_hat_coe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.BK.Hom.onPol_cls
attribute [local simp] GlobalTheory.BK.coe_Eunit
attribute [local simp] GlobalTheory.BK.hat_coe



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BK
open PowerSeries Filter Topology Matrix
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K]
  [IsUnitBall O K] {l e a : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] [NeZero a] [TameDescentExponentData K l e a]
open GlobalTheory.BK.Descent
variable {P : PhiMod O K l e a ι} (Δ : Descent P)
namespace GlobalTheory.BK.Descent
theorem _root_.solution (r : ℕ) (hr : ∀ τ, ∀ c ∈ Δ.chars τ, frobPeriod l c ≤ r)
    {w : Vec K a ι} (hw : w ∈ uPow K a ι 1) (hinv : ∀ ζ, Δ.act (TameGal.inertia ζ) w = w) :
    ∃ s, s ≤ e ∧ e ≤ s * l ^ r ∧ w ∈ uPow K a ι s := by
  have he := NeZero.pos e
  have hl := (Fact.out : l.Prime).two_le
  suffices H : ∀ k j, e - j = k → 1 ≤ j → j ≤ e → w ∈ uPow K a ι j →
      ∃ s, s ≤ e ∧ e ≤ s * l ^ r ∧ w ∈ uPow K a ι s from H _ 1 rfl le_rfl he hw
  intro k
  induction k with
  | zero =>
    intro j hk hj hje hwj
    refine ⟨j, hje, ?_, hwj⟩
    have : j = e := by omega
    subst this
    exact Nat.le_mul_of_pos_right _ (pow_pos (by omega) r)
  | succ k ih =>
    intro j hk hj hje hwj
    by_cases h : ∃ τ, -(j : ZMod e) ∈ Δ.chars τ
    · obtain ⟨τ, hτ⟩ := h
      have hla : (l : ZMod e) ^ a = 1 := by
        have h := congrArg (fun n : ℕ => (n : ZMod e)) (TameDescentExponentData.succ_eq (K := K) (l := l) (e := e) (a := a))
        simp only [Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one, Nat.cast_pow] at h
        exact h.symm
      exact ⟨j, hje, le_mul_pow_of_frobPeriod_le (NeZero.pos a) hla (by omega) (hr τ _ hτ), hwj⟩
    · push_neg at h
      exact ih (j + 1) (by omega) (by omega) (by omega) (Δ.mem_uPow_succ_of_inertia hwj hinv h)
end GlobalTheory.BK.Descent
