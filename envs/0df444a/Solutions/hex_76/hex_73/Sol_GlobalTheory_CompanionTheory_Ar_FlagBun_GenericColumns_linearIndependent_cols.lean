-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.FlagBun.GenericColumns.linearIndependent_cols
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:02:47.942851+00:00
-- url     : https://prove2.me/submissions/a429cbc1-3a7c-4867-92f9-3032df462626

import Mathlib
import Definitions.hex_4e.hex_48.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordTieCompEquiv
import Definitions.hex_6d.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericFlagFieldChange
import Theorems.hex_44.hex_75.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_GenericColumns_det_eq_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagBun
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagBun GlobalTheory.CompanionTheory.Ar.FlagBun.GenericColumns
namespace GlobalTheory.CompanionTheory.Ar.FlagBun.GenericColumns
theorem _root_.solution {K M : Type*} [Field K] [AddCommGroup M] [Module K M] {n : ℕ}
    (u : Matrix (Fin n) (Fin n) K) (h1 : ∀ k, u k k = 1) (h0 : ∀ l k, l < k → u l k = 0)
    (v : Fin n → M) (hv : LinearIndependent K v) :
    LinearIndependent K fun k => ∑ l, u l k • v l := by
  rw [Fintype.linearIndependent_iff] at hv ⊢
  intro g hg
  have hz : ∀ l, ∑ k, u l k * g k = 0 := by
    apply hv (fun l => ∑ k, u l k * g k)
    rw [← hg]
    simp only [Finset.smul_sum, Finset.sum_smul, smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by rw [mul_comm]
  have hm : u.mulVec g = 0 := funext hz
  have hg0 := Matrix.eq_zero_of_mulVec_eq_zero (by rw [det_eq_one u h1 h0]; exact one_ne_zero) hm
  intro i
  exact congrFun hg0 i
end GlobalTheory.CompanionTheory.Ar.FlagBun.GenericColumns
