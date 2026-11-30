-- Prove2me | solution 1 for GlobalTheory.SuperconnDiff.fderiv_per_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:10:49.594678+00:00
-- url     : https://prove2.me/submissions/4cdd7605-453b-4267-94da-b58364dcf628

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_98.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullFullL
import Definitions.hex_c2.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormClosedOnCover
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_76.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionDifferentiable

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.OneVec
open scoped Real ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SuperconnDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}
namespace GlobalTheory.SuperconnDiff
theorem _root_.solution {τ : E → Matrix (Fin g) (Fin g) ℂ} {b : E}
    (hτ : ∀ k l, DifferentiableAt ℂ (fun b' => τ b' k l) b) (x : Fl g) (v : E) :
    fderiv ℂ (fun b' => per (τ b') x) b v =
      fun k => ∑ l, (x (Sum.inl l) : ℂ) * fderiv ℂ (fun b' => τ b' l k) b v := by
  have hk : ∀ k, HasFDerivAt (fun b' => per (τ b') x k)
      (∑ l, (x (Sum.inl l) : ℂ) • fderiv ℂ (fun b' => τ b' l k) b) b := by
    intro k
    have e : (fun b' => per (τ b') x k) =
        fun b' => ∑ l, (x (Sum.inl l) : ℂ) * τ b' l k + (x (Sum.inr k) : ℂ) := by
      funext b'
      simp [per, Matrix.vecMul, dotProduct]
    rw [e]
    exact (HasFDerivAt.fun_sum (u := Finset.univ)
      (A := fun l b' => (x (Sum.inl l) : ℂ) * τ b' l k)
      fun l _ => ((hτ l k).hasFDerivAt.const_mul _)).add_const _
  rw [(hasFDerivAt_pi.2 hk).fderiv]
  funext k
  simp [ContinuousLinearMap.sum_apply, smul_eq_mul]
end GlobalTheory.SuperconnDiff
