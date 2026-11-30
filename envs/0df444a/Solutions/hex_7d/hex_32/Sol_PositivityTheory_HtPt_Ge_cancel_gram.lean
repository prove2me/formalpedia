-- Prove2me | solution 1 for PositivityTheory.HtPt.Ge.cancel_gram
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:45:21.447543+00:00
-- url     : https://prove2.me/submissions/45cfad32-e3ac-48ff-8c7b-b70dea3fee36

import Mathlib
import Definitions.hex_09.hex_d5.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LeadMinor
import Definitions.hex_93.hex_f9.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CoefMemDual
import Definitions.hex_18.hex_7d.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FrameExpandLoc
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open Module NumberField GlobalTheory.CompanionTheory.Ar.HT TensorProduct Filter
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ge
namespace PositivityTheory.HtPt.Ge
theorem _root_.solution {Ω : Type} [Field Ω] (L : Subring Ω) {N : ℕ} (G H Z : Matrix (Fin N) (Fin N) Ω) (P Q : Ω)
    (hQ : Q ∈ L) (hH : ∀ i j, H i j ∈ L) (hZ : ∀ i j, Z i j ∈ L) (e : G * H = 1 + (P * Q) • Z)
    (r ζ : Fin N → Ω) (hr : ∀ l, r l ∈ L) (hζ : ∀ l, ζ l ∈ L) (h : Matrix.vecMul r G = P • ζ) :
    ∃ z : Fin N → Ω, (∀ l, z l ∈ L) ∧ r = P • z := by
  refine ⟨Matrix.vecMul ζ H - Q • Matrix.vecMul r Z, ?_, ?_⟩
  · intro l
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    refine L.sub_mem ?_ (L.mul_mem hQ ?_)
    · simp only [Matrix.vecMul, dotProduct]
      exact L.sum_mem fun i _ => L.mul_mem (hζ i) (hH i l)
    · simp only [Matrix.vecMul, dotProduct]
      exact L.sum_mem fun i _ => L.mul_mem (hr i) (hZ i l)
  · have h1 : Matrix.vecMul r (G * H) = Matrix.vecMul r 1 + Matrix.vecMul r ((P * Q) • Z) := by
      rw [e, Matrix.vecMul_add]
    rw [← Matrix.vecMul_vecMul, h, Matrix.smul_vecMul, Matrix.vecMul_one, Matrix.vecMul_smul] at h1
    rw [smul_sub, smul_smul, h1]
    abel
end PositivityTheory.HtPt.Ge
