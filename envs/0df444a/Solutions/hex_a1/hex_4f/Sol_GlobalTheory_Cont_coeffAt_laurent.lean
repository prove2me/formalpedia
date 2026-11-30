-- Prove2me | solution 1 for GlobalTheory.Cont.coeffAt_laurent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T00:40:34.736131+00:00
-- url     : https://prove2.me/submissions/80f6ec1e-2fc5-43e3-8730-6ae655c082e6

import Mathlib
import Definitions.hex_27.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentConstEqOfTendsto
import Definitions.hex_d0.hex_25.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EventuallyEqOfIsPreconnected
import Theorems.hex_9a.hex_b7.Thm_GlobalTheory_Cont_exists_laurentCoeff
import Theorems.hex_23.hex_a8.Thm_GlobalTheory_Cont_CoeffAt_laurent_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Cont
open Filter Topology Set GlobalTheory.ThetaInner
variable {σ τ : ℝ} {U U' : Set ℂ} {h h' H H' : ℂ → ℂ} {s s₀ c c' : ℂ} {n : ℤ} {k : ℕ}
namespace GlobalTheory.Cont
theorem _root_.solution (hs : s₀ ∈ contDom h) (n : ℤ) : CoeffAt h s₀ n (laurent h s₀ n) := by
  obtain ⟨H, ha⟩ := hs
  obtain ⟨c, hc⟩ := exists_laurentCoeff ha.meromorphicAt n
  have hC : CoeffAt h s₀ n c := ⟨H, ha, hc⟩
  rw [hC.laurent_eq]
  exact hC
end GlobalTheory.Cont
