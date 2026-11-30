-- Prove2me | solution 1 for GlobalTheory.Cont.ValueAt.const_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T13:48:02.568922+00:00
-- url     : https://prove2.me/submissions/defec3f9-1962-4180-b240-29477bb2bb35

import Mathlib
import Definitions.hex_27.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentConstEqOfTendsto
import Definitions.hex_d0.hex_25.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EventuallyEqOfIsPreconnected
import Theorems.hex_06.hex_0f.Thm_GlobalTheory_Cont_laurentConst_const_mul
import Theorems.hex_7f.hex_0b.Thm_GlobalTheory_Cont_isExtAt_const
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul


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
namespace ValueAt
theorem _root_.solution (z : ℂ) (a : ValueAt h s₀ c) : ValueAt (fun s => z * h s) s₀ (z * c) := by
  obtain ⟨H, ha, hca⟩ := a
  exact ⟨fun s => z * H s, (isExtAt_const z s₀).mul ha, laurentConst_const_mul z hca⟩
end ValueAt
end GlobalTheory.Cont
