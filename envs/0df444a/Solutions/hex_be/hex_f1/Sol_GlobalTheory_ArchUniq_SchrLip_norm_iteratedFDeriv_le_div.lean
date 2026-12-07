-- Prove2me | solution 1 for GlobalTheory.ArchUniq.SchrLip.norm_iteratedFDeriv_le_div
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:13:21.246483+00:00
-- url     : https://prove2.me/submissions/012dca50-82e1-4e55-b0c9-f30dab930035

import Mathlib
import Definitions.hex_a6.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPairingStdP
import Definitions.hex_20.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerSmallTranslationContinuity
import Theorems.hex_67.hex_78.Thm_Formalism_FrobeniusOrbits_Inertia_sup


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped SchwartzMap
noncomputable section
open GlobalTheory GlobalTheory.ArchUniq GlobalTheory.ArchUniq.SchrLip
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
namespace GlobalTheory.ArchUniq.SchrLip
theorem _root_.solution (h : 𝓢(V, ℂ)) (k m : ℕ) (z : V) :
    ‖iteratedFDeriv ℝ m h z‖ ≤
      2 ^ k * (Finset.Iic (k, m)).sup (fun p : ℕ × ℕ => SchwartzMap.seminorm ℂ p.1 p.2) h / (1 + ‖z‖) ^ k := by
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (k, m)) le_rfl le_rfl h z
end GlobalTheory.ArchUniq.SchrLip
