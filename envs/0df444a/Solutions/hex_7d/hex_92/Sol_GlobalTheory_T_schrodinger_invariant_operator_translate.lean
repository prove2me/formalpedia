-- Prove2me | solution 1 for GlobalTheory.T.schrodinger_invariant_operator_translate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:10:10.115173+00:00
-- url     : https://prove2.me/submissions/f369fa14-f114-4ad1-aef4-36fe6babbf73

import Mathlib
import Definitions.hex_88.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerInvariantOperatorTranslate
import Definitions.hex_a6.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPairingStdP
import Definitions.hex_b8.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerInvariantOperatorTranslateStatement
import Theorems.hex_86.hex_a1.Thm_GlobalTheory_ArchUniq_commute_line_invariance_target
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_73.hex_27.Thm_GlobalTheory_Orb_IsGroupCoord_pi


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped SchwartzMap
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {V V₁ : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] (P : V → V → ℝ), GlobalTheory.ArchUniq.IsPairing P → ∀ (T : 𝓢(V, ℂ) →L[ℂ] 𝓢(V₁, ℂ)) (u : V × V), (∀ (s : ℝ) (f g : 𝓢(V, ℂ)), ⇑g = GlobalTheory.ArchUniq.schrF P (s • u) ⇑f → T g = T f) → ∀ (w : V × V) (s : ℝ) (h h₁ g g₁ : 𝓢(V, ℂ)), ⇑h₁ = GlobalTheory.ArchUniq.schrF P (s • u) ⇑h → ⇑g = GlobalTheory.ArchUniq.schrF P w ⇑h → ⇑g₁ = GlobalTheory.ArchUniq.schrF P w ⇑h₁ → T g₁ = Complex.exp (-(2 * Real.pi * Complex.I) * ((s * GlobalTheory.ArchUniq.omega P w u : ℝ) : ℂ)) • T g := by
  first | exact @GlobalTheory.ArchUniq.commute_line_invariance_target | exact GlobalTheory.ArchUniq.commute_line_invariance_target | (intros; apply GlobalTheory.ArchUniq.commute_line_invariance_target <;> assumption)
end _root_.GlobalTheory.T
