-- Prove2me | solution 1 for GlobalTheory.HeckeParts.dcOp_translate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T07:02:51.377294+00:00
-- url     : https://prove2.me/submissions/49fe8362-d226-4bfe-a710-8c50cc70d890

import Mathlib
import Definitions.hex_a3.hex_05.Def_Formalism_LocalToGlobal_IndefiniteReal_Bridge
import Definitions.hex_38.hex_98.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsDCOfMemDoubleCoset
import Definitions.hex_41.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsAntiInvolutionOfChars
import Definitions.hex_12.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormalFamilyOrthogonalDecomposition
import Definitions.hex_03.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DcOpCommOfCommute
import Theorems.hex_31.hex_17.Thm_GlobalTheory_HeckeParts_dcOp_rInv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.IndefR.Bridge Formalism.L2.Col
open GlobalTheory GlobalTheory.HeckeParts
variable {G : Type} [Group G] {J Q L : Subgroup G}
namespace GlobalTheory.HeckeParts
theorem _root_.solution (hs : Splits Q J L) {x : G} {A : Finset G} (hA : IsDC J x A) (hL : ∀ a ∈ A, a ∈ L)
    {F : G → ℂ} (hF : RInv J F) {κ : G} (hκ : κ ∈ Q) (h : G) :
    dcOp A F (h * κ) = dcOp A (fun g => F (g * κ)) h := by
  obtain ⟨k₁, h₁, k₂, hl, rfl, hc⟩ := hs κ hκ
  rw [← (hc k₁ hl).eq, ← mul_assoc, dcOp_rInv hA hF k₁ h₁]
  refine Finset.sum_congr rfl fun a ha => ?_
  show F (h * k₂ * a) = F (h * a * (k₂ * k₁))
  rw [← mul_assoc, hF k₁ h₁, mul_assoc, (hc a (hL a ha)).eq, mul_assoc]
end GlobalTheory.HeckeParts
