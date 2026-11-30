-- Prove2me | solution 1 for GlobalTheory.BadCount.Inh.exists_whit_half
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T23:12:59.683359+00:00
-- url     : https://prove2.me/submissions/a6374c97-3d81-4b39-b592-3c0c573b3cd2

import Definitions.hex_0c.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BadElt
import Definitions.hex_ef.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWhittakerDatumAndHalfLevels
import Theorems.hex_cd.hex_bf.Thm_GlobalTheory_BadCount_Inh_isHalf_halfH
import Theorems.hex_fe.hex_df.Thm_GlobalTheory_BadCount_Inh_isWhit_whitP

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ArithmeticCylinders GlobalTheory.BadCount Module
noncomputable section
open GlobalTheory GlobalTheory.BadCount GlobalTheory.BadCount.Inh
variable {A : Type} [CommRing A] {n : ℕ}
variable (D : D7)
namespace GlobalTheory.BadCount.Inh
theorem _root_.solution : ∀ (D : D7) (ψ : ∀ kv : (Σ k : Fin 2, D.nd.PlG k), AddChar (ZMod (D.host.g kv.1)) ℂ),
    (∀ kv, ψ kv ≠ 1) → (∃ (P : Subgroup (G0g D.nd)) (lam : P →* ℂˣ), IsWhit D P lam ψ) ∧ ∀ k, ∃ H, IsHalf D k H :=
  fun D ψ hψ => ⟨⟨whitP D, _, isWhit_whitP D ψ hψ⟩, fun k => ⟨halfH D k, isHalf_halfH D k⟩⟩
end GlobalTheory.BadCount.Inh
