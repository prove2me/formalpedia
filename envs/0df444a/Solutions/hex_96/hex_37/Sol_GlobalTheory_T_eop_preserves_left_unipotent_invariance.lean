-- Prove2me | solution 1 for GlobalTheory.T.eop_preserves_left_unipotent_invariance
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:22:13.2902+00:00
-- url     : https://prove2.me/submissions/8a155ffd-3b7f-47d3-9d19-99e47006e417

import Mathlib
import Definitions.hex_8c.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EopPreservesLeftUnipotentInvariance
import Mathlib
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_39.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EopPreservesLeftUnipotentInvarianceStatement
import Theorems.hex_36.hex_73.Thm_GlobalTheory_CuspRep_UnipInv_Eop_unip_left


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory GlobalTheory.CuspRep
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a r : ℕ) (f : Sm E a), (∀ (x : BlockIx a r → Ad E) (g : GA E a), f.1 (unip x * g) = f.1 g) → ∀ (τ : E →+* ℂ) (i j : Fin a) (x : BlockIx a r → Ad E) (g : GA E a), (Eop τ i j f).1 (unip x * g) = (Eop τ i j f).1 g := by
  first | exact @GlobalTheory.CuspRep.UnipInv.Eop_unip_left | exact GlobalTheory.CuspRep.UnipInv.Eop_unip_left | (intros; apply GlobalTheory.CuspRep.UnipInv.Eop_unip_left <;> assumption)
end _root_.GlobalTheory.T
