-- Prove2me | solution 1 for P2M_GlobalTheory_TorsionForm_TranslInv_setIntegral_add_right__0e39d49b4c4c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T17:21:37.065932+00:00
-- url     : https://prove2.me/submissions/18c4a406-e38d-4536-ad10-af4e64b1145a

import Mathlib
import Definitions.hex_3c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicConnectionAddSection
import Definitions.hex_a8.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnCompPeriodTranslationStatement
import Definitions.hex_8f.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnSquarePeriodFunctionStatement
import Definitions.hex_11.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SetIntegralAddRight

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.TranslInv
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ}
namespace GlobalTheory.TorsionForm.TranslInv
theorem _root_.solution {F' : Type} [NormedAddCommGroup F'] [NormedSpace ℝ F'] (D : Set (Fl g))
    (x : Fl g) (G : Fl g → F') :
    ∫ y in (· + x) ⁻¹' D, G (y + x) = ∫ y in D, G y :=
  (MeasureTheory.measurePreserving_add_right MeasureTheory.volume x).setIntegral_preimage_emb
    (MeasurableEquiv.addRight x).measurableEmbedding G D
end GlobalTheory.TorsionForm.TranslInv
