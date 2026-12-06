-- Prove2me | solution 1 for GlobalTheory.ArchRec.isDS_conj_rev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T19:43:43.638156+00:00
-- url     : https://prove2.me/submissions/94515104-d22b-4e35-9dfd-01896dd9499b

import Mathlib
import Definitions.hex_e8.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_L2UnitaryRepresentationData
import Definitions.hex_27.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ModelsAreCoverSeries
import Definitions.hex_0f.hex_23.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsDiscreteSeriesConjugateReverseContragredient
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_b5.hex_75.Thm_GlobalTheory_CoverModel_isDS_barRev


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.S GlobalTheory.ArchRec
open GlobalTheory GlobalTheory.ArchRec
namespace GlobalTheory.ArchRec
theorem _root_.solution : ∀ (n : ℕ) (ε : Fin n → Bool) (lam : Fin n → ℝ) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (σ : Mn n → (H →L[ℂ] H)), IsDS ε lam σ → IsDS (fun a => ε a.rev) (fun a => -lam a.rev) (fun g => σ ((g.map (starRingEnd ℂ)).submatrix Fin.rev Fin.rev)) :=
  fun _ _ _ _ _ _ _ hσ => GlobalTheory.CoverModel.isDS_barRev (fun _ => rfl) hσ
end GlobalTheory.ArchRec
