-- Prove2me | solution 2 for GlobalTheory.TermRow.fl_mapLF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:16:16.570796+00:00
-- url     : https://prove2.me/submissions/61c9435c-25de-4e10-98ae-4c9081064548

import Mathlib
import Definitions.hex_e7.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowsMeanC
import Definitions.hex_13.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagFramesSameGradedDefinitePartLatticeEq
import Definitions.hex_48.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RatIota
import Definitions.hex_be.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowLatticeTermAdaptedNormalForm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions
open GlobalTheory GlobalTheory.TermRow
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
namespace GlobalTheory.TermRow
theorem _root_.solution {T : E} (γ : S.V ≃ₗ[E] S.V) (hγ : γ ∈ Formalism.HermitianLatticesTheory.isom S.hT) (F : Formalism.MainNotions.S.FlagG S r T) :
    (Formalism.L2.SG.TermOp.mapLF γ (⟨F, F.z⟩ : Formalism.MainNotions.S.Lat.LFlag S r T)).fl = Formalism.L2.SG.TermOp.mapFlag γ hγ F := by
  unfold Formalism.L2.SG.TermOp.mapLF
  rw [dif_pos hγ]
end GlobalTheory.TermRow
