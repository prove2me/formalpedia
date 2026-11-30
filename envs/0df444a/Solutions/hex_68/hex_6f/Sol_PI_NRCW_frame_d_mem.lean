-- Prove2me | solution 1 for PI.NRCW.frame_d_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:37:44.513132+00:00
-- url     : https://prove2.me/submissions/a2136b9f-123a-441f-84ae-3ca941765cae

import Mathlib
import Definitions.hex_84.hex_12.Def_Formalism_PeriodIntegrals_PairValDefs
import Definitions.hex_9b.hex_96.Def_Formalism_PeriodIntegrals_NormRepChange
import Definitions.hex_a9.hex_ec.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationChange_Development
import Definitions.hex_05.hex_c4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationChange_NlamFrameMem
import Definitions.hex_4e.hex_81.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationChange_CoefXOfMemXS
import Definitions.hex_67.hex_00.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationChange_CoefXOfMemSpanO
import Definitions.hex_35.hex_04.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationChange_CoefXFinsetSum
import Theorems.hex_c3.hex_38.Thm_PI_NRCW_Xa_le_X
import Theorems.hex_13.hex_8b.Thm_PI_NRCW_frame_castSucc
import Theorems.hex_9f.hex_23.Thm_PI_NRCW_frame_last
import Theorems.hex_5e.hex_81.Thm_PI_NRCW_nlam_frame_mem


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
open PI PI.NRCW
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat PI.PairValDefs IsDedekindDomain
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T : E}
namespace PI.NRCW
theorem _root_.solution {Λ : Submodule (𝓞 E) S.V} (G : LFlag S r T) {n : S.V ≃ₗ[E] S.V} (hn : n ∈ NLam Λ G)
    (b : Fin (r + 1)) : n (frame G b) - frame G b ∈ G.fl.X := by
  obtain ⟨he, hz⟩ := nlam_frame_mem G hn
  induction b using Fin.lastCases with
  | last => rw [frame_last]; exact hz
  | cast i => rw [frame_castSucc]; exact Xa_le_X _ _ (he i)
end PI.NRCW
