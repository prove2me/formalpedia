-- Prove2me | solution 1 for PI.NRCW.nlam_frame_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:28:15.354314+00:00
-- url     : https://prove2.me/submissions/d72c4967-566d-4475-bb1d-7f3fed03e7e8

import Mathlib
import Definitions.hex_84.hex_12.Def_Formalism_PeriodIntegrals_PairValDefs
import Definitions.hex_9b.hex_96.Def_Formalism_PeriodIntegrals_NormRepChange
import Definitions.hex_a9.hex_ec.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationChange_Development
import Definitions.hex_05.hex_c4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationChange_NlamFrameMem
import Theorems.hex_7e.hex_c3.Thm_PI_NRCW_e_mem_Xa
import Theorems.hex_13.hex_08.Thm_PI_NRCW_z_mem_orth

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
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef PI.PairValDefs Matrix
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T : E}
namespace PI.NRCW
theorem _root_.solution {Λ : Submodule (𝓞 E) S.V} (G : LFlag S r T) {n : S.V ≃ₗ[E] S.V} (hn : n ∈ NLam Λ G) :
    (∀ i : Fin r, n (G.fl.e i) - G.fl.e i ∈ G.fl.Xa i.val) ∧ n G.fl.z - G.fl.z ∈ G.fl.X := by
  obtain ⟨-, h1, h2⟩ := hn
  exact ⟨fun i => h1 i.val _ (e_mem_Xa G.fl i), h2 _ (z_mem_orth G.fl)⟩
end PI.NRCW
