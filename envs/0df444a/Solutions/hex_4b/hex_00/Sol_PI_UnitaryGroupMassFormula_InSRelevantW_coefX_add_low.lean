-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.InSRelevantW.coefX_add_low
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:32:18.269025+00:00
-- url     : https://prove2.me/submissions/4cae9ec7-73dc-4da1-8140-c0d1cc9f8a87

import Mathlib
import Definitions.hex_6f.hex_90.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_FourParts
import Definitions.hex_aa.hex_4c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RelevantCarrierNonempty_InSCarrierNonempty
import Theorems.hex_e6.hex_d9.Thm_PI_UnitaryGroupMassFormula_InSRelevantW_coefX_single_add
import Theorems.hex_a2.hex_ae.Thm_PI_UnitaryGroupMassFormula_InSRelevantW_xa_succ_decomp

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
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.InSRelevantW
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.FourParts
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
namespace PI.UnitaryGroupMassFormula.InSRelevantW
theorem _root_.solution {T : E} (G : FlagG S r T) (i : Fin r) {a b : S.V} (ha : a ∈ G.Xa (i.val + 1))
    (hb : b ∈ G.Xa i.val) : G.coefX (a + b) i = G.coefX a i := by
  obtain ⟨c, w, hw, rfl⟩ := xa_succ_decomp G i ha
  rw [add_assoc, coefX_single_add G i c (Submodule.add_mem _ hw hb), coefX_single_add G i c hw]
end PI.UnitaryGroupMassFormula.InSRelevantW
