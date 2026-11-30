-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.InSRelevantW.coefX_eq_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:32:19.078982+00:00
-- url     : https://prove2.me/submissions/40f9d947-aafa-4288-98bf-5aab3b216f8a

import Mathlib
import Definitions.hex_6f.hex_90.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_FourParts
import Definitions.hex_aa.hex_4c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RelevantCarrierNonempty_InSCarrierNonempty
import Theorems.hex_e6.hex_d9.Thm_PI_UnitaryGroupMassFormula_InSRelevantW_coefX_single_add
import Theorems.hex_a2.hex_ae.Thm_PI_UnitaryGroupMassFormula_InSRelevantW_xa_succ_decomp
import Theorems.hex_9b.hex_99.Thm_PI_UnitaryGroupMassFormula_InSRelevantW_xa_le_of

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
theorem _root_.solution {T T' : E} {G : FlagG S r T} {G' : FlagG S r T'}
    (h : ∀ a : Fin r, G'.e a - G.e a ∈ G.Xa a.val) (i : Fin r) {v : S.V} (hv : v ∈ G.Xa (i.val + 1)) :
    G'.coefX v i = G.coefX v i := by
  obtain ⟨c, w, hw, rfl⟩ := xa_succ_decomp G i hv
  have hle := xa_le_of h i.val
  have h1 : c • G.e i + w = c • G'.e i + (w - c • (G'.e i - G.e i)) := by
    rw [smul_sub]
    abel
  rw [coefX_single_add G i c hw, h1,
    coefX_single_add G' i c (hle (Submodule.sub_mem _ hw (Submodule.smul_mem _ _ (h i))))]
end PI.UnitaryGroupMassFormula.InSRelevantW
