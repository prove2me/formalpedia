-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.IdCellInSW.smul_e_mem_XS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:32:17.456661+00:00
-- url     : https://prove2.me/submissions/baba8592-f29e-4660-8317-0d65a8bbaf21

import Mathlib
import Definitions.hex_16.hex_6e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdentityCellTrace_AlgIdentity
import Definitions.hex_aa.hex_4c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RelevantCarrierNonempty_InSCarrierNonempty
import Definitions.hex_6f.hex_90.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_FourParts
import Definitions.hex_55.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdentityCellTrace_TermIdIffInSOf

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
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.FourParts
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.IdCellInSW
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace PI.UnitaryGroupMassFormula.IdCellInSW
theorem _root_.solution {D : D7} {T : D.host.E} (G : FlagG (VS D) D.R.rS T) (a : Fin D.R.rS) (t : D.host.E)
    (ht : t ∈ Jd D a) : t • G.e a ∈ XS D G :=
  Submodule.subset_span ⟨a, t, (FractionalIdeal.mem_coe).1 ht, rfl⟩
end PI.UnitaryGroupMassFormula.IdCellInSW
