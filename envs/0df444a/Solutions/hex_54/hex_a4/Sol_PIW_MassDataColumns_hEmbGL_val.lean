-- Prove2me | solution 1 for PIW.MassDataColumns.hEmbGL_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T13:43:16.191126+00:00
-- url     : https://prove2.me/submissions/ed14ca71-4eb7-4431-b443-98c31bd2fec8

import Definitions.hex_c6.hex_18.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_LocRed
import Definitions.hex_22.hex_d8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_LeviEmbeddingBlock32
import Definitions.hex_f7.hex_1f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_HBlock

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PIW PIW.MassDataColumns
open Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge Formalism.L2.SG.TypedSets Formalism.L2.SG.Measures Formalism.L2.SG.Sub
  Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain Formalism.FourierDecayAlt.S3
open scoped Matrix
variable {A : Type} [CommRing A] (r k : ℕ)
namespace PIW.MassDataColumns
theorem _root_.solution (g : GL (Fin k) A) :
    ((hEmbGL r k g : GL (Idx r k) A) : Matrix (Idx r k) (Idx r k) A) = hEmb r (g : Matrix (Fin k) (Fin k) A) := rfl
end PIW.MassDataColumns
