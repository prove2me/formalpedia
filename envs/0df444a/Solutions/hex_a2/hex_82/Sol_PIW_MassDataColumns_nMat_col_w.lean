-- Prove2me | solution 1 for PIW.MassDataColumns.nMat_col_w
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:49:29.393203+00:00
-- url     : https://prove2.me/submissions/6122549a-c120-40e5-8bec-af5166d32320

import Definitions.hex_0e.hex_45.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_HAdaptGen
import Definitions.hex_aa.hex_2e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_OneSubMulOneAdd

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
open Matrix Formalism.FourierDecayAlt.S3
open scoped Matrix
variable {K : Type} [Field K] (O : Subring K) {r k : ℕ}
namespace PIW.MassDataColumns
theorem _root_.solution (o : Idx r k → Fin k → K) (l : Idx r k → K) (g : K) (i : Fin k) :
    nMat o l g *ᵥ Pi.single (wI i) 1 = coefv o l g i := by
  ext t
  rw [Matrix.mulVec_single_one]
  rfl
end PIW.MassDataColumns
