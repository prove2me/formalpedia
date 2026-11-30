-- Prove2me | solution 1 for Formalism.MainNotions.product_first_zeroth_parts.transportEstimate_of_admissible
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:47:15.291867+00:00
-- url     : https://prove2.me/submissions/a428b450-e267-40cb-ba99-d99d023eb558

import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_31.hex_02.Def_Formalism_GL3MeanSquares_PrimeOrderRamificationResults
import Definitions.hex_a8.hex_3f.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_OrthSum
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_aa.hex_da.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_Pc
import Definitions.hex_e8.hex_ba.Def_Formalism_SharpRestriction_GlobalSchurBounds_FiniteModelOfAdmissibleTransports
import Theorems.hex_5e.hex_17.Thm_Formalism_MainNotions_product_first_zeroth_parts_baseChange_preserves_unitary_of
import Theorems.hex_73.hex_56.Thm_Formalism_MainNotions_product_first_zeroth_parts_Rat0_of_Int
import Theorems.hex_9b.hex_54.Thm_Formalism_MainNotions_product_first_zeroth_parts_FiSt_of
import Theorems.hex_74.hex_25.Thm_Formalism_MainNotions_PrimeDegreeVariant_baseChange_preserves_unitary_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.product_first_zeroth_parts
open Formalism.BasicNotions Classical NumberField
open Formalism.LogVandermondeBounds.product_first_zeroth_parts (pair opU opD nmV nmP trV trP opGs opGsStar opFF diaP diaV)
variable (D : D7) (u : D.what₂.Word)
attribute [instance] Unf.LcFin
variable {D u}
variable (D u)
variable {D u}
variable (D u)
variable {D u}
variable (D u)
variable {D u}
variable (D u)
attribute [instance] FreeT.XFin FreeT.act
variable {D u}
variable (D u)
variable {D u}
namespace Formalism.MainNotions.product_first_zeroth_parts
theorem _root_.solution (hT : admT D u) (hd : DiaFi D u) (hX : CrossDia D u) (hU : UnfAll D u) (hC : UComm D u)
    (h4 : IntAtT D u) (h5 : IntOffT D u) : Conclusion1 D u :=
  baseChange_preserves_unitary_of (FiSt_of h5 hd) hT.2.2.2 hX hU hC h4 h5 (Rat0_of_Int h5)
end Formalism.MainNotions.product_first_zeroth_parts
