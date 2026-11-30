-- Prove2me | solution 1 for Formalism.MainNotions.product_first_zeroth_parts.Rat0_of_IntOffT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:21:49.208754+00:00
-- url     : https://prove2.me/submissions/432959e7-6f71-41f9-850a-02b691639db0

import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_31.hex_02.Def_Formalism_GL3MeanSquares_PrimeOrderRamificationResults
import Definitions.hex_a8.hex_3f.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_OrthSum
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_aa.hex_da.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_Pc
import Definitions.hex_e8.hex_ba.Def_Formalism_SharpRestriction_GlobalSchurBounds_FiniteModelOfAdmissibleTransports
import Theorems.hex_43.hex_40.Thm_Formalism_MainNotions_product_first_zeroth_parts_rat_of_into
import Theorems.hex_c7.hex_0c.Thm_Formalism_MainNotions_product_first_zeroth_parts_S_span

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
namespace Formalism.MainNotions.product_first_zeroth_parts
theorem _root_.solution (w : D.what₂.places.Pl) (hw : ¬ OverT D u w) (h5 : IntOffT D u) : Rat0 D u := fun v =>
  ⟨rat_of_into w _ _ _ (h5 0 (Nat.zero_le _) w hw v).1 (S_span 0 w),
    rat_of_into w _ _ _ (h5 0 (Nat.zero_le _) w hw v).2 (S_span 0 w)⟩
end Formalism.MainNotions.product_first_zeroth_parts
