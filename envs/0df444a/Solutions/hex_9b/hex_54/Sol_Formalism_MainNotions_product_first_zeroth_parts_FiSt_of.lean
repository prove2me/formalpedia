-- Prove2me | solution 1 for Formalism.MainNotions.product_first_zeroth_parts.FiSt_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T13:59:13.467461+00:00
-- url     : https://prove2.me/submissions/ac2062e4-6b27-4739-9191-466b66eb7319

import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_31.hex_02.Def_Formalism_GL3MeanSquares_PrimeOrderRamificationResults
import Definitions.hex_a8.hex_3f.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_OrthSum
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_aa.hex_da.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_Pc
import Definitions.hex_e8.hex_ba.Def_Formalism_SharpRestriction_GlobalSchurBounds_FiniteModelOfAdmissibleTransports
import Theorems.hex_43.hex_40.Thm_Formalism_MainNotions_product_first_zeroth_parts_rat_of_into
import Theorems.hex_c7.hex_0c.Thm_Formalism_MainNotions_product_first_zeroth_parts_S_span
import Theorems.hex_7a.hex_22.Thm_Formalism_MainNotions_product_first_zeroth_parts_exists_offT
import Theorems.hex_64.hex_8b.Thm_Formalism_MainNotions_product_first_zeroth_parts_fi_of_rat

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
theorem _root_.solution (h5 : IntOffT D u) (hd : DiaFi D u) : FiSt D u := by
  obtain ⟨w, hw⟩ := exists_offT D u
  intro i hi v φ hφ
  exact ⟨fi_of_rat _ (rat_of_into w _ _ _ (h5 i hi w hw v).1 (S_span i w)) φ hφ,
    fi_of_rat _ (rat_of_into w _ _ _ (h5 i hi w hw v).2 (S_span i w)) φ hφ, hd i hi v φ hφ⟩
end Formalism.MainNotions.product_first_zeroth_parts
