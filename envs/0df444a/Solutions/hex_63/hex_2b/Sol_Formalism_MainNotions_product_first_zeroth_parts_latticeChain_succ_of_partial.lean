-- Prove2me | solution 1 for Formalism.MainNotions.product_first_zeroth_parts.latticeChain_succ_of_partial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:58:07.054685+00:00
-- url     : https://prove2.me/submissions/c8699ff0-a333-4183-9045-fff7dec2c30e

import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_31.hex_02.Def_Formalism_GL3MeanSquares_PrimeOrderRamificationResults
import Definitions.hex_a8.hex_3f.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_OrthSum
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_aa.hex_da.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_Pc
import Definitions.hex_e8.hex_ba.Def_Formalism_SharpRestriction_GlobalSchurBounds_FiniteModelOfAdmissibleTransports
import Theorems.hex_88.hex_a2.Thm_Formalism_MainNotions_product_first_zeroth_parts_exists_exponent_e1_latticeInto
import Theorems.hex_ca.hex_b2.Thm_Formalism_MainNotions_product_first_zeroth_parts_Into_mono
import Theorems.hex_00.hex_8d.Thm_Formalism_MainNotions_product_first_zeroth_parts_lossK_mono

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
theorem _root_.solution (C : ℝ) (hC : 0 ≤ C) (h : LatticeChainWithoutLast D u C) : PointsLemma D u (C + 1) := by
  intro w hw
  obtain ⟨hA, hB⟩ := h w hw
  refine ⟨fun i hi => ⟨fun hs => Into_mono (lossK_mono (by linarith)) ((hA i hi).1 hs), fun hs => ?_,
    exists_exponent_e1_latticeInto C hC w i (hA i hi).1 (hA i hi).2⟩, hB⟩
  obtain ⟨BV, h1, h2⟩ := (hA i hi).2 hs
  exact ⟨BV, h1, Into_mono (lossK_mono (by linarith)) h2⟩
end Formalism.MainNotions.product_first_zeroth_parts
