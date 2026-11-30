-- Prove2me | solution 1 for Formalism.MainNotions.product_first_zeroth_parts.Gs_ram
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T23:38:22.612388+00:00
-- url     : https://prove2.me/submissions/054207e8-0f62-4217-9358-eaaf9737e900

import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_31.hex_02.Def_Formalism_GL3MeanSquares_PrimeOrderRamificationResults
import Definitions.hex_a8.hex_3f.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_OrthSum
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_aa.hex_da.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_Pc
import Definitions.hex_e8.hex_ba.Def_Formalism_SharpRestriction_GlobalSchurBounds_FiniteModelOfAdmissibleTransports
import Theorems.hex_7b.hex_ab.Thm_Formalism_MainNotions_product_first_zeroth_parts_ram_of
import Theorems.hex_ec.hex_ee.Thm_Formalism_MainNotions_product_first_zeroth_parts_Gs_apply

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
variable (hF : FiSt D u) (hM : DiaMul D u) (hX : CrossDia D u) (hU : UnfAll D u)
include hF hM hX hU
namespace Formalism.MainNotions.product_first_zeroth_parts
theorem _root_.solution {i : ℕ} (hi : i ≤ D.R.m) (v) {φ : Fn D u i} (hφ : φ ∈ MramI D u i) : Gs D u i v φ ∈ MramI D u i := by
  rw [Gs_apply]
  exact Submodule.sum_mem _ (fun a _ => Submodule.smul_mem _ _ ((ram_of hF hM hX hU i hi v φ hφ).2.2.1 a))
end Formalism.MainNotions.product_first_zeroth_parts
