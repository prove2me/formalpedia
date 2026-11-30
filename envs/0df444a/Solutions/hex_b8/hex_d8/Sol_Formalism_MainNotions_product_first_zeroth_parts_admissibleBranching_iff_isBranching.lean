-- Prove2me | solution 1 for Formalism.MainNotions.product_first_zeroth_parts.admissibleBranching_iff_isBranching
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:48:10.982546+00:00
-- url     : https://prove2.me/submissions/de6a06cc-03f0-426f-9580-0eec7cc341d9

import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_31.hex_02.Def_Formalism_GL3MeanSquares_PrimeOrderRamificationResults
import Definitions.hex_a8.hex_3f.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_OrthSum
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_aa.hex_da.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_Pc
import Definitions.hex_e8.hex_ba.Def_Formalism_SharpRestriction_GlobalSchurBounds_FiniteModelOfAdmissibleTransports
import Theorems.hex_cb.hex_3c.Thm_Formalism_MainNotions_product_first_zeroth_parts_isBr_wSh
import Theorems.hex_34.hex_b5.Thm_Formalism_MainNotions_product_first_zeroth_parts_wSh_wSh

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
open Formalism.MainNotions.PrimeDegreeVariant
namespace Formalism.MainNotions.product_first_zeroth_parts
theorem _root_.solution {D : D7} {u : D.what₂.Word} (P : Pend D u) :
    ArchimedeanSignatureMatching P ↔ ∀ τ, IsBr (Nm_succ D.R) ((D.fm u).lam D.R.m τ) ((D.fm u).sg τ) (P.br τ) := by
  refine ⟨fun H τ => ?_, fun H τ => isBr_wSh _ _ _ _ _ (H τ)⟩
  have := isBr_wSh _ _ _ (-(cTw D.R)) _ (H τ)
  unfold lamTr sgTr at this
  rwa [wSh_wSh, wSh_wSh] at this
end Formalism.MainNotions.product_first_zeroth_parts
