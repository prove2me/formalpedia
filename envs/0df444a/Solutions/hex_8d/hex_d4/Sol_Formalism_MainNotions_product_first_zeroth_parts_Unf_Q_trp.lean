-- Prove2me | solution 1 for Formalism.MainNotions.product_first_zeroth_parts.Unf.Q_trp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:48:34.247238+00:00
-- url     : https://prove2.me/submissions/efa26fad-089e-4869-8664-e7e2a433701a

import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_31.hex_02.Def_Formalism_GL3MeanSquares_PrimeOrderRamificationResults
import Definitions.hex_a8.hex_3f.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_OrthSum
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_aa.hex_da.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_Pc
import Definitions.hex_e8.hex_ba.Def_Formalism_SharpRestriction_GlobalSchurBounds_FiniteModelOfAdmissibleTransports
import Theorems.hex_80.hex_a4.Thm_Formalism_MainNotions_product_first_zeroth_parts_Unf_P_U
import Theorems.hex_54.hex_ed.Thm_Formalism_MainNotions_product_first_zeroth_parts_Unf_Q_E
import Theorems.hex_35.hex_cd.Thm_Formalism_MainNotions_product_first_zeroth_parts_sum_upOperator_eq_card_pow_mul_sum
import Theorems.hex_bb.hex_9c.Thm_Formalism_MainNotions_product_first_zeroth_parts_T_ne
import Theorems.hex_87.hex_66.Thm_Formalism_MainNotions_product_first_zeroth_parts_Unf_cardC
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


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
open Formalism.MainNotions.product_first_zeroth_parts.Unf
variable {i : ℕ} {v : (D.mem u).A.vT} (H : Unf D u i v)
include H
namespace Formalism.MainNotions.product_first_zeroth_parts.Unf
theorem _root_.solution {φ : Fn D u i} (hφ : φ ∈ (D.fm u).Fi i) (hU : Uop D u i v φ ∈ (D.fm u).Fi i) (Λ) {x} (hx : x ≠ 0) (y) :
    H.Q Λ x (trp D u i v φ) y = trV (fun x => H.Q Λ x φ y) := by
  unfold trp
  rw [LinearMap.smul_apply, map_smul, Pi.smul_apply, LinearMap.comp_apply, H.Q_E hU Λ hx]
  have : trP (fun f => H.P Λ f (Uop D u i v φ) y) = trP (opU (fun x => H.Q Λ x φ y)) := by
    unfold trP; refine Finset.sum_congr rfl (fun f hf => ?_)
    exact H.P_U hφ Λ (Finset.mem_filter.mp hf).2 y
  rw [this, sum_upOperator_eq_card_pow_mul_sum, cardC, smul_eq_mul, inv_mul_cancel_left₀ (pow_ne_zero _ (T_ne D u))]
end Formalism.MainNotions.product_first_zeroth_parts.Unf
