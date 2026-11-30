-- Prove2me | solution 1 for GlobalTheory.HeckePartial.eulerPoly_heckeFam_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T02:39:20.715828+00:00
-- url     : https://prove2.me/submissions/ab81a234-2b41-4184-8ffb-6ba8160e8cd8

import Mathlib
import Definitions.hex_4a.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsSplitOfIsInertAt
import Definitions.hex_1b.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeLEntireAndNonzeroAtOneHolds
import Definitions.hex_c0.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DedekindZetaEulerProductMulSubOneEntireNeZero
import Definitions.hex_64.hex_7b.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HeckeLPartialContinuationHolds
import Theorems.hex_da.hex_bb.Thm_GlobalTheory_LFun_Bounded_norm_le
import Theorems.hex_3c.hex_bd.Thm_GlobalTheory_LFun_bounded_heckeFam
import Theorems.hex_ac.hex_2c.Thm_GlobalTheory_LFun_eulerPoly_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open Formalism.L2.Host (HChar)
open GlobalTheory.LFun GlobalTheory.HeckeOne
open GlobalTheory.CMVal (eulerFactor IsHeckeL)
open GlobalTheory GlobalTheory.HeckePartial
variable {K : Type} [Field K] [NumberField K]
namespace GlobalTheory.HeckePartial
theorem _root_.solution {χ : HChar K} (hu : χ.IsUnitary) (w : HeightOneSpectrum (𝓞 K)) {s : ℂ}
    (hs : 0 < s.re) : eulerPoly (heckeFam χ w) (npow w (-s)) ≠ 0 :=
  eulerPoly_ne_zero fun _ hb => ((bounded_heckeFam ∅ hu).norm_le le_rfl (Set.notMem_empty w) hb).trans_lt
    (Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast one_lt_absNorm w) (by linarith))
end GlobalTheory.HeckePartial
