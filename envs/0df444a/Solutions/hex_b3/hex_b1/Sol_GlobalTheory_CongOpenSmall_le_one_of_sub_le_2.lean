-- Prove2me | solution 2 for GlobalTheory.CongOpenSmall.le_one_of_sub_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T17:48:15.639486+00:00
-- url     : https://prove2.me/submissions/b1846e5c-cdc2-4f2e-a80f-a3c9d51a28e8

import Mathlib
import Definitions.hex_3a.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PolyApproxZeroPadic
import Definitions.hex_d9.hex_47.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousMapPFin
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_29.hex_29.Def_ReciprocityTheory_GeneralLinearIntegers_AlgebraMapIntMemOint
import Definitions.hex_45.hex_54.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdicCompletionCongruenceSubgroupsOpenCompactSmal
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.CongOpenSmall
variable {E : Type} [Field E] [NumberField E] (w : HeightOneSpectrum (𝓞 E)) (a : ℕ)
variable {w a}
namespace GlobalTheory.CongOpenSmall
theorem _root_.solution {x y : w.adicCompletion E} {c : WithZero (Multiplicative ℤ)} (hc : c ≤ 1)
    (hy : Valued.v y ≤ 1) (h : Valued.v (x - y) ≤ c) : Valued.v x ≤ 1 := by
  have := Valuation.map_add_le Valued.v (h.trans hc) hy
  rwa [sub_add_cancel] at this
end GlobalTheory.CongOpenSmall
