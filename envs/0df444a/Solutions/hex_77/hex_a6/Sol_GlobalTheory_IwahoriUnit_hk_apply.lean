-- Prove2me | solution 1 for GlobalTheory.IwahoriUnit.hk_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T01:56:16.600147+00:00
-- url     : https://prove2.me/submissions/2887a929-de87-4b2a-8854-87244df67c56

import Mathlib
import Definitions.hex_cf.hex_69.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwDomMul
import Definitions.hex_19.hex_d0.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PairwiseDisjointCell
import Definitions.hex_0c.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaDistributionHeisenbergInvariant
import Definitions.hex_8c.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTracePowRestrictNeZero
import Theorems.hex_dc.hex_38.Thm_GlobalTheory_IwahoriUnit_cosets_eq_orbit
import Theorems.hex_c6.hex_5d.Thm_UpperTheory_V_AlgebraTools_hkApply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.GLDoubling
open GlobalTheory GlobalTheory.IwahoriUnit
variable {G : Type} [Group G]
variable {E V : Type} [Field E] [AddCommGroup V] [Module E V]
namespace GlobalTheory.IwahoriUnit
theorem _root_.solution (π : Representation E G V) (I : Subgroup G) (x : G) (h : (cosets I x).Finite)
    (v : UpperTheory.V.Hi.fixd π I) :
    (UpperTheory.V.AlgebraTools.hk π I x v : V) = ∑ᶠ q ∈ cosets I x, π q.out v := by
  rw [cosets_eq_orbit] at h ⊢
  have : Finite (MulAction.orbit I (x : G ⧸ I)) := h
  have := Fintype.ofFinite (MulAction.orbit I (x : G ⧸ I))
  rw [UpperTheory.V.AlgebraTools.hk, (UpperTheory.V.AlgebraTools.hkApply E G V π I I x h).1 v, UpperTheory.V.Hi.dc,
    ← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, LinearMap.sum_apply]
end GlobalTheory.IwahoriUnit
