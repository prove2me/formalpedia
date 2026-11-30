-- Prove2me | solution 1 for GlobalTheory.CrossOrbit.prod_add_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:14:00.119946+00:00
-- url     : https://prove2.me/submissions/ccbc03d0-90f8-4285-8bff-1a5a0d283466

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_fb.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_VirtualCharactersMulComapConjIndLinear
import Definitions.hex_4b.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsVirtualCharacterSemidirectOrbitCrossTerms
import Theorems.hex_cb.hex_fc.Thm_GlobalTheory_CrossOrbit_prod_inv_reindex

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical Pointwise
noncomputable section
open GlobalTheory GlobalTheory.CrossOrbit
variable {G Γ : Type} [Group G] [Group Γ] [Fintype Γ]
namespace GlobalTheory.CrossOrbit
theorem _root_.solution (φ : Γ →* MulAut G) (a b : G → ℂ) (g : G) :
    ∏ t : Γ, (a (φ t g) + b (φ t g)) = ∑ S : Finset Γ, crossTerm φ a b S g := by
  rw [prod_inv_reindex, Finset.prod_add, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun S _ => ?_
  unfold crossTerm
  rw [Finset.prod_ite]
  congr 1
  · congr 1; ext t; simp
  · congr 1; ext t; simp
end GlobalTheory.CrossOrbit
