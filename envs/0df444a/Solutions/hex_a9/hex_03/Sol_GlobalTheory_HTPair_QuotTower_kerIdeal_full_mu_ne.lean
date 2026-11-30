-- Prove2me | solution 1 for GlobalTheory.HTPair.QuotTower.kerIdeal_full_mu_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T01:39:06.875956+00:00
-- url     : https://prove2.me/submissions/7870afd5-c189-449e-93e8-6dfe197affcf

import Mathlib
import Definitions.hex_d3.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToSpanSingletonConstGenInjective
import Definitions.hex_64.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRetractionMulP
import Theorems.hex_3c.hex_9c.Thm_GlobalTheory_HTPair_QuotTower_kerIdeal_full
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_aa.hex_70.Thm_GlobalTheory_PDiv_torsionIdeal_le_ker_iff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Coalgebra
open GlobalTheory GlobalTheory.HTPair
open GlobalTheory.PDiv
attribute [instance] QuotTower.commRing QuotTower.hopf QuotTower.cocomm QuotTower.finite
  QuotTower.projective
namespace GlobalTheory.HTPair
namespace QuotTower
theorem _root_.solution (p : ℕ) [Fact p.Prime] (O : Type) [CommRing O] [Nontrivial O] :
    kerIdeal ((QuotTower.full (PDivGroup.mu p O)).j 0) ≠ augIdeal O ((PDivGroup.mu p O).A 1) := by
  rw [QuotTower.kerIdeal_full]
  intro h
  have h1 : torsionIdeal O ((PDivGroup.mu p O).A 1) p ≤ RingHom.ker (AlgHom.id O _) :=
    (torsionIdeal_le_ker_iff p _).2 (by
      simpa using (PDivGroup.mu p O).pts_pow_self 1 (WithConv.toConv (AlgHom.id O _)))
  have h2 : muT O (p ^ 1) - 1 ∈ augIdeal O ((PDivGroup.mu p O).A 1) := by
    change counit (R := O) (muT O (p ^ 1) - 1) = 0
    rw [map_sub, (isGroupLikeElem_muT O _).counit_eq_one, Bialgebra.counit_one, sub_self]
  have h3 : muT O (p ^ 1) = 1 := sub_eq_zero.1 (h1 (h.ge h2))
  haveI : Fact (1 < p ^ 1) := ⟨by simpa using (Fact.out : p.Prime).one_lt⟩
  have h4 : (AddMonoidAlgebra.single (1 : ZMod (p ^ 1)) (1 : O)) = AddMonoidAlgebra.single 0 1 := h3
  exact one_ne_zero (AddMonoidAlgebra.single_left_injective one_ne_zero h4)
end QuotTower
end GlobalTheory.HTPair
