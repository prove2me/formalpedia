-- Prove2me | solution 1 for GlobalTheory.AinfXi.ainf_local_xi_order
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T04:44:04.644227+00:00
-- url     : https://prove2.me/submissions/6a67d575-aef3-45e8-b456-a26f47ac4084

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_22.hex_e8.Def_ReciprocityTheory_DualLattices_CyclicRecursionStatement
import Definitions.hex_8c.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_XiMulNu
import Definitions.hex_a1.hex_09.Def_ReciprocityTheory_DualLattices_AinfFacts
import Definitions.hex_d5.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FontaineAinfLocalDomainXiAdicOrder
import Theorems.hex_c7.hex_83.Thm_GlobalTheory_AinfXi_isDomain_ainf
import Theorems.hex_94.hex_0f.Thm_GlobalTheory_AinfXi_isLocalRing_ainf
import Theorems.hex_25.hex_1c.Thm_GlobalTheory_AinfXi_ker_theta
import Theorems.hex_ce.hex_98.Thm_GlobalTheory_AinfXi_xi_nzd
import Theorems.hex_46.hex_2f.Thm_GlobalTheory_AinfXi_exists_order
import Theorems.hex_69.hex_42.Thm_ReciprocityTheory_PGsh_Ainf_ker_theta
import Theorems.hex_0e.hex_ca.Thm_ReciprocityTheory_PGsh_Ainf_theta_nu
import Theorems.hex_01.hex_9a.Thm_ReciprocityTheory_PGsh_Ainf_theta_surj
import Theorems.hex_17.hex_ee.Thm_ReciprocityTheory_PGsh_Ainf_xi_nzd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open WittVector Ideal
open GlobalTheory GlobalTheory.AinfXi
open ReciprocityTheory.PGsh.Up GlobalTheory.Sandwich Matrix
namespace GlobalTheory.AinfXi
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O], v.Integers O → ∀ ε : PreTilt O p, IsPrimitiveRoot (root ε).untilt p → IsDomain (Ainf p O) ∧ IsLocalRing (Ainf p O) ∧ RingHom.ker (WittVector.fontaineTheta O p) = Ideal.span {xi ε} ∧ Function.Surjective (WittVector.fontaineTheta O p) ∧ WittVector.fontaineTheta O p (nu ε) ≠ 0 ∧ xi ε ≠ 0 ∧ (∀ x : Ainf p O, x ≠ 0 → ∃ (N : ℕ) (y : Ainf p O), x = xi ε ^ N * y ∧ WittVector.fontaineTheta O p y ≠ 0) := by
  intro p _ C _ _ _ v O _ _ _ _ hv ε hε
  haveI := isDomain_ainf (p := p) hv
  refine ⟨inferInstance, isLocalRing_ainf hv, ker_theta hv ε hε,
    ReciprocityTheory.PGsh.Ainf.theta_surj p O hv, ReciprocityTheory.PGsh.Ainf.theta_nu p O hv ε hε, fun h => ?_,
    fun x hx => exists_order hv ε hε x hx⟩
  exact one_ne_zero (xi_nzd hv ε hε 1 (by rw [h, mul_zero]))
end GlobalTheory.AinfXi
