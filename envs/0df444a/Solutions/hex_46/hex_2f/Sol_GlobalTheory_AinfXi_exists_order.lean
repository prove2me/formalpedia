-- Prove2me | solution 1 for GlobalTheory.AinfXi.exists_order
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T04:11:07.541476+00:00
-- url     : https://prove2.me/submissions/24e72991-1b10-473e-92de-a21968b91985

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_22.hex_e8.Def_ReciprocityTheory_DualLattices_CyclicRecursionStatement
import Definitions.hex_8c.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_XiMulNu
import Definitions.hex_a1.hex_09.Def_ReciprocityTheory_DualLattices_AinfFacts
import Definitions.hex_d5.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FontaineAinfLocalDomainXiAdicOrder
import Theorems.hex_25.hex_1c.Thm_GlobalTheory_AinfXi_ker_theta
import Theorems.hex_4b.hex_fb.Thm_GlobalTheory_AinfXi_eq_zero_of_forall_dvd
import Theorems.hex_69.hex_42.Thm_ReciprocityTheory_PGsh_Ainf_ker_theta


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
open GlobalTheory.Sandwich
variable {p : ℕ} [hp : Fact p.Prime] {C : Type} [Field C] [IsAlgClosed C] [CharZero C]
  {v : Valuation C NNReal} {O : Type} [CommRing O] [Algebra O C]
  [Fact ¬IsUnit (p : O)] [IsAdicComplete (span {(p : O)}) O]
variable (hv : v.Integers O) (ε : PreTilt O p) (hε : IsPrimitiveRoot (root ε).untilt p)
include hv hε
namespace GlobalTheory.AinfXi
theorem _root_.solution (x : Ainf p O) (hx : x ≠ 0) :
    ∃ (N : ℕ) (y : Ainf p O), x = xi ε ^ N * y ∧ fontaineTheta O p y ≠ 0 := by
  classical
  have hex : ∃ N, ¬ xi ε ^ N ∣ x := by
    by_contra h
    exact hx (eq_zero_of_forall_dvd hv ε hε x fun N => by_contra fun h' => h ⟨N, h'⟩)
  have hM := Nat.find_spec hex
  have hM0 : Nat.find hex ≠ 0 := fun h => hM (by rw [h, pow_zero]; exact one_dvd _)
  obtain ⟨N, hN⟩ := Nat.exists_eq_succ_of_ne_zero hM0
  obtain ⟨y, hy⟩ : xi ε ^ N ∣ x := not_not.1 (Nat.find_min hex (by omega))
  refine ⟨N, y, hy, fun h0 => hM ?_⟩
  obtain ⟨y1, rfl⟩ := mem_span_singleton'.1 (by rw [← ker_theta hv ε hε]; exact h0)
  rw [hN, Nat.succ_eq_add_one]
  exact ⟨y1, by rw [hy]; ring⟩
end GlobalTheory.AinfXi
