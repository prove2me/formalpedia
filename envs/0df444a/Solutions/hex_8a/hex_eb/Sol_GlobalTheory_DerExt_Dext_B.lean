-- Prove2me | solution 1 for GlobalTheory.DerExt.Dext_B
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:26:33.218853+00:00
-- url     : https://prove2.me/submissions/a0cea8ca-ff7a-4d01-94b0-f831ffb0fd2d

import Mathlib
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_95.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerTowerQqPowLevelEqQ
import Definitions.hex_1c.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDerivationModIntegralExtensionPCube
import Theorems.hex_b4.hex_d4.Thm_GlobalTheory_DerExt_phi_comm
import Theorems.hex_b6.hex_be.Thm_GlobalTheory_DerExt_phi_one
import Theorems.hex_05.hex_c6.Thm_GlobalTheory_DerExt_traceDerivationFirstApprox_mul_left_isInt
import Theorems.hex_27.hex_48.Thm_GlobalTheory_DerExt_phi_bmul
import Theorems.hex_8c.hex_e8.Thm_GlobalTheory_KumDlog_int_add
import Theorems.hex_cb.hex_84.Thm_GlobalTheory_KumDlog_int_congr
import Theorems.hex_9d.hex_d3.Thm_GlobalTheory_KumDlog_int_mul
import Theorems.hex_ec.hex_e3.Thm_GlobalTheory_KumDlog_int_nat
import Theorems.hex_c2.hex_7b.Thm_GlobalTheory_KumDlog_int_pow
import Theorems.hex_4c.hex_7a.Thm_GlobalTheory_KumDlog_int_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DerExt
open GlobalTheory.K5 GlobalTheory.KumDlog
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (O0 p) Ω]
variable {ι : Type} [Fintype ι]
variable {B C : Subalgebra (O0 p) Ω} {u v : ι → Ω} {tr : Ω → Ω} {d : Ω → Ω}
namespace GlobalTheory.DerExt
theorem _root_.solution (h : DualData B C u v tr) (hd : IsDer B d) {b : Ω} (hb : b ∈ B) :
    IsInt p (Dext p u v tr d b - (p : Ω) ^ 3 * d b) := by
  have hCi := h.2.1
  have hu := h.2.2.1
  have hv := h.2.2.2.1
  have hsum := h.2.2.2.2.2.2.2.2.2
  have h1 := traceDerivationFirstApprox_mul_left_isInt h hd hb C.one_mem
  rw [mul_one, mul_one] at h1
  have h2 : IsInt p (psi u v (D0 u v tr d) b + p * b * D0 u v tr d 1) := by
    refine int_congr (int_sum Finset.univ _ fun k _ => int_mul (hCi _ (hu k))
      (phi_bmul h hd hb C.one_mem (hv k))) ?_
    rw [← hsum]
    simp only [psi, phi_one, mul_one, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [phi_comm _ (v k) b]; ring
  refine int_congr (int_add (int_mul (int_pow (int_nat p) 2) h1) (int_mul (int_nat p) h2)) ?_
  simp only [Dext]; ring
end GlobalTheory.DerExt
