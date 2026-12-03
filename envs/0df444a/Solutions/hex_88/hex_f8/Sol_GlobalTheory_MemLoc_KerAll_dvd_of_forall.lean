-- Prove2me | solution 1 for GlobalTheory.MemLoc.KerAll.dvd_of_forall
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T08:31:50.019324+00:00
-- url     : https://prove2.me/submissions/c9047936-db48-467e-866d-8ebc72df7eea

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_58.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FontaineThetaEqZeroIffFontaineXiElementDvd
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_04.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TeichmullerTiltMinusOneDvdOfThetaFrobeniusZero
import Theorems.hex_25.hex_48.Thm_GlobalTheory_MemLoc_KerAll_rt_pow
import Theorems.hex_b6.hex_3d.Thm_GlobalTheory_MemLoc_KerAll_nm_mul
import Theorems.hex_5f.hex_d7.Thm_GlobalTheory_MemLoc_KerAll_nm_pow
import Theorems.hex_bb.hex_b6.Thm_GlobalTheory_MemLoc_KerAll_nm_nonneg
import Theorems.hex_16.hex_ef.Thm_GlobalTheory_MemLoc_KerAll_nm_le
import Theorems.hex_a3.hex_75.Thm_GlobalTheory_MemLoc_KerAll_nm_pos
import Theorems.hex_02.hex_91.Thm_GlobalTheory_MemLoc_KerAll_dvd_of_nm_le
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.MemLoc GlobalTheory.MemLoc.KerAll
open Ideal
variable {l : ℕ} [hl : Fact l.Prime]
namespace GlobalTheory.MemLoc.KerAll
theorem _root_.solution {x c : Per.Fl l} (hx : x ≠ 0) (h : ∀ n, x ∣ c * rt x n) : x ∣ c := by
  refine dvd_of_nm_le hx ?_
  by_contra hlt
  push Not at hlt
  have hp := nm_pos hx
  have hr : 1 < nm c / nm x := (one_lt_div hp).2 hlt
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (nm x)⁻¹ hr
  obtain ⟨d, hd⟩ := h n
  have h1 : nm c * nm (rt x n) ≤ nm x := by
    rw [← nm_mul, hd, nm_mul]
    exact mul_le_of_le_one_right hp.le (nm_le d)
  have h2 := pow_le_pow_left₀ (mul_nonneg (nm_nonneg _) (nm_nonneg _)) h1 (l ^ n)
  rw [mul_pow, ← nm_pow (rt x n), rt_pow] at h2
  have h3 : (nm c / nm x) ^ n ≤ (nm c / nm x) ^ l ^ n :=
    pow_le_pow_right₀ hr.le (Nat.lt_pow_self hl.out.one_lt).le
  have h4 : (nm c / nm x) ^ l ^ n ≤ (nm x)⁻¹ := by
    rw [div_pow, div_le_iff₀ (pow_pos hp _), inv_mul_eq_div, le_div_iff₀ hp]
    exact h2
  linarith
end GlobalTheory.MemLoc.KerAll
