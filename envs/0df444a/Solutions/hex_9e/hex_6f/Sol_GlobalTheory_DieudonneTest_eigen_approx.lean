-- Prove2me | solution 1 for GlobalTheory.DieudonneTest.eigen_approx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:01:29.887339+00:00
-- url     : https://prove2.me/submissions/2336c053-913e-41df-a681-0feb24c9f318

import Mathlib
import Definitions.hex_57.hex_10.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__InjectiveOfSmulMemRange_2dd4f395430d1cd0
import Definitions.hex_1d.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SettingInhabited_bf38ba281c486211
import Theorems.hex_2a.hex_e3.Thm_GlobalTheory_DieudonneTest_eigen_step
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_db.hex_61.Thm_GlobalTheory_PDivGroup_tateLevel_apply
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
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
attribute [local simp] GlobalTheory.PDivGroup.tateLevel_apply



set_option autoImplicit false
noncomputable section
open WittVector Ideal CategoryTheory Opposite Function
open GlobalTheory GlobalTheory.DieudonneTest
open PDivGroup Sandwich Dieudonne
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (span {(p : O)}) O]
namespace GlobalTheory.DieudonneTest
theorem _root_.solution [IsDomain (PreTilt O p)] {ε : PreTilt O p}
    (hε : IsPrimitiveRoot (root ε).untilt p) (n : ℕ) {a : Ainf p O}
    (h : WittVector.frobenius a = WittVector.frobenius (xi ε) * a) :
    ∃ c : ℤ, (p : Ainf p O) ^ n ∣ a - c * Sandwich.mu ε := by
  induction n generalizing a with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨c, b, rfl, hb⟩ := eigen_step hε h
    obtain ⟨d, e, he⟩ := ih hb
    refine ⟨c + p * d, e, ?_⟩
    rw [pow_succ', mul_assoc, ← he]
    push_cast
    ring
end GlobalTheory.DieudonneTest
