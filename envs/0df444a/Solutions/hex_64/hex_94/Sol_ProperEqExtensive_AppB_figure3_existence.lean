-- Prove2me | solution 1 for ProperEqExtensive.AppB.figure3_existence
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T03:40:28.801681+00:00
-- url     : https://prove2.me/submissions/89a0072d-9056-4fa3-bbfc-1fad22304d56

import Mathlib
import Theorems.hex_92.hex_c7.Thm_ProperEqExtensive_T57_exists_nfProperEq
import Theorems.hex_1c.hex_8a.Thm_ProperEqExtensive_Sec2_quasiProper_chain
import Theorems.hex_49.hex_fb.Thm_ProperEqExtensive_AppB_efpe_exists
import Theorems.hex_5a.hex_70.Thm_ProperEqExtensive_Sec2_qpe_isNash

open ProperEqExtensive in
theorem solution (Γ : EFG) :
    (∃ x : Γ.Profile, Γ.IsNFProperEqPoint x) ∧ (∃ x : Γ.Profile, Γ.IsQuasiProperEq x) ∧
      (∃ x : Γ.Profile, Γ.IsQuasiPerfectEq x) ∧ (∃ x : Γ.Profile, Γ.IsExtPerfectEq x) ∧
      ∃ x : Γ.Profile, ∀ i, x i ∈ (Γ.T i).seqPoly ∧
        ∀ y ∈ (Γ.T i).seqPoly, ip (Γ.uvec i x) y ≤ ip (Γ.uvec i x) (x i) := by
  obtain ⟨x, hx⟩ := T57.exists_nfProperEq Γ
  have hqp := (Sec2.quasiProper_chain Γ x).1 hx
  have hqpe := (Sec2.quasiProper_chain Γ x).2 hqp
  exact ⟨⟨x, hx⟩, ⟨x, hqp⟩, ⟨x, hqpe⟩, AppB.efpe_exists Γ, ⟨x, Sec2.qpe_isNash Γ x hqpe⟩⟩
