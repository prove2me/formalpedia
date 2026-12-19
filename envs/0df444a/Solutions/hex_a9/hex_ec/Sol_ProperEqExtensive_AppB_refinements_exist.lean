-- Prove2me | solution 1 for ProperEqExtensive.AppB.refinements_exist
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T22:30:32.165801+00:00
-- url     : https://prove2.me/submissions/ed9d207a-9e31-4a98-9d71-878377e3b064

import Mathlib
import Definitions.hex_40.hex_0e.Def_ProperEqExtensive_QuasiProper
import Definitions.hex_df.hex_11.Def_ProperEqExtensive_QPE
import Theorems.hex_92.hex_c7.Thm_ProperEqExtensive_T57_exists_nfProperEq
import Theorems.hex_1c.hex_8a.Thm_ProperEqExtensive_Sec2_quasiProper_chain
import Theorems.hex_5a.hex_70.Thm_ProperEqExtensive_Sec2_qpe_isNash

namespace ProperEqExtensive.AppB

open ProperEqExtensive

theorem refinements_exist' (Γ : EFG) :
    ∃ x : Γ.Profile, Γ.IsNFProperEqPoint x ∧ Γ.IsQuasiProperEq x ∧ Γ.IsQuasiPerfectEq x ∧
      ∀ i, x i ∈ (Γ.T i).seqPoly ∧
        ∀ y ∈ (Γ.T i).seqPoly, ip (Γ.uvec i x) y ≤ ip (Γ.uvec i x) (x i) := by
  obtain ⟨x, hx⟩ := T57.exists_nfProperEq Γ
  have hq := (Sec2.quasiProper_chain Γ x).1 hx
  have hp := (Sec2.quasiProper_chain Γ x).2 hq
  exact ⟨x, hx, hq, hp, Sec2.qpe_isNash Γ x hp⟩

end ProperEqExtensive.AppB

open ProperEqExtensive in
theorem solution (Γ : EFG) :
    ∃ x : Γ.Profile, Γ.IsNFProperEqPoint x ∧ Γ.IsQuasiProperEq x ∧ Γ.IsQuasiPerfectEq x ∧
      ∀ i, x i ∈ (Γ.T i).seqPoly ∧
        ∀ y ∈ (Γ.T i).seqPoly, ip (Γ.uvec i x) y ≤ ip (Γ.uvec i x) (x i) :=
  ProperEqExtensive.AppB.refinements_exist' Γ
