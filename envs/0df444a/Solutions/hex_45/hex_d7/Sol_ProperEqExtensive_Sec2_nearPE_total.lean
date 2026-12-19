-- Prove2me | solution 1 for ProperEqExtensive.Sec2.nearPE_total
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T18:23:16.014491+00:00
-- url     : https://prove2.me/submissions/0dbf513c-24f3-47ec-b4c7-a8565287b6fa

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq
import Theorems.hex_92.hex_c7.Thm_ProperEqExtensive_T57_exists_nfProperEq
import Theorems.hex_5f.hex_86.Thm_ProperEqExtensive_Sec2_rational_approx

namespace ProperEqExtensive.Sec2

open ProperEqExtensive

theorem nearPE_total' (C : EFG → Prop) (c : List Bool) : (nearPEProblem C c).Nonempty := by
  by_cases h : ∃ (Γ : EFG) (δ : ℚ), C Γ ∧ 0 < δ ∧ c = Γ.enc ++ encRat δ
  · obtain ⟨Γ, δ, hC, hδ, hc⟩ := h
    obtain ⟨xs, hxs⟩ := T57.exists_nfProperEq Γ
    obtain ⟨q, hq⟩ := rational_approx Γ xs (δ : ℝ) (by exact_mod_cast hδ)
    exact ⟨Γ.encProfile q, Or.inr ⟨Γ, δ, hC, hδ, hc, q, rfl, xs, hxs, hq.le⟩⟩
  · exact ⟨[], Or.inl h⟩

end ProperEqExtensive.Sec2

open ProperEqExtensive in
theorem solution (C : EFG → Prop) (c : List Bool) : (nearPEProblem C c).Nonempty :=
  ProperEqExtensive.Sec2.nearPE_total' C c
