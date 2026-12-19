-- Prove2me | solution 1 for ProperEqExtensive.AppB.nf_quasiProper_iff
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T22:04:51.77303+00:00
-- url     : https://prove2.me/submissions/690e01ae-0569-45da-8523-b45e5c4906e4

import Mathlib
import Definitions.hex_40.hex_0e.Def_ProperEqExtensive_QuasiProper
import Definitions.hex_85.hex_d9.Def_ProperEqExtensive_NFEmbed
import Theorems.hex_2e.hex_43.Thm_ProperEqExtensive_theorem_4_2
import Theorems.hex_1c.hex_8a.Thm_ProperEqExtensive_Sec2_quasiProper_chain
import Theorems.hex_37.hex_9d.Thm_ProperEqExtensive_Sec4_ustar_parent_eq_max

namespace ProperEqExtensive.AppB

open ProperEqExtensive

lemma mem_acts (a : ℕ) (j : Fin 1) (σ : Fin (a + 2)) (hσ : σ ≠ 0) : σ ∈ (nfTFDP a).acts j := by
  have : j = 0 := Subsingleton.elim _ _
  subst this
  simp [TFDP.acts, hσ]

lemma qprop_seq (a : ℕ) (w : Fin (a + 2) → ℝ) (ε : ℝ) (hε : 0 ≤ ε) (x : Fin (a + 2) → ℝ)
    (h : (nfTFDP a).IsQuasiProperBR w ε x) : (nfTFDP a).IsSeqProperBR w ε x := by
  obtain ⟨hx, hpos, hc⟩ := h
  refine ⟨hx, hpos, fun σ σ' hlt => ?_⟩
  obtain ⟨hle, a', ha', heq⟩ := Sec4.ustar_parent_eq_max (nfTFDP a) w 0
  have hpar : (nfTFDP a).parent 0 = 0 := rfl
  rw [hpar] at hle heq
  by_cases h0 : σ = 0
  · subst h0
    by_cases h0' : σ' = 0
    · subst h0'; exact absurd hlt (lt_irrefl _)
    · exact absurd (hle σ' (mem_acts a 0 σ' h0')) (not_le.mpr hlt)
  · by_cases h0' : σ' = 0
    · subst h0'
      have h1 : x σ ≤ ε * x a' := hc 0 σ (mem_acts a 0 σ h0) a' ha' (by rw [heq]; exact hlt)
      have h2 : x a' ≤ x 0 := by
        have := hx.2.1 0
        rw [hpar] at this
        rw [this]
        exact Finset.single_le_sum (fun i _ => hx.2.2 i) ha'
      exact h1.trans (mul_le_mul_of_nonneg_left h2 hε)
    · exact hc 0 σ (mem_acts a 0 σ h0) σ' (mem_acts a 0 σ' h0') hlt

theorem nf_quasiProper_iff' (n : ℕ) (a : Fin n → ℕ) (u : Fin n → (∀ i, Fin (a i + 1)) → ℚ)
    (x : (nfEFG n a u).Profile) :
    (nfEFG n a u).IsQuasiProperEq x ↔ (nfEFG n a u).IsNFProperEqPoint x := by
  constructor
  · rintro ⟨xt, εt, hpos, hε, hx, hq⟩
    exact (theorem_4_2.2 (nfEFG n a u) x).1
      ⟨xt, εt, hpos, hε, hx, fun t i => qprop_seq (a i) _ _ (hpos t).le _ (hq t i)⟩
  · exact (Sec2.quasiProper_chain (nfEFG n a u) x).1

end ProperEqExtensive.AppB

open ProperEqExtensive in
theorem solution (n : ℕ) (a : Fin n → ℕ) (u : Fin n → (∀ i, Fin (a i + 1)) → ℚ)
    (x : (nfEFG n a u).Profile) :
    (nfEFG n a u).IsQuasiProperEq x ↔ (nfEFG n a u).IsNFProperEqPoint x :=
  ProperEqExtensive.AppB.nf_quasiProper_iff' n a u x
