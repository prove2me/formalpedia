-- Prove2me | solution 1 for ContiguousCake597.Approximate.HD.eolGraph_end
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:08:06.956292+00:00
-- url     : https://prove2.me/submissions/1cad3b74-75c3-44d4-a55b-e7001ed4e5d7

import Definitions.hex_8a.hex_40.Def_ContiguousCake597_Approximate_HDLine

namespace ContiguousCake597.Approximate.HD

theorem bitsN_inj {n u v : ℕ} (hu : u < 2 ^ n) (hv : v < 2 ^ n) (h : bitsN n u = bitsN n v) :
    u = v := by
  rw [← numB_bitsN_of_lt n u hu, ← numB_bitsN_of_lt n v hv, h]

theorem bitsN_zero (n : ℕ) : bitsN n 0 = List.replicate n false := by
  simp [bitsN, List.ofFn_const]

theorem eval_length_of_WF (C : ConstrSOSP.Circuit) (hC : C.WF) (l : List Bool) :
    (C.eval l).length = C.n := by
  simp [ConstrSOSP.Circuit.eval, hC.2.1]

theorem eolNxt_isSome_iff (S P : ConstrSOSP.Circuit) (hS : S.WF) (w : ℕ) (hw : w < 2 ^ S.n) :
    (eolNxt S P w).isSome = true ↔
      (S.eval (bitsN S.n w) ≠ bitsN S.n w ∧ P.eval (S.eval (bitsN S.n w)) = bitsN S.n w) := by
  rw [Option.isSome_iff_exists]
  simp only [eolNxt_eq_some, eolEdge]
  have hl := eval_length_of_WF S hS (bitsN S.n w)
  constructor
  · rintro ⟨v, -, hv, hne, h1, h2⟩
    refine ⟨fun h => hne (bitsN_inj hw hv (h1 ▸ h).symm), by rw [h1]; exact h2⟩
  · rintro ⟨h1, h2⟩
    have hb := bitsN_numB' S.n _ hl
    refine ⟨numB (S.eval (bitsN S.n w)), hw, by have := numB_lt (S.eval (bitsN S.n w)); rwa [hl] at this, ?_, hb.symm, by rw [hb]; exact h2⟩
    intro h; apply h1; rw [← hb, ← h]

theorem eolPrv_isSome_iff (S P : ConstrSOSP.Circuit) (hP : P.WF) (hn : S.n = P.n) (w : ℕ)
    (hw : w < 2 ^ S.n) :
    (eolPrv S P w).isSome = true ↔
      (P.eval (bitsN S.n w) ≠ bitsN S.n w ∧ S.eval (P.eval (bitsN S.n w)) = bitsN S.n w) := by
  rw [Option.isSome_iff_exists]
  simp only [eolPrv_eq_some, eolEdge]
  have hl : (P.eval (bitsN S.n w)).length = S.n := by rw [eval_length_of_WF P hP, hn]
  constructor
  · rintro ⟨u, hu, -, hne, h1, h2⟩
    refine ⟨fun h => hne (bitsN_inj hu hw (h2 ▸ h)), by rw [h2]; exact h1⟩
  · rintro ⟨h1, h2⟩
    have hb := bitsN_numB' S.n _ hl
    refine ⟨numB (P.eval (bitsN S.n w)), by have := numB_lt (P.eval (bitsN S.n w)); rwa [hl] at this, hw, ?_, by rw [hb]; exact h2, hb.symm⟩
    intro h; apply h1; rw [← hb, h]

/-- **GL-end.** Every endpoint of the line graph is an End-of-Line solution. -/
theorem eolGraph_end (S P : ConstrSOSP.Circuit) (hS : S.WF) (hP : P.WF) (hn : S.n = P.n)
    (hS0 : S.eval (List.replicate S.n false) ≠ List.replicate S.n false) (w : ℕ)
    (h : (eolGraph S P).End w) : QuasiStrictNE.EOLSolution S P (bitsN S.n w) := by
  obtain ⟨hw, h⟩ := h
  change w < 2 ^ S.n at hw
  refine ⟨length_bitsN _ _, ?_⟩
  have hN := eolNxt_isSome_iff S P hS w hw
  have hP' := eolPrv_isSome_iff S P hP hn w hw
  change (w ≠ 0 ∧ (eolNxt S P w).isSome ≠ (eolPrv S P w).isSome) ∨ (w = 0 ∧ eolNxt S P 0 = none) at h
  rcases h with ⟨hw0, hne⟩ | ⟨rfl, h0⟩
  · have hx : bitsN S.n w ≠ List.replicate S.n false := by
      rw [← bitsN_zero]; intro h; exact hw0 (bitsN_inj hw (Nat.two_pow_pos _) h)
    cases ha : (eolNxt S P w).isSome <;> cases hb : (eolPrv S P w).isSome <;>
      rw [ha, hb] at hne <;> simp only [ne_eq, not_true_eq_false] at hne
    · -- no out-edge, in-edge
      have h1 := hP'.1 hb
      left; intro h2
      by_cases h3 : S.eval (bitsN S.n w) = bitsN S.n w
      · rw [h3] at h2; exact h1.1 h2
      · exact absurd (hN.2 ⟨h3, h2⟩) (by simp [ha])
    · -- out-edge, no in-edge
      have h1 := hN.1 ha
      right; refine ⟨fun h2 => ?_, hx⟩
      by_cases h3 : P.eval (bitsN S.n w) = bitsN S.n w
      · rw [h3] at h2; exact h1.1 h2
      · exact absurd (hP'.2 ⟨h3, h2⟩) (by simp [hb])
  · left
    rw [bitsN_zero] at hN ⊢
    intro h2
    have : (eolNxt S P 0).isSome = true := hN.2 ⟨hS0, h2⟩
    simp [h0] at this

end ContiguousCake597.Approximate.HD

open ContiguousCake597.Approximate.HD in
theorem solution (S P : ConstrSOSP.Circuit) (hS : S.WF) (hP : P.WF) (hn : S.n = P.n)
    (hS0 : S.eval (List.replicate S.n false) ≠ List.replicate S.n false) (w : ℕ)
    (h : (eolGraph S P).End w) : QuasiStrictNE.EOLSolution S P (bitsN S.n w) :=
  eolGraph_end S P hS hP hn hS0 w h
