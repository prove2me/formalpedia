-- Prove2me | solution 1 for ProperEqExtensive.Sec1.nearNash_reduces_nearPE
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:20:13.323061+00:00
-- url     : https://prove2.me/submissions/b48c1094-6a45-4b26-a03c-27d00de96580

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq
import Theorems.hex_07.hex_c3.Thm_ProperEqExtensive_Sec21_nfProper_isNash
import Theorems.hex_e8.hex_c0.Thm_ProperEqExtensive_Sec21_nfProperEqPoint_mem
import Theorems.hex_cf.hex_ae.Thm_CookPvsNP_polyTimeComputable_pairSnd
import Theorems.hex_4d.hex_6c.Thm_CookPvsNP_drop_polyTime

namespace ProperEqExtensive.Sec1

open ProperEqExtensive Classical

theorem nearNash_reduces_nearPE' (C : EFG → Prop) :
    SearchReduces
      (fun c => {y | (¬ ∃ (Γ : EFG) (δ : ℚ), C Γ ∧ 0 < δ ∧ c = Γ.enc ++ encRat δ) ∨
        ∃ (Γ : EFG) (δ : ℚ), C Γ ∧ 0 < δ ∧ c = Γ.enc ++ encRat δ ∧
          ∃ x : ∀ i : Fin Γ.n, Fin (Γ.T i).m → ℚ, y = Γ.encProfile x ∧
            ∃ xs : Γ.Profile, (∀ i, xs i ∈ (Γ.T i).seqPoly) ∧
              (∀ (i : Fin Γ.n) (s : ↥((Γ.T i).pure)),
                Γ.U i (Function.update xs i (s : Fin (Γ.T i).m → ℝ)) ≤ Γ.U i xs) ∧
              Γ.profDist (Γ.ofRat x) xs ≤ δ})
      (nearPEProblem C) := by
  obtain ⟨g, hg, hgspec⟩ := CookPvsNP.polyTimeComputable_pairSnd Bool Bool
  have hid : CookPvsNP.PolyTimeComputable (fun w : List Bool => w) := by
    simpa using CookPvsNP.drop_polyTime (A := Bool) 0
  refine ⟨fun w => w, g, hid, hg, fun c y hy => ?_⟩
  have hgy : g (pairCode c y) = y := hgspec c y
  rw [hgy]
  rcases hy with h | ⟨Γ, δ, hC, hδ, hc, x, hyx, xs, hPE, hd⟩
  · exact Or.inl h
  · exact Or.inr ⟨Γ, δ, hC, hδ, hc, x, hyx, xs, Sec21.nfProperEqPoint_mem Γ xs hPE,
      Sec21.nfProper_isNash Γ xs hPE, hd⟩

end ProperEqExtensive.Sec1

open ProperEqExtensive Classical in
theorem solution (C : EFG → Prop) :
    SearchReduces
      (fun c => {y | (¬ ∃ (Γ : EFG) (δ : ℚ), C Γ ∧ 0 < δ ∧ c = Γ.enc ++ encRat δ) ∨
        ∃ (Γ : EFG) (δ : ℚ), C Γ ∧ 0 < δ ∧ c = Γ.enc ++ encRat δ ∧
          ∃ x : ∀ i : Fin Γ.n, Fin (Γ.T i).m → ℚ, y = Γ.encProfile x ∧
            ∃ xs : Γ.Profile, (∀ i, xs i ∈ (Γ.T i).seqPoly) ∧
              (∀ (i : Fin Γ.n) (s : ↥((Γ.T i).pure)),
                Γ.U i (Function.update xs i (s : Fin (Γ.T i).m → ℝ)) ≤ Γ.U i xs) ∧
              Γ.profDist (Γ.ofRat x) xs ≤ δ})
      (nearPEProblem C) :=
  ProperEqExtensive.Sec1.nearNash_reduces_nearPE' C
