-- Prove2me | solution 1 for N4Code.linAlpha5_eq_two_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:39:55.38265+00:00
-- url     : https://prove2.me/submissions/33b2db44-49f6-4fb9-98d6-97e8f5b7af0a

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_3a.hex_d1.Thm_N4Code_flip35_involutive
import Theorems.hex_79.hex_0a.Thm_N4Code_dCode_flip35
import Theorems.hex_8b.hex_18.Thm_N4Code_linY5_flip35

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n3 n5 n6 : ℕ} (d : ℕ) (hn3 : 0 < n3) :
    linAlpha5 (linearCode n3 n5 n6) ⟨0, by omega⟩ d =
      2 * (Finset.univ.filter fun y : Word (n3 + n5 + n6) =>
        linY5 (linearCode n3 n5 n6) ⟨0, by omega⟩ y ∧
        dCode (linearCode n3 n5 n6) y = d ∧ y ⟨0, by omega⟩ = false).card := by
  let C := linearCode n3 n5 n6
  let t0 : Fin (n3 + n5 + n6) := ⟨0, by omega⟩
  have hA : Finset.univ.filter (fun y : Word (n3 + n5 + n6) => linY5 C t0 y ∧ dCode C y = d) =
      (Finset.univ.filter fun y => linY5 C t0 y ∧ dCode C y = d ∧ y t0 = false) ∪
      (Finset.univ.filter fun y => linY5 C t0 y ∧ dCode C y = d ∧ y t0 = true) := by
    ext y
    constructor
    · intro hy
      have hY := (Finset.mem_filter.mp hy).2.1
      have hd := (Finset.mem_filter.mp hy).2.2
      by_cases hyt : y t0
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨by simp, ⟨hY, hd, hyt⟩⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨by simp, ⟨hY, hd, by simpa using hyt⟩⟩)
    · intro hy
      rcases (Finset.mem_union.mp hy) with hy' | hy'
      · exact Finset.mem_filter.mpr ⟨by simp, (Finset.mem_filter.mp hy').2.1, (Finset.mem_filter.mp hy').2.2.1⟩
      · exact Finset.mem_filter.mpr ⟨by simp, (Finset.mem_filter.mp hy').2.1, (Finset.mem_filter.mp hy').2.2.1⟩
  have hdisj : Disjoint
      (Finset.univ.filter fun y : Word (n3 + n5 + n6) => linY5 C t0 y ∧ dCode C y = d ∧ y t0 = false)
      (Finset.univ.filter fun y : Word (n3 + n5 + n6) => linY5 C t0 y ∧ dCode C y = d ∧ y t0 = true) := by
    rw [Finset.disjoint_filter]
    intro y _ h1 h2
    have hbad : (false : Bool) = true := h1.2.2.symm.trans h2.2.2
    exact Bool.noConfusion hbad
  unfold linAlpha5
  have hA' : (Finset.univ.filter fun y : Word (n3 + n5 + n6) => linY5 C t0 y ∧ dCode C y = d) =
      (Finset.univ.filter fun y => linY5 C t0 y ∧ dCode C y = d ∧ y t0 = false) ∪
      (Finset.univ.filter fun y => linY5 C t0 y ∧ dCode C y = d ∧ y t0 = true) := hA
  have hcardA : (Finset.univ.filter fun y : Word (n3 + n5 + n6) => linY5 C t0 y ∧ dCode C y = d).card =
      (Finset.univ.filter fun y => linY5 C t0 y ∧ dCode C y = d ∧ y t0 = false).card +
        (Finset.univ.filter fun y => linY5 C t0 y ∧ dCode C y = d ∧ y t0 = true).card := by
    rw [hA', Finset.card_union_of_disjoint hdisj]
  have hbij : (Finset.univ.filter fun y : Word (n3 + n5 + n6) => linY5 C t0 y ∧ dCode C y = d ∧ y t0 = true).card =
      (Finset.univ.filter fun y : Word (n3 + n5 + n6) => linY5 C t0 y ∧ dCode C y = d ∧ y t0 = false).card := by
    apply Finset.card_bij (fun y hy => flip35 y)
    · intro y hy
      rcases (Finset.mem_filter.mp hy).2 with ⟨hY, hd, hyt⟩
      have ht03 : t0.val < n3 + n5 := by
        simp [t0]
        omega
      have hY' : linY5 C t0 (flip35 y) := by
        simpa [C] using (linY5_flip35 (n3 := n3) (n5 := n5) (n6 := n6) y t0 ht03).2 hY
      have hd' : dCode C (flip35 y) = d := by
        simpa [C] using (dCode_flip35 (n3 := n3) (n5 := n5) (n6 := n6) y).trans hd
      have hyt' : flip35 y t0 = false := by
        simp [flip35, ht03, t0, hyt]
      exact Finset.mem_filter.mpr ⟨by simp, ⟨hY', hd', hyt'⟩⟩
    · intro a ha b hb hab
      have hfi : flip35 (flip35 a) = a := flip35_involutive a
      have hfj : flip35 (flip35 b) = b := flip35_involutive b
      calc
        a = flip35 (flip35 a) := hfi.symm
        _ = flip35 (flip35 b) := by rw [hab]
        _ = b := hfj
    · intro z hz
      refine ⟨flip35 z, ?_, ?_⟩
      · rcases (Finset.mem_filter.mp hz).2 with ⟨hY, hd, hytf⟩
        have ht03 : t0.val < n3 + n5 := by
          simp [t0]
          omega
        have hY' : linY5 C t0 (flip35 z) := by
          simpa [C] using (linY5_flip35 (n3 := n3) (n5 := n5) (n6 := n6) z t0 ht03).2 hY
        have hd' : dCode C (flip35 z) = d := by
          simpa [C] using (dCode_flip35 (n3 := n3) (n5 := n5) (n6 := n6) z).trans hd
        have hyt' : flip35 z t0 = true := by
          simp [flip35, ht03, t0, hytf]
        exact Finset.mem_filter.mpr ⟨by simp, ⟨hY', hd', hyt'⟩⟩
      · exact flip35_involutive z
  rw [hcardA, hbij]
  ring
end N4Code
