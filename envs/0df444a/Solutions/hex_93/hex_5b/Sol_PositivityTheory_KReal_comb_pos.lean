-- Prove2me | solution 1 for PositivityTheory.KReal.comb_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:57:12.599049+00:00
-- url     : https://prove2.me/submissions/1f741909-8262-4eb0-8fed-4fa727c34005

import Definitions.hex_c9.hex_75.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreShape
import Definitions.hex_fa.hex_68.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreCasW
import Definitions.hex_d2.hex_d7.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreComb
import Theorems.hex_00.hex_eb.Thm_PositivityTheory_KReal_cas_lt
import Theorems.hex_de.hex_9f.Thm_PositivityTheory_KReal_abs_up
import Theorems.hex_48.hex_1f.Thm_PositivityTheory_KReal_abs_down
import Theorems.hex_bb.hex_40.Thm_PositivityTheory_KReal_abs_pos_down
import Theorems.hex_7e.hex_99.Thm_PositivityTheory_KReal_extreme
import Theorems.hex_8f.hex_3e.Thm_PositivityTheory_KReal_cw_root
import Theorems.hex_89.hex_c4.Thm_PositivityTheory_KReal_degW_const
import Theorems.hex_f2.hex_a8.Thm_PositivityTheory_KReal_degW_laPos
import Theorems.hex_b8.hex_9a.Thm_PositivityTheory_KReal_degW_root
import Theorems.hex_ea.hex_15.Thm_PositivityTheory_KReal_shape_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.ThetaSummability.Real ReciprocityTheory.ChartRestriction.G.ThK.Real FockH1Action MvPolynomial Matrix
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.KReal
namespace PositivityTheory.KReal
theorem _root_.solution {p q r s n m : ℕ} (hp : p ≤ r) (hq : q ≤ s) (hn : 0 < n) (hm : 0 < m) (c0 τ : ℚ)
    (h1 : c0 = n + cPair r s) (h2 : c0 = m - cPair r s)
    (w1 : (0 : ℚ) < n + 2 * cPair p q) (w2 : (0 : ℚ) < m - 2 * cPair p q) :
    CombOK p q c0 τ (laPos p q r s n m) := by
  obtain ⟨hs, hu⟩ := shape_pos hp hq hn hm c0 h1 h2
  refine ⟨hs, hu, ?_⟩
  intro ν a b hab hR hD hS hdeg
  have hne : a ≠ b := by
    rintro rfl
    rcases a with k | l <;> exact hab trivial
  apply cas_lt hne hR
  have hdr := degW_root (cPair p q) hne hR
  rw [degW_laPos hp hq] at hdr
  have e1 : c0 - cPair r s = n := by linarith
  have e2 : c0 + cPair r s = m := by linarith
  rw [degW_const, e1, e2, Nat.abs_cast, Nat.abs_cast] at hdeg
  have hA := abs_up (shiftNu (cPair p q) (laPos p q r s n m) b)
  have hB := abs_down (shiftNu (cPair p q) (laPos p q r s n m) a)
  have hBeq : |shiftNu (cPair p q) (laPos p q r s n m) a - 1| -
      |shiftNu (cPair p q) (laPos p q r s n m) a| = 1 := by
    linarith
  obtain ⟨ea, eb, eo⟩ := cw_root hne hR
  have hn' : (0 : ℚ) < n := by exact_mod_cast hn
  have hm' : (0 : ℚ) < m := by exact_mod_cast hm
  rcases a with k | l <;> rcases b with k' | l'
  · exact absurd trivial hab
  · have sa : shiftNu (cPair p q) (laPos p q r s n m) (Sum.inl k) =
        (if (k : ℕ) < p then (n : ℚ) else 0) := by
      show (if (k : ℕ) < p then (n : ℚ) else 0) + cPair p q - cPair p q = _
      ring
    have hk : p ≤ (k : ℕ) := by
      by_contra hk
      push_neg at hk
      rw [sa, if_pos hk, abs_pos_down hn] at hBeq
      norm_num at hBeq
    have hl : (l' : ℕ) < q := by
      by_contra hl
      push_neg at hl
      have h5 : ν (Sum.inr l') + cPair p q ≤ 0 := hS.2.1 l' hl
      have e : ν (Sum.inr l') = (if (l' : ℕ) < q then (m : ℚ) else 0) - cPair p q + 1 := eb
      rw [if_neg (not_lt.mpr hl)] at e
      linarith
    refine (extreme hD).2 k l' hR ?_ ?_ ?_
    · intro j' hj'
      have hj'' : (j' : ℕ) < q := lt_trans (Fin.lt_def.mp hj') hl
      show (if (j' : ℕ) < q then (m : ℚ) else 0) - cPair p q =
        (if (l' : ℕ) < q then (m : ℚ) else 0) - cPair p q
      rw [if_pos hj'', if_pos hl]
    · intro i' hi'
      have hi'' : ¬ ((i' : ℕ) < p) := not_lt.mpr (le_trans hk (le_of_lt (Fin.lt_def.mp hi')))
      show (if (i' : ℕ) < p then (n : ℚ) else 0) + cPair p q =
        (if (k : ℕ) < p then (n : ℚ) else 0) + cPair p q
      rw [if_neg hi'', if_neg (not_lt.mpr hk)]
    · show (0 : ℚ) < ((if (l' : ℕ) < q then (m : ℚ) else 0) - cPair p q) -
        ((if (k : ℕ) < p then (n : ℚ) else 0) + cPair p q)
      rw [if_pos hl, if_neg (not_lt.mpr hk)]
      linarith
  · have sa : shiftNu (cPair p q) (laPos p q r s n m) (Sum.inr l) =
        (if (l : ℕ) < q then (m : ℚ) else 0) := by
      show (if (l : ℕ) < q then (m : ℚ) else 0) - cPair p q + cPair p q = _
      ring
    have hl : q ≤ (l : ℕ) := by
      by_contra hl
      push_neg at hl
      rw [sa, if_pos hl, abs_pos_down hm] at hBeq
      norm_num at hBeq
    have hk : (k' : ℕ) < p := by
      by_contra hk
      push_neg at hk
      have h5 : ν (Sum.inl k') - cPair p q ≤ 0 := hS.1 k' hk
      have e : ν (Sum.inl k') = (if (k' : ℕ) < p then (n : ℚ) else 0) + cPair p q + 1 := eb
      rw [if_neg (not_lt.mpr hk)] at e
      linarith
    refine (extreme hD).1 k' l hR ?_ ?_ ?_
    · intro i' hi'
      have hi'' : (i' : ℕ) < p := lt_trans (Fin.lt_def.mp hi') hk
      show (if (i' : ℕ) < p then (n : ℚ) else 0) + cPair p q =
        (if (k' : ℕ) < p then (n : ℚ) else 0) + cPair p q
      rw [if_pos hi'', if_pos hk]
    · intro j' hj'
      have hj'' : ¬ ((j' : ℕ) < q) := not_lt.mpr (le_trans hl (le_of_lt (Fin.lt_def.mp hj')))
      show (if (j' : ℕ) < q then (m : ℚ) else 0) - cPair p q =
        (if (l : ℕ) < q then (m : ℚ) else 0) - cPair p q
      rw [if_neg hj'', if_neg (not_lt.mpr hl)]
    · show (0 : ℚ) < ((if (k' : ℕ) < p then (n : ℚ) else 0) + cPair p q) -
        ((if (l : ℕ) < q then (m : ℚ) else 0) - cPair p q)
      rw [if_pos hk, if_neg (not_lt.mpr hl)]
      linarith
  · exact absurd trivial hab
end PositivityTheory.KReal
