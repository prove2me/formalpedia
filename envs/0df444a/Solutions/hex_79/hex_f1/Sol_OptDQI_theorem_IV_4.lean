-- Prove2me | solution 1 for OptDQI.theorem_IV_4
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:13:53.433967+00:00
-- url     : https://prove2.me/submissions/654a09d7-298c-412c-aaa3-1a435e412729

import Mathlib
import Definitions.hex_7a.hex_64.Def_OptDQI_Bent
import Theorems.hex_a0.hex_64.Thm_OptDQI_lemma_IV_3
import Theorems.hex_e0.hex_2a.Thm_OptDQI_lemma_E_1
import Theorems.hex_91.hex_71.Thm_OptDQI_lemma_E_3
import Theorems.hex_08.hex_c5.Thm_OptDQI_corollary_E_1

open OptDQI
/-- Theorem IV.4 (arXiv:2510.10967v2, p. 27, eq. (97)). For every positive integer $k$ and every nonempty
affine subspace $A \subseteq \mathbb F_2^{2k}$ of dimension $d$:
$|A \cap S_k| \le 2^d$ if $d < k$; $\le 2^{d-1} + 2^{k-2}$ if $k \le d < 2k - 1$; $\le 2^{2k-2}$ if
$d = 2k - 1$; $\le 2^{2k-1} - 2^{k-1}$ if $d = 2k$. -/
theorem solution (k d : ℕ) (hk : 1 ≤ k) (A : AffineSubspace (ZMod 2) (V k))
    (hA : (A : Set (V k)).Nonempty) (hdim : Module.finrank (ZMod 2) A.direction = d) :
    (d < k → (((A : Set (V k)) ∩ Sset k).ncard : ℝ) ≤ (2 : ℝ) ^ d) ∧
    (k ≤ d → d + 1 < 2 * k →
      (((A : Set (V k)) ∩ Sset k).ncard : ℝ) ≤ (2 : ℝ) ^ ((d : ℤ) - 1) + (2 : ℝ) ^ ((k : ℤ) - 2)) ∧
    (d + 1 = 2 * k → (((A : Set (V k)) ∩ Sset k).ncard : ℝ) ≤ (2 : ℝ) ^ ((2 * k : ℤ) - 2)) ∧
    (d = 2 * k → (((A : Set (V k)) ∩ Sset k).ncard : ℝ) ≤
      (2 : ℝ) ^ ((2 * k : ℤ) - 1) - (2 : ℝ) ^ ((k : ℤ) - 1)) := by
  refine ⟨fun hdk => ?_, fun hkd hd2 => ?_, fun hd1 => ?_, fun hd2 => ?_⟩
  · -- Lemma E.1
    have := (lemma_E_1 k d hk A hA hdim).2
    exact_mod_cast this
  · -- Lemma IV.3
    exact (lemma_IV_3 k d hk (by omega) A hA hdim hkd hd2).2
  · -- Lemma E.3
    have h := (lemma_E_3 k hk A hA (by rw [hdim]; exact hd1)).2
    have e : (2 : ℝ) ^ ((2 * k : ℤ) - 2) = 2 ^ (2 * k - 2) := by
      rw [← zpow_natCast]; congr 1; omega
    rw [e]
    exact_mod_cast h
  · -- Corollary E.1: `A` is the whole space
    have hfin : Module.finrank (ZMod 2) (V k) = 2 * k := by
      simp [V, Module.finrank_prod]; ring
    have htop : A = ⊤ := by
      have hdir : A.direction = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [hdim, hd2, hfin])
      exact (AffineSubspace.direction_eq_top_iff_of_nonempty hA).mp hdir
    subst htop
    have h := (corollary_E_1 k hk).2
    have e1 : (2 : ℝ) ^ ((2 * k : ℤ) - 1) = 2 ^ (2 * k - 1) := by
      rw [← zpow_natCast]; congr 1; omega
    have e2 : (2 : ℝ) ^ ((k : ℤ) - 1) = 2 ^ (k - 1) := by
      rw [← zpow_natCast]; congr 1; omega
    rw [e1, e2]
    have h' : ((((⊤ : AffineSubspace (ZMod 2) (V k)) : Set (V k)) ∩ Sset k).ncard : ℝ) =
        2 ^ (2 * k - 1) - 2 ^ (k - 1) := by exact_mod_cast h
    rw [h']
