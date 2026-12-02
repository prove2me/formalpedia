-- Prove2me | solution 1 for OnlineCRS.Combine.fkg_active_set
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T16:53:54.763021+00:00
-- url     : https://prove2.me/submissions/e2b89cc4-62fb-42ff-8aa1-947fc902d3f0

import Mathlib.Combinatorics.SetFamily.FourFunctions
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import Definitions.hex_56.hex_10.Def_OnlineCRS_Combine_DownClosed
import Definitions.hex_ed.hex_14.Def_OnlineCRS_Combine_chi
import Definitions.hex_74.hex_0f.Def_OnlineCRS_Combine_activeProb
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option Elab.async false
/- Helpers adapted from the verified public submission 33ca7ed3-cacd-45a6-afd0-c612eef828f4 by Nickrobbins95, for Theorem 1.9 of Feldman, Svensson and Zenklusen. -/
namespace MaxA3bCombine
open OnlineCRS.Combine
variable {N : Type*} [Fintype N] [DecidableEq N]
/-- product form of `activeProb` -/
def ap (x : N → ℝ) (A : Finset N) : ℝ := ∏ e, if e ∈ A then x e else 1 - x e

lemma activeProb_eq_ap (x : N → ℝ) (A : Finset N) : activeProb x A = ap x A := by
  unfold activeProb ap
  rw [← Finset.prod_mul_prod_compl A]
  congr 1
  · apply Finset.prod_congr rfl
    intro e he
    rw [if_pos he]
  · apply Finset.prod_congr rfl
    intro e he
    rw [if_neg (Finset.mem_compl.mp he)]

lemma ap_nonneg (x : N → ℝ) (hx : ∀ e, 0 ≤ x e ∧ x e ≤ 1) (A : Finset N) : 0 ≤ ap x A := by
  unfold ap
  apply Finset.prod_nonneg
  intro e _
  split_ifs
  · exact (hx e).1
  · linarith [(hx e).2]

lemma ap_mul (x : N → ℝ) (A B : Finset N) :
    ap x A * ap x B = ap x (A ∩ B) * ap x (A ∪ B) := by
  unfold ap
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro e _
  by_cases ha : e ∈ A <;> by_cases hb : e ∈ B <;>
    simp [ha, hb, Finset.mem_inter, Finset.mem_union]; ring

lemma ap_sum (x : N → ℝ) : ∑ A : Finset N, ap x A = 1 := by
  have h := Fintype.prod_add (fun e => x e) (fun e => 1 - x e)
  simp only [add_sub_cancel, Finset.prod_const_one] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro A _
  rw [← activeProb_eq_ap]
  rfl

lemma harris_general (μ : Finset N → ℝ) (hμ0 : 0 ≤ μ)
    (hμ : ∀ A B, μ A * μ B ≤ μ (A ∩ B) * μ (A ∪ B))
    (f g : Finset N → ℝ) (hf0 : 0 ≤ f) (hg0 : 0 ≤ g) (hf : Antitone f) (hg : Antitone g) :
    (∑ A, μ A * f A) * ∑ A, μ A * g A ≤ (∑ A, μ A) * ∑ A, μ A * (f A * g A) := by
  have key := fkg (α := (Finset N)ᵒᵈ) (μ := μ ∘ OrderDual.ofDual) (f := f ∘ OrderDual.ofDual)
    (g := g ∘ OrderDual.ofDual) (fun a => hμ0 _) (fun a => hf0 _) (fun a => hg0 _)
    hf.dual_left hg.dual_left
    (fun a b => (hμ (OrderDual.ofDual a) (OrderDual.ofDual b)).trans (le_of_eq (mul_comm _ _)))
  exact key

lemma chi_inter {G₁ G₂ : Finset (Finset N)} {A : Finset N} {e : N}
    (h₁ : chi e A G₁ G₁) (h₂ : chi e A G₂ G₂) : chi e A (G₁ ∩ G₂) (G₁ ∩ G₂) := by
  intro I hI hG
  rw [Finset.mem_inter] at hG ⊢
  exact ⟨h₁ I hI hG.1, h₂ I hI hG.2⟩

lemma chi_anti {G : Finset (Finset N)} {A B : Finset N} {e : N} (hAB : A ⊆ B)
    (h : chi e B G G) : chi e A G G :=
  fun I hI hG => h I (hI.trans hAB) hG

open Classical in
/-- selectability probability for a fixed family -/
noncomputable def selP (x : N → ℝ) (G : Finset (Finset N)) (e : N) : ℝ :=
  ∑ A : Finset N, activeProb x A * (if chi e A G G then 1 else 0)

open Classical in
lemma selP_eq (x : N → ℝ) (G : Finset (Finset N)) (e : N) :
    selP x G e = ∑ A : Finset N, ap x A * (if chi e A G G then 1 else 0) := by
  unfold selP
  simp_rw [activeProb_eq_ap]

open Classical in
lemma harris_sel (x : N → ℝ) (hx : ∀ e, 0 ≤ x e ∧ x e ≤ 1) (G₁ G₂ : Finset (Finset N)) (e : N) :
    selP x G₁ e * selP x G₂ e ≤ selP x (G₁ ∩ G₂) e := by
  have key := harris_general (ap x) (fun A => ap_nonneg x hx A)
    (fun A B => (ap_mul x A B).le)
    (fun A => if chi e A G₁ G₁ then (1 : ℝ) else 0)
    (fun A => if chi e A G₂ G₂ then (1 : ℝ) else 0)
    (fun A => by dsimp only; split_ifs <;> norm_num)
    (fun A => by dsimp only; split_ifs <;> norm_num)
    (fun A B hAB => by
      dsimp only
      by_cases hB : chi e B G₁ G₁
      · rw [if_pos hB, if_pos (chi_anti hAB hB)]
      · rw [if_neg hB]; split_ifs <;> norm_num)
    (fun A B hAB => by
      dsimp only
      by_cases hB : chi e B G₂ G₂
      · rw [if_pos hB, if_pos (chi_anti hAB hB)]
      · rw [if_neg hB]; split_ifs <;> norm_num)
  rw [ap_sum, one_mul] at key
  rw [selP_eq, selP_eq, selP_eq]
  refine key.trans ?_
  apply Finset.sum_le_sum
  intro A _
  have hA := ap_nonneg x hx A
  by_cases h1 : chi e A G₁ G₁
  · by_cases h2 : chi e A G₂ G₂
    · rw [if_pos h1, if_pos h2, if_pos (chi_inter h1 h2)]; simp
    · rw [if_pos h1, if_neg h2]; split_ifs <;> simp [hA]
  · rw [if_neg h1]; split_ifs <;> simp [hA]


end MaxA3bCombine

open OnlineCRS.Combine

/-- **FKG (Harris) inequality for the active set `R(x)`.**
Feldman, Svensson, Zenklusen, *Online Contention Resolution Schemes*, arXiv:1508.00142v2, proof of Lemma 2.11, p. 16 (unnumbered): "Hence, if we let `R` be a random set distributed
like `R(x)`, then, by the FKG inequality: …"

For `x ∈ [0,1]^N` and down-closed families `𝒜, ℬ` of subsets of `N`,
`Pr[R(x) ∈ 𝒜] · Pr[R(x) ∈ ℬ] ≤ Pr[R(x) ∈ 𝒜 ∩ ℬ]`: decreasing events of the independent random
set `R(x)` are positively correlated.

**Formalization Note.** `Pr[R(x) ∈ 𝒜] = ∑_{A ∈ 𝒜} activeProb x A`. The paper invokes "the FKG
inequality" for the decreasing events `{χ_e(R, ·, ·)}`; this is that inequality for the law of
`R(x)`. -/
theorem solution {N : Type*} [Fintype N] [DecidableEq N] {x : N → ℝ}
    (hx : x ∈ Set.Icc (0 : N → ℝ) 1) {𝒜 ℬ : Finset (Finset N)}
    (h𝒜 : DownClosed 𝒜) (hℬ : DownClosed ℬ) :
    (∑ A ∈ 𝒜, activeProb x A) * (∑ A ∈ ℬ, activeProb x A) ≤ ∑ A ∈ 𝒜 ∩ ℬ, activeProb x A := by
  classical
  have hcoord : ∀ e, 0 ≤ x e ∧ x e ≤ 1 := fun e => ⟨hx.1 e, hx.2 e⟩
  have key := MaxA3bCombine.harris_general (MaxA3bCombine.ap x)
    (fun A => MaxA3bCombine.ap_nonneg x hcoord A)
    (fun A B => (MaxA3bCombine.ap_mul x A B).le)
    (fun A => if A ∈ 𝒜 then (1 : ℝ) else 0)
    (fun A => if A ∈ ℬ then (1 : ℝ) else 0)
    (fun A => by dsimp only; split_ifs <;> norm_num)
    (fun A => by dsimp only; split_ifs <;> norm_num)
    (fun A B hAB => by
      dsimp only
      by_cases hB : B ∈ 𝒜
      · rw [if_pos hB, if_pos (h𝒜 B hB A hAB)]
      · rw [if_neg hB]; split_ifs <;> norm_num)
    (fun A B hAB => by
      dsimp only
      by_cases hB : B ∈ ℬ
      · rw [if_pos hB, if_pos (hℬ B hB A hAB)]
      · rw [if_neg hB]; split_ifs <;> norm_num)
  have hind : ∀ A : Finset N,
      (if A ∈ 𝒜 then (1 : ℝ) else 0) * (if A ∈ ℬ then (1 : ℝ) else 0) =
        if A ∈ 𝒜 ∩ ℬ then (1 : ℝ) else 0 := by
    intro A
    by_cases hA : A ∈ 𝒜 <;> by_cases hB : A ∈ ℬ <;> simp [hA, hB]
  simp_rw [hind] at key
  rw [MaxA3bCombine.ap_sum, one_mul] at key
  simpa only [ ← MaxA3bCombine.activeProb_eq_ap,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_mem, Finset.univ_inter] using key

