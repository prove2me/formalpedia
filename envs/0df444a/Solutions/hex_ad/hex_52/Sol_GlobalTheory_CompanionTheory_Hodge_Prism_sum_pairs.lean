-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Hodge.Prism.sum_pairs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T08:21:09.515965+00:00
-- url     : https://prove2.me/submissions/380e4d5f-8e6d-48ac-aaf4-1cb8aa18115c

import Mathlib
import Definitions.hex_7e.hex_2c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_HodgeWedgeFields_H1CommutesBaseChange
import Definitions.hex_01.hex_62.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HtpyStOfCxSt
import Theorems.hex_4c.hex_b0.Thm_GlobalTheory_CechDR_SemiHom_coe_mOm
import Theorems.hex_db.hex_dd.Thm_GlobalTheory_sectionsOn_equivOfSMul_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CechDR.SemiHom.coe_mOm
attribute [local simp] GlobalTheory.sectionsOn.equivOfSMul_apply



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge
open Simplicial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hodge GlobalTheory.CompanionTheory.Hodge.Prism
namespace GlobalTheory.CompanionTheory.Hodge.Prism
theorem _root_.solution {M : Type} [AddCommGroup M] (n : ℕ) (T : Fin (n + 3) → Fin (n + 2) → M)
    (S : Fin (n + 2) → Fin (n + 1) → M)
    (h1 : ∀ i j, i ≤ j.castSucc → T i.castSucc j.succ = - S i j)
    (h2 : ∀ i j, j.castSucc < i → T i.succ j.castSucc = - S i j) :
    ∑ i, ∑ j, S i j + ∑ j, ∑ i, T i j = ∑ j : Fin (n + 2), (T j.castSucc j + T j.succ j) := by
  have key : ∑ j, ∑ i, T i j = ∑ p ∈ (Finset.univ : Finset (Fin (n + 3) × Fin (n + 2))).filter
        (fun p ↦ p.1 ≠ p.2.castSucc ∧ p.1 ≠ p.2.succ), T p.1 p.2 +
      ∑ j : Fin (n + 2), (T j.castSucc j + T j.succ j) := by
    rw [Finset.sum_filter, Fintype.sum_prod_type_right, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hne : j.castSucc ≠ j.succ := by simp [Fin.ext_iff]
    have e : ∀ i, T i j = (if i ≠ j.castSucc ∧ i ≠ j.succ then T i j else 0) +
        ((if i = j.castSucc then T i j else 0) + (if i = j.succ then T i j else 0)) := by
      intro i
      by_cases a : i = j.castSucc
      · subst a; simp [hne]
      · by_cases b : i = j.succ
        · subst b; simp [a]
        · simp [a, b]
    conv_lhs => rw [Finset.sum_congr rfl fun i _ ↦ e i]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    simp
  have key2 : ∑ p ∈ (Finset.univ : Finset (Fin (n + 3) × Fin (n + 2))).filter
        (fun p ↦ p.1 ≠ p.2.castSucc ∧ p.1 ≠ p.2.succ), T p.1 p.2 = - ∑ i, ∑ j, S i j := by
    rw [← Finset.sum_product', ← Finset.sum_neg_distrib]
    symm
    refine Finset.sum_bij
      (fun (p : Fin (n + 2) × Fin (n + 1)) _ ↦
        if p.1 ≤ p.2.castSucc then ((p.1.castSucc, p.2.succ) : Fin (n + 3) × Fin (n + 2))
        else (p.1.succ, p.2.castSucc)) ?_ ?_ ?_ ?_
    · rintro ⟨i, j⟩ -
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs with h <;> simp [Fin.ext_iff, Fin.le_def, Fin.lt_def] at h ⊢ <;> omega
    · rintro ⟨i, j⟩ - ⟨i', j'⟩ - h
      simp only at h
      split_ifs at h with h₁ h₂ h₂ <;>
        simp [Prod.ext_iff, Fin.ext_iff, Fin.le_def] at h h₁ h₂ ⊢ <;> omega
    · rintro ⟨i, j⟩ hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff, ne_eq, Fin.val_castSucc, Fin.val_succ] at hp
      rcases lt_or_gt_of_ne hp.1 with h | h
      · refine ⟨(⟨i, by omega⟩, ⟨j - 1, by omega⟩), Finset.mem_univ _, ?_⟩
        simp only
        rw [if_pos (by simp [Fin.le_def]; omega)]
        simp [Prod.ext_iff, Fin.ext_iff]; omega
      · refine ⟨(⟨i - 1, by omega⟩, ⟨j, by omega⟩), Finset.mem_univ _, ?_⟩
        simp only
        rw [if_neg (by simp [Fin.le_def]; omega)]
        simp [Prod.ext_iff, Fin.ext_iff]; omega
    · rintro ⟨i, j⟩ -
      simp only
      split_ifs with h
      · simp [h1 i j h]
      · simp [h2 i j (not_le.1 h)]
  rw [key, key2]; abel
end GlobalTheory.CompanionTheory.Hodge.Prism
