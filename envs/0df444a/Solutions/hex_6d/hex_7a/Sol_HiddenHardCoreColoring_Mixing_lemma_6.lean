-- Prove2me | solution 1 for HiddenHardCoreColoring.Mixing.lemma_6
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:53:08.422017+00:00
-- url     : https://prove2.me/submissions/82ed50e4-ae6a-4075-b333-161c4bc903a7

import Mathlib
import Definitions.hex_50.hex_9f.Def_HiddenHardCoreColoring_Mixing_Coloring

open Finset Matrix HiddenHardCoreColoring.Mixing

section

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {q : ℕ} (v : V)

private lemma heatBath_row (σ : Col G q) :
    ∑ τ : Col G q, Pv G q v σ τ = 1 := by
  have hcard : (univ.filter fun τ : Col G q => ∀ w, w ≠ v → τ.1 w = σ.1 w).card =
      (avail G σ.1 v).card := by
    refine Finset.card_bij (fun τ _ => τ.1 v) ?_ ?_ ?_
    · intro τ hτ
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      intro u hu
      rw [← (mem_filter.mp hτ).2 u hu.ne.symm]
      exact τ.2 u v hu.symm
    · intro τ hτ ρ hρ he
      apply Subtype.ext
      funext w
      by_cases hw : w = v
      · exact hw ▸ he
      · exact ((mem_filter.mp hτ).2 w hw).trans ((mem_filter.mp hρ).2 w hw).symm
    · intro c hc
      have ha := (mem_filter.mp hc).2
      have hp : MarkovMixing.IsProperColoring G (Function.update σ.1 v c) := by
        intro x y hxy
        by_cases hx : x = v
        · subst x
          rw [Function.update_self, Function.update_of_ne hxy.ne.symm]
          exact (ha y hxy).symm
        by_cases hy : y = v
        · subst y
          rw [Function.update_of_ne hx, Function.update_self]
          exact ha x hxy.symm
        rw [Function.update_of_ne hx, Function.update_of_ne hy]
        exact σ.2 x y hxy
      refine ⟨⟨Function.update σ.1 v c, hp⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
      · intro w hw
        exact Function.update_of_ne hw _ _
      · exact Function.update_self _ _ _
  have hpos : 0 < (avail G σ.1 v).card := by
    exact Finset.card_pos.mpr ⟨σ.1 v, mem_filter.mpr
      ⟨mem_univ _, fun u hu => σ.2 u v hu.symm⟩⟩
  unfold Pv
  rw [← Finset.sum_filter, Finset.sum_const, hcard, nsmul_eq_mul, pv, one_div,
    mul_inv_cancel₀ (by exact_mod_cast hpos.ne')]

private lemma sum_starOff (σ τ : Col G q) (hne : τ ≠ σ) :
    ∑ c : Fin q, starOff G q v c σ τ = 2 * Pv G q v σ τ := by
  by_cases hagree : ∀ w, w ≠ v → τ.1 w = σ.1 w
  · have hdiff : σ.1 v ≠ τ.1 v := by
      intro he
      apply hne
      apply Subtype.ext
      funext w
      by_cases hw : w = v
      · exact hw ▸ he.symm
      · exact hagree w hw
    have hcolors : (univ.filter fun c => τ ≠ σ ∧ (∀ w, w ≠ v → τ.1 w = σ.1 w) ∧
        (σ.1 v = c ∨ τ.1 v = c)) = {σ.1 v, τ.1 v} := by
      ext c
      rw [mem_filter, mem_insert, mem_singleton]
      exact ⟨fun h => h.2.2.2.imp Eq.symm Eq.symm,
        fun h => ⟨mem_univ _, hne, hagree, h.imp Eq.symm Eq.symm⟩⟩
    unfold starOff Pv
    rw [if_pos hagree, ← Finset.sum_filter, hcolors, Finset.sum_insert (by simpa using hdiff),
      Finset.sum_singleton, two_mul]
  · simp [starOff, Pv, hagree]

end

theorem solution {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (Δ q : ℕ) (hdeg : ∀ v, G.degree v ≤ Δ) (hq : Δ + 3 ≤ q) :
    (∀ v : V, ∑ c : Fin q, Qvc G q v c = (2 : ℝ) • Qv G q v) ∧
      ∑ c : Fin q, Lc G q c = (2 : ℝ) • Lap G q := by
  have local_sum (v : V) : ∑ c : Fin q, Qvc G q v c = (2 : ℝ) • Qv G q v := by
    ext σ τ
    rw [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases h : τ = σ
    · subst τ
      have hd : 1 - Pv G q v σ σ = ∑ ρ ∈ univ.erase σ, Pv G q v σ ρ := by
        rw [Finset.sum_erase_eq_sub (mem_univ σ), heatBath_row G v σ]
      simp only [Qvc, Qv, Matrix.sub_apply, Matrix.one_apply_eq, Pvc, if_true,
        sub_sub_cancel, hd]
      rw [Finset.sum_comm, Finset.mul_sum]
      exact Finset.sum_congr rfl fun ρ hρ => sum_starOff G v σ ρ (mem_erase.mp hρ).1
    · simp only [Qvc, Qv, Matrix.sub_apply, Matrix.one_apply_ne' h, Pvc, if_neg h,
        zero_sub, Finset.sum_neg_distrib, sum_starOff G v σ τ h, mul_neg]
  refine ⟨local_sum, ?_⟩
  unfold Lc Lap
  rw [Finset.sum_comm, Finset.smul_sum]
  exact Finset.sum_congr rfl fun v _ => local_sum v
