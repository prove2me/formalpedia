-- Prove2me | solution 1 for XYSort.gaps
-- status  : ACCEPTED   (prove)
-- author  : @orz
-- created : 2026-12-15T19:40:01.514909+00:00
-- url     : https://prove2.me/submissions/fdb2a3d4-1103-4b19-bddf-d87af5b9311e

import Definitions.hex_de.hex_53.Def_XYGaps
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace XYSort
open Finset
variable {m : ℕ}

private lemma gap_cover (d : Fin m → ℝ) (k : ℕ) (S : Finset (Fin m)) (w : ℝ)
    (hw : 0 ≤ w) (hd : ∀ i ∈ S, ∀ j ∈ S, d i - d j ≤ w) :
    ∃ R : Finset (Fin m), R ⊆ S ∧ R.card ≤ 2^k ∧
      ∀ i ∈ S, ∃ j ∈ R, 0 ≤ d i - d j ∧ d i - d j ≤ w / 2^k := by
  induction k generalizing S w with
  | zero =>
    by_cases h : S.Nonempty
    · obtain ⟨j,hj,hmin⟩ := S.exists_min_image d h
      refine ⟨{j}, singleton_subset_iff.mpr hj, by simp, ?_⟩
      exact fun i hi => ⟨j, mem_singleton_self _, sub_nonneg.mpr (hmin i hi), by simpa using hd i hi j hj⟩
    · exact ⟨∅, empty_subset _, by simp, fun i hi => (h ⟨i,hi⟩).elim⟩
  | succ k ih =>
    by_cases h : S.Nonempty
    · obtain ⟨l,hl,hmin⟩ := S.exists_min_image d h
      obtain ⟨u,hu,hmax⟩ := S.exists_max_image d h
      let L := S.filter fun i => d i + d i ≤ d l + d u
      let U := S.filter fun i => ¬ d i + d i ≤ d l + d u
      have width := hd u hu l hl
      have lw : ∀ i ∈ L, ∀ j ∈ L, d i - d j ≤ w/2 := by
        intro i hi j hj
        linarith only [(mem_filter.mp hi).2, hmin j (mem_filter.mp hj).1, width]
      have uw : ∀ i ∈ U, ∀ j ∈ U, d i - d j ≤ w/2 := by
        intro i hi j hj
        linarith only [(mem_filter.mp hj).2, hmax i (mem_filter.mp hi).1, width]
      obtain ⟨P,hP,hPc,hPl⟩ := ih L (w/2) (by positivity) lw
      obtain ⟨Q,hQ,hQc,hQu⟩ := ih U (w/2) (by positivity) uw
      refine ⟨P ∪ Q, union_subset (hP.trans (filter_subset _ _)) (hQ.trans (filter_subset _ _)), ?_, ?_⟩
      · have := card_union_le P Q
        rw [pow_succ]
        omega
      · intro i hi
        rw [pow_succ', ← div_div]
        by_cases hli : d i + d i ≤ d l + d u
        · obtain ⟨j,hj,hb⟩ := hPl i (mem_filter.mpr ⟨hi,hli⟩)
          exact ⟨j,mem_union_left _ hj,hb⟩
        · obtain ⟨j,hj,hb⟩ := hQu i (mem_filter.mpr ⟨hi,hli⟩)
          exact ⟨j,mem_union_right _ hj,hb⟩
    · exact ⟨∅, empty_subset _, by simp, fun i hi => (h ⟨i,hi⟩).elim⟩

private lemma gap_rounds (k a : ℕ) (ha : 0 < a) (d : Fin m → ℝ) (w : ℝ)
    (hw : 0 ≤ w) (hd : ∀ i j, d i - d j ≤ w) :
    ∃ rep : ℕ → Fin m → Fin m,
      (∀ t < a, (univ.image (rep t)).card ≤ min m (2^k)) ∧
      ∀ i, 0 ≤ residual d rep a i ∧ residual d rep a i ≤ w / (2^k)^a := by
  induction a generalizing d w with
  | zero => omega
  | succ a ih =>
    obtain ⟨R,_,hR,hcov⟩ := gap_cover d k univ w hw (fun i _ j _ => hd i j)
    choose f hf using fun i => hcov i (mem_univ _)
    have fc : (univ.image f).card ≤ min m (2^k) := by
      refine le_min (by simpa using (card_le_univ (univ.image f))) (le_trans (card_le_card ?_) hR)
      intro j hj
      obtain ⟨i,_,rfl⟩ := mem_image.mp hj
      exact (hf i).1
    by_cases hz : a = 0
    · subst a
      refine ⟨fun _ => f, fun _ _ => fc, fun i => ?_⟩
      simpa [residual] using (hf i).2
    let e := fun i => d i - d (f i)
    have he : ∀ i j, e i - e j ≤ w/2^k := by
      intro i j
      exact (sub_le_self _ (hf j).2.1).trans (hf i).2.2
    obtain ⟨g,hg,he'⟩ := ih (by omega) e (w/2^k) (by positivity) he
    let rep : ℕ → Fin m → Fin m := fun t => Nat.casesOn t f g
    have hs (t : ℕ) : residual d rep (t+1) = residual e g t := by
      induction t with
      | zero => rfl
      | succ t ht =>
        rw [residual, ht]
        rfl
    refine ⟨rep, ?_, fun i => ?_⟩
    · rintro (_|t) ht
      · exact fc
      · exact hg t (Nat.lt_of_succ_lt_succ ht)
    · rw [hs, pow_succ', ← div_div]
      exact he' i

private lemma residual_sum (d : Fin m → ℝ) (rep : ℕ → Fin m → Fin m) (i : Fin m) (a : ℕ) :
    d i - ∑ t ∈ range a, residual d rep t (rep t i) = residual d rep a i := by
  induction a with
  | zero => simp [residual]
  | succ a ih => rw [sum_range_succ, ← sub_sub, ih, residual]

theorem _root_.solution {m n k a : ℕ} (hn : 0 < n) (ha : 0 < a) (hk : n^5 ≤ (2^k)^a)
    (μ : ℝ) (hμ : 0 < μ) (d : Fin m → ℝ) (hd : ∀ i, μ ≤ d i ∧ d i < 2 * μ) :
    ∃ rep : ℕ → Fin m → Fin m,
      (∀ t < a, (Finset.univ.image (rep t)).card ≤ min m (2^k)) ∧
      ∀ i, 0 ≤ d i - ∑ t ∈ Finset.range a, residual d rep t (rep t i) ∧
        d i - ∑ t ∈ Finset.range a, residual d rep t (rep t i) ≤ μ / (n : ℝ)^5 := by
  obtain ⟨rep, hc, hr⟩ := gap_rounds k a ha d μ hμ.le (fun i j => by
    linarith only [(hd i).2,(hd j).1])
  refine ⟨rep,hc,fun i => ?_⟩
  rw [residual_sum]
  refine ⟨(hr i).1, (hr i).2.trans (div_le_div_of_nonneg_left hμ.le (by positivity) ?_)⟩
  exact_mod_cast hk

end XYSort
