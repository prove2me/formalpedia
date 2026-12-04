-- Prove2me | solution 1 for TemporalVoter.Supplement.main_theorem_2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @holgerdell
-- created : 2026-12-04T10:14:58.34366+00:00
-- url     : https://prove2.me/submissions/357a5f7b-ba35-4074-9b61-316ac52e1fce
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.Order.Interval.Finset.Nat
import Theorems.hex_28.hex_77.Thm_TemporalVoter_Supplement_theorem_1_4

open scoped Classical ENNReal
open TemporalVoter TemporalVoter.Supplement

private theorem cut_le_vol {V : Type} [Fintype V] (T : TemporalGraph V) (t : ℕ)
    (S : Finset V) : T.cut t S ≤ T.vol S := by
  have hsub : ((S ×ˢ Sᶜ).filter (fun p => (T.G t).Adj p.1 p.2)) ⊆
      ((S ×ˢ Finset.univ).filter (fun p => (T.G t).Adj p.1 p.2)) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hp ⊢
    exact ⟨hp.1.1, hp.2⟩
  have heq : ((S ×ˢ Finset.univ).filter (fun p => (T.G t).Adj p.1 p.2)).card =
      ∑ v ∈ S, T.d v := by
    rw [Finset.card_filter, Finset.sum_product' S Finset.univ
      (fun v w => if (T.G t).Adj v w then (1 : ℕ) else 0)]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.card_filter, ← SimpleGraph.neighborFinset_eq_filter,
      SimpleGraph.card_neighborFinset_eq_degree, T.degree_eq]
  unfold TemporalGraph.cut SpectralSparsify.Decomp.cutEdges TemporalGraph.vol
  rw [← Nat.cast_sum]
  exact_mod_cast (Finset.card_le_card hsub).trans_eq heq

private theorem interval_bounds {V : Type} [Fintype V] (T : TemporalGraph V) (a b : ℕ) :
    0 ≤ intervalCond T a b ∧ intervalCond T a b ≤ 1 := by
  have hset (S : Finset V) : 0 ≤ intervalCondSet T a b S ∧ intervalCondSet T a b S ≤ 1 := by
    have hv : 0 ≤ T.vol S := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have hb (t : ℕ) : 0 ≤ condAt T t S ∧ condAt T t S ≤ 1 := by
      refine ⟨div_nonneg (Nat.cast_nonneg _) hv, ?_⟩
      by_cases h0 : T.vol S = 0
      · simp [condAt, h0]
      · exact (div_le_one (lt_of_le_of_ne hv (Ne.symm h0))).2 (cut_le_vol T t S)
    exact ⟨Real.iSup_nonneg (fun t => (hb t).1), Real.iSup_le (fun t => (hb t).2) zero_le_one⟩
  unfold intervalCond
  refine ⟨Real.iInf_nonneg (fun S => (hset S.1).1), ?_⟩
  rcases isEmpty_or_nonempty {S : Finset V // 0 < T.vol S ∧ T.vol S ≤ T.m} with h | hne
  · rw [Real.iInf_of_isEmpty]
    exact zero_le_one
  · obtain ⟨S⟩ := hne
    exact (ciInf_le ⟨0, by rintro _ ⟨A, rfl⟩; exact (hset A.1).1⟩ S).trans (hset S.1).2

private theorem conductance_ge_of_average {V : Type} [Fintype V] (T : TemporalGraph V)
    {L : ℕ} (hL : 0 < L) {p : ℝ} (havg : windowAvgCond T L p)
    [Nonempty {S : Finset V // 0 < T.vol S ∧ T.vol S ≤ T.m}] :
    p / L ≤ temporalConductance T := by
  have hw : p ≤ windowCond T L := by
    apply le_ciInf
    intro a
    apply le_ciInf
    intro S
    have hb : ∀ t : Finset.Icc a (a + L - 1), condAt T t S ≤ 1 := by
      intro t
      exact (div_le_one S.2.1).2 (cut_le_vol T t S)
    have hs (t) (ht : t ∈ Finset.Ico a (a + L)) :
        condAt T t S ≤ intervalCondSet T a (a + L - 1) S := by
      obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp ht
      exact le_ciSup ⟨1, Set.forall_mem_range.mpr hb⟩ ⟨t, Finset.mem_Icc.mpr ⟨hl, by omega⟩⟩
    have hsum : (∑ t ∈ Finset.Ico a (a + L), condAt T t S) ≤
        (L : ℝ) * intervalCondSet T a (a + L - 1) S := by
      calc
        _ ≤ ∑ _t ∈ Finset.Ico a (a + L), intervalCondSet T a (a + L - 1) S :=
          Finset.sum_le_sum hs
        _ = _ := by simp [Nat.card_Ico, nsmul_eq_mul]
    have hLr : 0 < (L : ℝ) := by exact_mod_cast hL
    have hpL : p ≤ (∑ t ∈ Finset.Ico a (a + L), condAt T t S) / L := by
      simpa only [one_div_mul_eq_div] using havg a S S.2.1 S.2.2
    have hsL := (le_div_iff₀ hLr).mp hpL
    exact (le_of_mul_le_mul_right (hsL.trans (by simpa [mul_comm] using hsum)) hLr)
  have hwindow (D : ℕ) : windowCond T D ≤ 1 :=
    (ciInf_le ⟨0, Set.forall_mem_range.mpr fun a => (interval_bounds T a _).1⟩ 0).trans
      (interval_bounds T 0 _).2
  have hr : ∀ D : ℕ, windowCond T (D + 1) / ((D + 1 : ℕ) : ℝ) ≤ 1 := by
    intro D
    have hD : (1 : ℝ) ≤ ((D + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos D
    exact (div_le_one (by linarith)).2 ((hwindow (D + 1)).trans hD)
  have hsup := le_ciSup ⟨1, Set.forall_mem_range.mpr hr⟩ (L - 1)
  rw [Nat.sub_add_cancel hL] at hsup
  exact (div_le_div_of_nonneg_right hw (by positivity)).trans hsup

theorem solution : ∃ c : ℝ, 0 < c ∧
    ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∃ T : TemporalGraph (Fin n),
      (∀ v, T.d v = 3) ∧ 0 < temporalConductance T ∧
      ∃ σ₀ : Fin n → Fin 2, (1 / 2 : ℝ≥0∞) ≤ voterLaw T 2 σ₀
        {ω | ∀ t : ℕ, (t : ℝ) ≤ c * n / temporalConductance T → ¬ IsConsensus (ω t)} := by
  obtain ⟨c, hc, h⟩ := theorem_1_4
  obtain ⟨p, L, ⟨C₁, C₂, hC₁, _, N₁, hp⟩, ⟨D₁, D₂, hD₁, _, N₂, hL⟩, hw⟩ :=
    h 3 (by decide)
  refine ⟨c / 3, by positivity, ?_⟩
  intro N
  obtain ⟨n, hn, T, hreg, havg, σ₀, hsurvive⟩ := hw (max N (max 2 (max N₁ N₂)))
  have hN : N ≤ n := by omega
  have hn₂ : 2 ≤ n := by omega
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn₂
  have hpn : 0 < p n := (div_pos hC₁ (by linarith)).trans_le (hp n (by omega)).1
  have hLn : 0 < L n := by
    have hreal : 0 < (L n : ℝ) := (mul_pos hD₁ (by linarith)).trans_le (hL n (by omega)).1
    exact_mod_cast hreal
  let v : Fin n := ⟨0, by omega⟩
  have hvol : T.vol {v} = 3 := by simp [TemporalGraph.vol, hreg]
  have hm : T.m = 3 * n / 2 := by
    simp [TemporalGraph.m, hreg, nsmul_eq_mul, mul_comm]
  have hcuts : Nonempty {S : Finset (Fin n) // 0 < T.vol S ∧ T.vol S ≤ T.m} :=
    ⟨⟨{v}, by rw [hvol, hm]; constructor <;> linarith⟩⟩
  have hbound := @conductance_ge_of_average _ _ T _ hLn _ havg hcuts
  have hΦ : 0 < temporalConductance T := (div_pos hpn (by exact_mod_cast hLn)).trans_le hbound
  refine ⟨n, hN, T, hreg, hΦ, σ₀, hsurvive.trans (MeasureTheory.measure_mono ?_)⟩
  intro ω hω t ht
  apply hω t
  refine ht.trans ?_
  calc
    (c / 3) * n / temporalConductance T ≤ (c / 3) * n / (p n / L n) :=
      div_le_div_of_nonneg_left (by positivity) (div_pos hpn (by exact_mod_cast hLn)) hbound
    _ = c * n * L n / (3 * p n) := by field_simp
