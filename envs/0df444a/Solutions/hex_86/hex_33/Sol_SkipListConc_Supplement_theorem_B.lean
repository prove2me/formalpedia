-- Prove2me | solution 1 for SkipListConc.Supplement.theorem_B
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T05:31:36.04258+00:00
-- url     : https://prove2.me/submissions/ebd2ec68-ad5a-4a6c-99d1-e50110d90aac

import Mathlib
import Definitions.hex_73.hex_d5.Def_SkipListConc_IsPromotionNoise
import Definitions.hex_5d.hex_8a.Def_SkipListConc_totalCost
import Definitions.hex_71.hex_b8.Def_SkipListConc_entropy
import Definitions.hex_2b.hex_15.Def_SkipListConc_Supplement_benchSum
import Theorems.hex_6b.hex_85.Thm_SkipListConc_theorem_C

section
open MeasureTheory ProbabilityTheory

namespace SkipListConc.Dev.SB

lemma sum_regroup {α β : Type*} [DecidableEq α] [AddCommMonoid β] (G : α → ℕ → β) :
    ∀ (σ : List α) (S : Finset α), σ.toFinset ⊆ S →
      ∑ t ∈ Finset.range σ.length, (σ[t]?).elim 0 (fun x => G x ((σ.take t).count x)) =
        ∑ x ∈ S, ∑ j ∈ Finset.range (σ.count x), G x j := by
  intro σ
  induction σ using List.reverseRecOn with
  | nil => intro S _; simp
  | append_singleton l a ih =>
    intro S hS
    have hl : l.toFinset ⊆ S := fun x hx => hS (by simp [hx])
    have haS : a ∈ S := hS (by simp)
    rw [List.length_append, List.length_singleton, Finset.sum_range_succ]
    have h1 : ∑ t ∈ Finset.range l.length,
        ((l ++ [a])[t]?).elim 0 (fun x => G x (((l ++ [a]).take t).count x)) =
        ∑ t ∈ Finset.range l.length, (l[t]?).elim 0 (fun x => G x ((l.take t).count x)) := by
      apply Finset.sum_congr rfl
      intro t ht
      rw [Finset.mem_range] at ht
      rw [List.getElem?_append_left ht, List.take_append_of_le_length ht.le]
    rw [h1, ih S hl]
    have h2 : ((l ++ [a])[l.length]?).elim 0
        (fun x => G x (((l ++ [a]).take l.length).count x)) = G a (l.count a) := by
      simp
    rw [h2]
    have h3 : ∀ x, ∑ j ∈ Finset.range ((l ++ [a]).count x), G x j =
        ∑ j ∈ Finset.range (l.count x), G x j + if x = a then G a (l.count a) else 0 := by
      intro x
      rw [List.count_append]
      by_cases hx : x = a
      · subst hx; simp [Finset.sum_range_succ]
      · have : [a].count x = 0 := by simp [List.count_singleton, Ne.symm hx]
        simp [this, hx]
    rw [Finset.sum_congr rfl (fun x _ => h3 x), Finset.sum_add_distrib]
    simp [haS]


lemma sum_log_succ (n : ℕ) :
    ∑ j ∈ Finset.range n, Real.log ((j : ℝ) + 1) = Real.log (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.factorial_succ, Nat.cast_mul,
      Real.log_mul (by positivity) (by positivity)]
    push_cast; ring

/-- `S = ∑_t log((t+1)/(oc_t+1)) = log F! - ∑_x log f_x!`. -/
lemma S_eq {α : Type} [DecidableEq α] (σ : List α) :
    ∑ t : Fin σ.length, Real.log (((t : ℕ) + 1 : ℝ) / ((SkipListConc.opCount σ (σ.get t) t : ℝ) + 1)) =
      Real.log (σ.length.factorial : ℝ) -
        ∑ x ∈ σ.toFinset, Real.log ((σ.count x).factorial : ℝ) := by
  have h1 : ∀ t : Fin σ.length,
      Real.log (((t : ℕ) + 1 : ℝ) / ((SkipListConc.opCount σ (σ.get t) t : ℝ) + 1)) =
        Real.log (((t : ℕ) : ℝ) + 1) -
          Real.log ((SkipListConc.opCount σ (σ.get t) t : ℝ) + 1) := by
    intro t
    exact Real.log_div (by positivity) (by positivity)
  simp_rw [h1]
  rw [Finset.sum_sub_distrib]
  congr 1
  · rw [Fin.sum_univ_eq_sum_range (fun t => Real.log ((t : ℝ) + 1)) σ.length, sum_log_succ]
  · have := sum_regroup (fun (x : α) (j : ℕ) => Real.log ((j : ℝ) + 1)) σ
      σ.toFinset subset_rfl
    rw [Finset.sum_congr rfl (fun x _ => sum_log_succ (σ.count x))] at this
    rw [← this, ← Fin.sum_univ_eq_sum_range
      (fun t => (σ[t]?).elim 0 (fun x => (fun (x : α) (j : ℕ) => Real.log ((j : ℝ) + 1)) x
        ((σ.take t).count x))) σ.length]
    apply Finset.sum_congr rfl
    intro t _
    simp [SkipListConc.opCount]

lemma S_nonneg {α : Type} [DecidableEq α] (σ : List α) :
    0 ≤ ∑ t : Fin σ.length, Real.log (((t : ℕ) + 1 : ℝ) / ((SkipListConc.opCount σ (σ.get t) t : ℝ) + 1)) := by
  apply Finset.sum_nonneg
  intro t _
  apply Real.log_nonneg
  rw [le_div_iff₀ (by positivity)]
  have : SkipListConc.opCount σ (σ.get t) t ≤ t := by
    unfold SkipListConc.opCount
    calc _ ≤ (σ.take t).length := List.count_le_length
      _ ≤ t := by simp
  have : (SkipListConc.opCount σ (σ.get t) t : ℝ) ≤ t := by exact_mod_cast this
  linarith

/-- `S ≥ T - F` where `T = ∑ f log (F/f)` (natural logs). -/
lemma S_ge {α : Type} [DecidableEq α] (σ : List α) :
    ∑ x ∈ σ.toFinset, (σ.count x : ℝ) * Real.log ((σ.length : ℝ) / (σ.count x : ℝ)) - σ.length ≤
      ∑ t : Fin σ.length, Real.log (((t : ℕ) + 1 : ℝ) / ((SkipListConc.opCount σ (σ.get t) t : ℝ) + 1)) := by
  rw [S_eq]
  have hF : (σ.length : ℝ) * Real.log σ.length - σ.length ≤ Real.log (σ.length.factorial : ℝ) := by
    by_cases h0 : σ.length = 0
    · simp [h0]
    have hFr : (0 : ℝ) < σ.length := by exact_mod_cast Nat.pos_of_ne_zero h0
    have := Real.pow_div_factorial_le_exp (σ.length : ℝ) hFr.le σ.length
    have hf : (0 : ℝ) < σ.length.factorial := by exact_mod_cast Nat.factorial_pos _
    have h2 := Real.log_le_log (by positivity) this
    rw [Real.log_div (by positivity) hf.ne', Real.log_exp, Real.log_pow] at h2
    linarith
  have hf : ∀ x ∈ σ.toFinset, Real.log ((σ.count x).factorial : ℝ) ≤
      (σ.count x : ℝ) * Real.log (σ.count x : ℝ) := by
    intro x _
    have h1 : ((σ.count x).factorial : ℝ) ≤ ((σ.count x : ℝ)) ^ (σ.count x) := by
      exact_mod_cast Nat.factorial_le_pow _
    have hpos : (0 : ℝ) < (σ.count x).factorial := by exact_mod_cast Nat.factorial_pos _
    have := Real.log_le_log hpos h1
    rwa [Real.log_pow] at this
  have hsum := Finset.sum_le_sum hf
  have hT : ∑ x ∈ σ.toFinset, (σ.count x : ℝ) * Real.log ((σ.length : ℝ) / (σ.count x : ℝ)) =
      (σ.length : ℝ) * Real.log σ.length -
        ∑ x ∈ σ.toFinset, (σ.count x : ℝ) * Real.log (σ.count x : ℝ) := by
    have h : ∀ x ∈ σ.toFinset, (σ.count x : ℝ) * Real.log ((σ.length : ℝ) / (σ.count x : ℝ)) =
        (σ.count x : ℝ) * Real.log σ.length - (σ.count x : ℝ) * Real.log (σ.count x : ℝ) := by
      intro x hx
      have hc : 1 ≤ σ.count x := List.count_pos_iff.mpr (List.mem_toFinset.mp hx)
      have hcr : (0 : ℝ) < σ.count x := by exact_mod_cast hc
      have hle : (σ.count x : ℝ) ≤ σ.length := by exact_mod_cast List.count_le_length
      rw [Real.log_div (by linarith) hcr.ne']; ring
    rw [Finset.sum_congr rfl h, Finset.sum_sub_distrib, ← Finset.sum_mul]
    have := List.sum_toFinset_count_eq_length σ
    have h' : ∑ x ∈ σ.toFinset, (σ.count x : ℝ) = σ.length := by exact_mod_cast this
    rw [h']
  rw [hT]; linarith

lemma ent_bench {α : Type} [LinearOrder α] (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (σ : List α) :
    (σ.length : ℝ) ≤ SkipListConc.Supplement.benchSum p σ ∧
    (σ.length : ℝ) ≤ SkipListConc.entropy p σ ∧
    SkipListConc.entropy p σ ≤ (1 + 1 / Real.log (1 / p)) * SkipListConc.Supplement.benchSum p σ := by
  have hb : 1 < 1 / p := by rw [one_div]; exact (one_lt_inv₀ hp0).mpr hp1
  have hℓ : 0 < Real.log (1 / p) := Real.log_pos hb
  set ℓ := Real.log (1 / p)
  set S := ∑ t : Fin σ.length, Real.log (((t : ℕ) + 1 : ℝ) / ((SkipListConc.opCount σ (σ.get t) t : ℝ) + 1)) with hS
  set T := ∑ x ∈ σ.toFinset, (σ.count x : ℝ) * Real.log ((σ.length : ℝ) / (σ.count x : ℝ)) with hTdef
  have hbench : SkipListConc.Supplement.benchSum p σ = σ.length + S / ℓ := by
    unfold SkipListConc.Supplement.benchSum SkipListConc.Supplement.chargeBench
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    congr 1
    rw [hS, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro t _
    rfl
  have hent : SkipListConc.entropy p σ = σ.length + T / ℓ := by
    unfold SkipListConc.entropy
    congr 1
    rw [hTdef, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro x _
    unfold Real.logb
    ring
  have hS0 : 0 ≤ S := S_nonneg σ
  have hSge : T - σ.length ≤ S := S_ge σ
  have hT0 : 0 ≤ T := by
    apply Finset.sum_nonneg
    intro x hx
    have hc : 1 ≤ σ.count x := List.count_pos_iff.mpr (List.mem_toFinset.mp hx)
    have hcr : (1 : ℝ) ≤ σ.count x := by exact_mod_cast hc
    have hle : (σ.count x : ℝ) ≤ σ.length := by exact_mod_cast List.count_le_length
    apply mul_nonneg (by linarith)
    apply Real.log_nonneg
    rw [le_div_iff₀ (by linarith)]; linarith
  have hF0 : (0 : ℝ) ≤ σ.length := by positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [hbench]; have := div_nonneg hS0 hℓ.le; linarith
  · rw [hent]; have := div_nonneg hT0 hℓ.le; linarith
  · rw [hbench, hent]
    -- T ≤ max 0 (T - F) + F ≤ S + F
    have h1 : T ≤ S + σ.length := by linarith
    have h2 : T / ℓ ≤ (S + σ.length) / ℓ := div_le_div_of_nonneg_right h1 hℓ.le
    have h3 : (S + σ.length) / ℓ = S / ℓ + σ.length / ℓ := add_div _ _ _
    have h4 : (1 + 1 / ℓ) * ((σ.length : ℝ) + S / ℓ) =
        σ.length + S / ℓ + σ.length / ℓ + S / ℓ / ℓ := by ring
    have h5 : 0 ≤ S / ℓ / ℓ := by positivity
    rw [h4]; linarith

end SkipListConc.Dev.SB

namespace SkipListConc.Supplement

theorem chk_theorem_B (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (K : ℕ) (hK : 1 ≤ K) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {α : Type} [LinearOrder α] (σ : List α) {Ω : Type} [MeasurableSpace Ω]
        (P : Measure Ω) (μJ : Measure (ℕ → Fin K)) (ξ : α × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ),
        IsPromotionNoise p K μJ P ξ → ∀ δ : ℝ, 0 < δ → δ < 1 →
          P {ω | C * (benchSum p σ * (1 + Real.log (1 / δ))) < (totalCost p ξ σ ω : ℝ)} ≤
              ENNReal.ofReal δ ∧
            P {ω | C * (entropy p σ * (1 + Real.log (1 / δ))) < (totalCost p ξ σ ω : ℝ)} ≤
              ENNReal.ofReal δ := by
  obtain ⟨C, hC, hCm⟩ := SkipListConc.theorem_C p hp0 hp1 K hK
  have hb : 1 < 1 / p := by rw [one_div]; exact (one_lt_inv₀ hp0).mpr hp1
  have hℓ : 0 < Real.log (1 / p) := Real.log_pos hb
  have hc1 : 1 ≤ 1 + 1 / Real.log (1 / p) := by
    have : 0 < 1 / Real.log (1 / p) := by positivity
    linarith
  refine ⟨C * (1 + 1 / Real.log (1 / p)), by positivity, ?_⟩
  intro α _ σ Ω _ P μJ ξ hξ δ hδ0 hδ1
  have hmain := hCm σ P μJ ξ hξ δ hδ0 hδ1
  have hlam : 0 ≤ Real.log (1 / δ) :=
    Real.log_nonneg (by rw [one_div]; exact (one_le_inv₀ hδ0).mpr hδ1.le)
  obtain ⟨hFA, hFE, hEA⟩ := Dev.SB.ent_bench p hp0 hp1 σ
  have hF0 : (0 : ℝ) ≤ σ.length := by positivity
  constructor
  · refine le_trans (measure_mono ?_) hmain
    intro ω hω
    simp only [Set.mem_setOf_eq] at hω ⊢
    refine lt_of_le_of_lt ?_ hω
    have h1 : entropy p σ + σ.length * Real.log (1 / δ) ≤
        (1 + 1 / Real.log (1 / p)) * (benchSum p σ * (1 + Real.log (1 / δ))) := by
      have hA0 : 0 ≤ benchSum p σ := by linarith
      nlinarith [mul_nonneg hA0 hlam, mul_le_mul_of_nonneg_right hFA hlam,
        mul_nonneg (by linarith : (0:ℝ) ≤ 1 / Real.log (1 / p)) (mul_nonneg hA0 hlam)]
    nlinarith [mul_le_mul_of_nonneg_left h1 hC.le]
  · refine le_trans (measure_mono ?_) hmain
    intro ω hω
    simp only [Set.mem_setOf_eq] at hω ⊢
    refine lt_of_le_of_lt ?_ hω
    have h1 : entropy p σ + σ.length * Real.log (1 / δ) ≤
        entropy p σ * (1 + Real.log (1 / δ)) := by
      nlinarith [mul_le_mul_of_nonneg_right hFE hlam]
    have h2 : C * (entropy p σ + σ.length * Real.log (1 / δ)) ≤
        C * (entropy p σ * (1 + Real.log (1 / δ))) := mul_le_mul_of_nonneg_left h1 hC.le
    have h3 : 0 ≤ C * (entropy p σ * (1 + Real.log (1 / δ))) := by
      have : 0 ≤ entropy p σ := by linarith
      positivity
    nlinarith [mul_le_mul_of_nonneg_right hc1 h3]

end SkipListConc.Supplement
end

theorem solution : type_of% @SkipListConc.Supplement.chk_theorem_B := @SkipListConc.Supplement.chk_theorem_B
