-- Prove2me | solution 1 for RAREPricing.Existence.lemma_11
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T23:18:37.215687+00:00
-- url     : https://prove2.me/submissions/2221c5c3-a803-4a6c-b343-b41bbe8755c8

import Mathlib
import Definitions.hex_b1.hex_bc.Def_RAREPricing_Existence_Model

section
namespace RAREPricing.Dev.Basic

open RAREPricing.Existence

variable {n m : ℕ}


theorem bump_apply (z : Fin m → ℝ) (j : Fin m) (ε : ℝ) (k : Fin m) :
    (z + ε • (Pi.single j (1 : ℝ) : Fin m → ℝ)) k = z k + if k = j then ε else 0 := by
  by_cases hk : k = j
  · subst hk; simp
  · simp [hk]

theorem bump_mem {z : Fin m → ℝ} (hz : z ∈ cube m) (j : Fin m) {ε : ℝ} (hε : 0 ≤ ε)
    (hle : z j + ε ≤ 1) : z + ε • (Pi.single j (1 : ℝ) : Fin m → ℝ) ∈ cube m := by
  refine ⟨fun k => ?_, fun k => ?_⟩
  · have h0 : 0 ≤ z k := hz.1 k
    show 0 ≤ (z + ε • (Pi.single j (1 : ℝ) : Fin m → ℝ)) k
    rw [bump_apply]; split_ifs <;> linarith
  · have h1 : z k ≤ 1 := hz.2 k
    show (z + ε • (Pi.single j (1 : ℝ) : Fin m → ℝ)) k ≤ 1
    rw [bump_apply]; split_ifs with h
    · subst h; exact hle
    · linarith

end RAREPricing.Dev.Basic
end

section
namespace RAREPricing.Existence

theorem chk_lemma_11 {m : ℕ} (v : ℝ → (Fin m → ℝ) → ℝ)
    (hv_cont : ContinuousOn (Function.uncurry v) (Set.Icc (0 : ℝ) 1 ×ˢ cube m))
    (hv_mono : ∀ ε ∈ Set.Icc (0 : ℝ) 1, StrictMonoOn (v ε) (cube m))
    (k : Fin m) (η : ℝ) (hη : η ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ δ > 0, ∀ ε ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ cube m, ∀ y ∈ cube m,
      z k ≤ 1 - η → ‖y - (z + η • (Pi.single k (1 : ℝ) : Fin m → ℝ))‖ < δ →
        v ε z < v ε y := by
  obtain ⟨hη0, hη1⟩ := hη
  set e : Fin m → ℝ := Pi.single k (1 : ℝ) with he
  have hcube : cube m = Set.Icc 0 1 := rfl
  have hG : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ cube m) := isCompact_Icc.prod isCompact_Icc
  have hKc : IsCompact {z : Fin m → ℝ | z ∈ cube m ∧ z k ≤ 1 - η} := by
    have : {z : Fin m → ℝ | z ∈ cube m ∧ z k ≤ 1 - η} = cube m ∩ {z | z k ≤ 1 - η} := rfl
    rw [this]
    exact isCompact_Icc.inter_right (isClosed_le (continuous_apply k) continuous_const)
  set K : Set (ℝ × (Fin m → ℝ)) :=
    Set.Icc (0 : ℝ) 1 ×ˢ {z : Fin m → ℝ | z ∈ cube m ∧ z k ≤ 1 - η} with hK
  have hKcomp : IsCompact K := isCompact_Icc.prod hKc
  have hKne : K.Nonempty := by
    refine ⟨(0, 0), ⟨by simp, by simp⟩, ?_, ?_⟩
    · exact ⟨fun _ => le_rfl, fun _ => zero_le_one⟩
    · show (0 : Fin m → ℝ) k ≤ 1 - η
      simp; linarith
  have hmem : ∀ z ∈ cube m, z k ≤ 1 - η → z + η • e ∈ cube m := fun z hz hzk =>
    RAREPricing.Dev.Basic.bump_mem hz k hη0.le (by linarith)
  set f : ℝ × (Fin m → ℝ) → ℝ := fun q => v q.1 (q.2 + η • e) - v q.1 q.2 with hf
  have hfc : ContinuousOn f K := by
    have h1 : ContinuousOn (fun q : ℝ × (Fin m → ℝ) => Function.uncurry v (q.1, q.2 + η • e)) K := by
      apply hv_cont.comp (by fun_prop)
      intro q hq
      exact ⟨hq.1, hmem q.2 hq.2.1 hq.2.2⟩
    have h2 : ContinuousOn (fun q : ℝ × (Fin m → ℝ) => Function.uncurry v (q.1, q.2)) K := by
      apply hv_cont.comp (by fun_prop)
      intro q hq
      exact ⟨hq.1, hq.2.1⟩
    exact h1.sub h2
  obtain ⟨q0, hq0, hmin⟩ := hKcomp.exists_isMinOn hKne hfc
  have hγ : 0 < f q0 := by
    simp only [hf, sub_pos]
    apply hv_mono q0.1 hq0.1 hq0.2.1 (hmem q0.2 hq0.2.1 hq0.2.2)
    refine lt_of_le_of_ne ?_ ?_
    · intro i
      show q0.2 i ≤ (q0.2 + η • e) i
      rw [RAREPricing.Dev.Basic.bump_apply]; split_ifs <;> linarith
    · intro h
      have := congrFun h k
      rw [RAREPricing.Dev.Basic.bump_apply] at this
      simp at this; linarith
  have huc := hG.uniformContinuousOn_of_continuous hv_cont
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hδP⟩ := huc (f q0 / 2) (by linarith)
  refine ⟨δ, hδ, ?_⟩
  intro ε hε z hz y hy hzk hnorm
  have hzK : (ε, z) ∈ K := ⟨hε, hz, hzk⟩
  have hmin' : f q0 ≤ f (ε, z) := hmin hzK
  have hA : (ε, z + η • e) ∈ Set.Icc (0 : ℝ) 1 ×ˢ cube m := ⟨hε, hmem z hz hzk⟩
  have hB : (ε, y) ∈ Set.Icc (0 : ℝ) 1 ×ˢ cube m := ⟨hε, hy⟩
  have hd : dist (ε, z + η • e) (ε, y) < δ := by
    rw [Prod.dist_eq]
    simp only [dist_self]
    rw [max_eq_right dist_nonneg, dist_comm, dist_eq_norm]
    exact hnorm
  have := hδP _ hA _ hB hd
  simp only [Function.uncurry_apply_pair, Real.dist_eq] at this
  have h3 := (abs_lt.1 this).2
  simp only [hf] at hmin'
  linarith

end RAREPricing.Existence
end

theorem solution : type_of% @RAREPricing.Existence.chk_lemma_11 := @RAREPricing.Existence.chk_lemma_11
