-- Prove2me | solution 1 for RankRobustAssort.Supplement.proposition_EC_3
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T02:31:37.27801+00:00
-- url     : https://prove2.me/submissions/40151c02-c351-4116-9d45-327064e16c47

import Mathlib
import Definitions.hex_45.hex_4e.Def_RankRobustAssort_Supplement_bestCase
import Definitions.hex_9a.hex_59.Def_RankRobustAssort_Supplement_lpMaxValue

open RankRobustAssort
open RankRobustAssort.Supplement

/-- **Proposition EC.3.** For each `S ∈ 𝒮`, `max_{λ∈𝒰} ℛ^λ(S)` is equal to the optimal objective
value of the linear optimization problem (EC.66).

Sturt, arXiv:2112.05010v4, Proposition EC.3, p.ec54.

Formalization Note: `S ∈ 𝒮` is `0 ∈ S`. The paper's standing assumption `𝒰 ≠ ∅` (p.8) is the
hypothesis `hU`; under it both sides are attained maxima (see `bestCase`, `lpMaxValue`). -/
theorem solution {n M : ℕ} (P : Problem n M) (hU : (consistentSet P).Nonempty)
    (S : Finset (Fin (n + 1))) (hS : 0 ∈ S) :
    bestCase P S = lpMaxValue P S := by
      classical
      unfold bestCase lpMaxValue
      set B : Set ℝ := {z : ℝ | ∃ (μ : (Fin M → Fin (n + 1)) → ℝ) (ε : Fin M → Fin (n + 1) → ℝ),
          (∀ t, InL P t → 0 ≤ μ t) ∧
          ∑ t ∈ Finset.univ.filter (InL P), μ t = 1 ∧
          errNorm P.norm P.S ε ≤ P.η ∧
          (∀ m, ∀ i ∈ P.S m,
            (∑ t ∈ Finset.univ.filter (fun t => InL P t ∧ t m = i), μ t) - ε m i = P.v m i) ∧
          z = ∑ t ∈ Finset.univ.filter (InL P), (xi P t S).unbotD 0 * μ t} with hB
      have topUniq : ∀ (σ : Equiv.Perm (Fin (n + 1))) (A : Finset (Fin (n + 1))) (i j : Fin (n+1)),
          IsTop σ A i → IsTop σ A j → i = j := by
        intro σ A i j hi hj
        exact σ.injective (le_antisymm (hi.2 j hj.1) (hj.2 i hi.1))
      have topEx : ∀ (σ : Equiv.Perm (Fin (n + 1))) (A : Finset (Fin (n + 1))), A.Nonempty →
          ∃ i, IsTop σ A i := by
        intro σ A hA
        obtain ⟨x, hx, hmin⟩ := Finset.exists_min_image A (fun j => σ j) hA
        exact ⟨x, hx, hmin⟩
      have hSm : ∀ m, (P.S m).Nonempty := by
        intro m
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty] at h
        have := P.v_sum m
        rw [Finset.sum_eq_zero (fun i _ => P.v_off m i (by simp [h]))] at this
        norm_num at this
      choose tf htf using fun σ m => topEx σ (P.S m) (hSm m)
      choose topS htopS using fun σ => topEx σ S ⟨0, hS⟩
      have hrC : ∀ i, P.r i ≤ P.r (Fin.last n) := fun i => P.r_strictMono.monotone (Fin.le_last i)
      have hrev : ∀ lam, revenue P.r lam S = ∑ σ, P.r (topS σ) * lam σ := by
        intro lam
        unfold revenue choiceProb
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun σ _ => ?_)
        have : ∀ i, (P.r i * if IsTop σ S i then lam σ else 0) =
            if topS σ = i then P.r (topS σ) * lam σ else 0 := by
          intro i
          by_cases h : IsTop σ S i
          · have := topUniq σ S _ _ (htopS σ) h
            subst this; simp [h]
          · have : topS σ ≠ i := fun e => h (e ▸ htopS σ)
            simp [h, this]
        simp_rw [this]
        simp
      have hxiL : ∀ t, InL P t → ∃ σ : Equiv.Perm (Fin (n+1)), (∀ m, IsTop σ (P.S m) (t m)) ∧
          (xi P t S).unbotD 0 = P.r (topS σ) := by
        intro t ht
        obtain ⟨σ0, hσ0⟩ := ht
        have hne : (S.filter (fun i => ∃ σ : Equiv.Perm (Fin (n + 1)),
            (∀ m, IsTop σ (P.S m) (t m)) ∧ IsTop σ S i)).Nonempty :=
          ⟨topS σ0, Finset.mem_filter.2 ⟨(htopS σ0).1, σ0, hσ0, htopS σ0⟩⟩
        obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_sup _ hne (fun i => ((P.r i : ℝ) : WithBot ℝ))
        obtain ⟨_, σ, hσ, hσi⟩ := Finset.mem_filter.1 hi
        refine ⟨σ, hσ, ?_⟩
        rw [topUniq σ S _ _ (htopS σ) hσi]
        unfold xi
        rw [heq]
        simp
      have hfilt : ∀ (μ : (Fin M → Fin (n + 1)) → ℝ) m i,
          ∑ t ∈ Finset.univ.filter (fun t => InL P t ∧ t m = i), μ t
            = ∑ t ∈ Finset.univ.filter (InL P), (if t m = i then 1 else 0) * μ t := by
        intro μ m i
        rw [Finset.sum_filter, Finset.sum_filter]
        refine Finset.sum_congr rfl (fun t _ => ?_)
        by_cases h1 : InL P t <;> by_cases h2 : t m = i <;> simp [h1, h2]
      have hBbdd : BddAbove B := by
        refine ⟨P.r (Fin.last n), ?_⟩
        rintro _ ⟨μ, ε, hμ, hμsum, -, -, rfl⟩
        calc ∑ t ∈ Finset.univ.filter (InL P), (xi P t S).unbotD 0 * μ t
            ≤ ∑ t ∈ Finset.univ.filter (InL P), P.r (Fin.last n) * μ t := by
              refine Finset.sum_le_sum (fun t ht => mul_le_mul_of_nonneg_right ?_
                (hμ t (Finset.mem_filter.1 ht).2))
              obtain ⟨σ, -, h⟩ := hxiL t (Finset.mem_filter.1 ht).2
              rw [h]; exact hrC _
          _ = P.r (Fin.last n) := by rw [← Finset.mul_sum, hμsum, mul_one]
      have hAbdd : BddAbove ((fun lam => revenue P.r lam S) '' consistentSet P) := by
        refine ⟨P.r (Fin.last n), ?_⟩
        rintro _ ⟨lam, ⟨⟨hnn, hsum⟩, _⟩, rfl⟩
        simp only
        rw [hrev]
        calc ∑ σ, P.r (topS σ) * lam σ ≤ ∑ σ, P.r (Fin.last n) * lam σ :=
              Finset.sum_le_sum (fun σ _ => mul_le_mul_of_nonneg_right (hrC _) (hnn σ))
          _ = P.r (Fin.last n) := by rw [← Finset.mul_sum, hsum, mul_one]
      have dir1 : ∀ lam ∈ consistentSet P, ∃ z ∈ B, revenue P.r lam S ≤ z := by
        rintro lam ⟨⟨hnn, hsum⟩, ε, hε, hcon⟩
        let μ : (Fin M → Fin (n + 1)) → ℝ := fun t => ∑ σ, if tf σ = t then lam σ else 0
        have key : ∀ g : (Fin M → Fin (n+1)) → ℝ,
            ∑ t ∈ Finset.univ.filter (InL P), g t * μ t = ∑ σ, g (tf σ) * lam σ := by
          intro g
          simp only [μ, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun σ _ => ?_)
          have hmem : tf σ ∈ Finset.univ.filter (InL P) :=
            Finset.mem_filter.2 ⟨Finset.mem_univ _, σ, htf σ⟩
          simp_rw [mul_ite, mul_zero]
          simp [hmem]
        refine ⟨∑ t ∈ Finset.univ.filter (InL P), (xi P t S).unbotD 0 * μ t,
          ⟨μ, ε, fun t _ => Finset.sum_nonneg (fun σ _ => by split_ifs <;> simp [hnn σ]),
            ?_, hε, ?_, rfl⟩, ?_⟩
        · have := key (fun _ => 1)
          simp only [one_mul] at this
          rw [this, hsum]
        · intro m i hi
          have h := hcon m i hi
          rw [hfilt, key]
          have : choiceProb lam (P.S m) i = ∑ σ, (if tf σ m = i then 1 else 0) * lam σ := by
            unfold choiceProb
            refine Finset.sum_congr rfl (fun σ _ => ?_)
            by_cases h1 : IsTop σ (P.S m) i
            · have := topUniq σ _ _ _ (htf σ m) h1
              simp [h1, this]
            · have : tf σ m ≠ i := fun e => h1 (e ▸ htf σ m)
              simp [h1, this]
          linarith
        · rw [hrev, key]
          refine Finset.sum_le_sum (fun σ _ => mul_le_mul_of_nonneg_right ?_ (hnn σ))
          have hmem : topS σ ∈ S.filter (fun i => ∃ σ' : Equiv.Perm (Fin (n + 1)),
              (∀ m, IsTop σ' (P.S m) (tf σ m)) ∧ IsTop σ' S i) :=
            Finset.mem_filter.2 ⟨(htopS σ).1, σ, htf σ, htopS σ⟩
          have hle := Finset.le_sup (f := fun i => ((P.r i : ℝ) : WithBot ℝ)) hmem
          have hxi : (P.r (topS σ) : WithBot ℝ) ≤ xi P (tf σ) S := hle
          obtain ⟨x, hx⟩ : ∃ x : ℝ, xi P (tf σ) S = x :=
            WithBot.ne_bot_iff_exists.1 (fun h => by rw [h] at hxi; exact WithBot.coe_ne_bot (le_bot_iff.1 hxi)) |>.imp fun _ h => h.symm
          rw [hx] at hxi ⊢
          simpa using hxi
      have dir2 : ∀ z ∈ B, ∃ lam ∈ consistentSet P, revenue P.r lam S = z := by
        rintro z ⟨μ, ε, hμ, hμsum, hε, hcon, rfl⟩
        choose σf hσf using fun t => (show ∃ σ : Equiv.Perm (Fin (n+1)), InL P t →
            (∀ m, IsTop σ (P.S m) (t m)) ∧ (xi P t S).unbotD 0 = P.r (topS σ) from by
          by_cases ht : InL P t
          · obtain ⟨σ, h1, h2⟩ := hxiL t ht; exact ⟨σ, fun _ => ⟨h1, h2⟩⟩
          · exact ⟨1, fun h => absurd h ht⟩)
        let lam : Equiv.Perm (Fin (n+1)) → ℝ :=
          fun σ => ∑ t ∈ Finset.univ.filter (InL P), if σf t = σ then μ t else 0
        have key : ∀ g : Equiv.Perm (Fin (n+1)) → ℝ,
            ∑ σ, g σ * lam σ = ∑ t ∈ Finset.univ.filter (InL P), g (σf t) * μ t := by
          intro g
          simp only [lam, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun t _ => ?_)
          simp_rw [mul_ite, mul_zero]
          simp
        refine ⟨lam, ⟨⟨fun σ => Finset.sum_nonneg (fun t ht => ?_), ?_⟩, ε, hε, fun m i hi => ?_⟩, ?_⟩
        · split_ifs
          · exact hμ t (Finset.mem_filter.1 ht).2
          · exact le_refl _
        · have := key (fun _ => 1)
          simp only [one_mul] at this
          rw [this, hμsum]
        · have h := hcon m i hi
          rw [hfilt] at h
          have : choiceProb lam (P.S m) i = ∑ σ, (if IsTop σ (P.S m) i then 1 else 0) * lam σ := by
            unfold choiceProb
            refine Finset.sum_congr rfl (fun σ _ => ?_)
            split_ifs <;> simp
          rw [this, key]
          have : ∑ t ∈ Finset.univ.filter (InL P), (if IsTop (σf t) (P.S m) i then 1 else 0) * μ t
              = ∑ t ∈ Finset.univ.filter (InL P), (if t m = i then 1 else 0) * μ t := by
            refine Finset.sum_congr rfl (fun t ht => ?_)
            have htop := (hσf t (Finset.mem_filter.1 ht).2).1 m
            by_cases h1 : IsTop (σf t) (P.S m) i
            · have := topUniq _ _ _ _ htop h1
              simp [h1, this]
            · have : t m ≠ i := fun e => h1 (e ▸ htop)
              simp [h1, this]
          rw [this]
          linarith
        · rw [hrev, key]
          refine Finset.sum_congr rfl (fun t ht => ?_)
          rw [(hσf t (Finset.mem_filter.1 ht).2).2]
      obtain ⟨lam0, hlam0⟩ := hU
      obtain ⟨z0, hz0, -⟩ := dir1 lam0 hlam0
      apply le_antisymm
      · refine csSup_le (Set.Nonempty.image _ ⟨lam0, hlam0⟩) ?_
        rintro _ ⟨lam, hlam, rfl⟩
        obtain ⟨z, hz, hle⟩ := dir1 lam hlam
        exact le_csSup_of_le hBbdd hz hle
      · refine csSup_le ⟨z0, hz0⟩ ?_
        intro z hz
        obtain ⟨lam, hlam, heq⟩ := dir2 z hz
        exact le_csSup hAbdd ⟨lam, hlam, heq⟩
