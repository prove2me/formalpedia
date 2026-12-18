-- Prove2me | solution 1 for OnlineListLabeling.remark17_boundedGaps
-- status  : ACCEPTED   (prove)
-- author  : @soup
-- created : 2026-12-18T03:36:31.2523+00:00
-- url     : https://prove2.me/submissions/7ae48d60-b24e-4f60-a59a-1a900c212a47

import Definitions.hex_82.hex_e1.Def_OnlineListLabeling_ZenoEmbedding

open OnlineListLabeling

private theorem pivot_mem {l : List ℕ} (hl : ¬ l.length ≤ 4) (score : ℕ → ℕ) :
    l.foldl (fun best j => if score j < score best then j else best) (l.headD 0) ∈ l := by
  apply List.foldlRecOn (motive := fun j => j ∈ l)
  · cases l with
    | nil => simp at hl
    | cons => exact List.mem_cons_self
  · intro b hb a ha
    split <;> assumption

-- The slack limits the displacement of the pivot by half the surplus
-- over the minimum count at this level.
private theorem split_counts {s : Subproblem} {n j : ℕ} {ε : ℝ}
    (hn : 0 < n) (hε : ε < 1) (hlog : 2 ≤ Real.sqrt (logCost n))
    (hc : (n : ℝ) / 2 ^ s.level / 2 ≤ s.count) (hj : j ∈ s.candidates n ε) :
    j + 1 < s.count ∧
    (n : ℝ) / 2 ^ (s.level + 1) / 2 ≤ ((j + 1 : ℕ) : ℝ) ∧
    (n : ℝ) / 2 ^ (s.level + 1) / 2 ≤ ((s.count - (j + 1) : ℕ) : ℝ) := by
  simp only [Subproblem.candidates, List.mem_filter, List.mem_range, decide_eq_true_eq] at hj
  obtain ⟨hj, hlo, hhi⟩ := hj
  let N := (n : ℝ) / 2 ^ s.level
  have hN : 0 < N := by unfold N; positivity
  have hs : s.slack n ε ≤ (s.count : ℝ) / N - 1 / 2 := by
    change ε / 2 - |(s.count : ℝ) / N - 1| ≤ _
    linarith only [hε, neg_le_abs ((s.count : ℝ) / N - 1)]
  have hm := mul_le_mul_of_nonneg_left hs hN.le
  rw [mul_sub, mul_div_cancel₀ _ hN.ne'] at hm
  have hr : N * s.slack n ε / Real.sqrt (logCost n) ≤ ((s.count : ℝ) - N / 2) / 2 := by
    apply (div_le_iff₀ (by linarith only [hlog] : 0 < Real.sqrt (logCost n))).2
    calc
      _ ≤ ((s.count : ℝ) - N / 2) / 2 * 2 := by linarith only [hm]
      _ ≤ _ := mul_le_mul_of_nonneg_left hlog (by
        change N / 2 ≤ (s.count : ℝ) at hc
        linarith only [hc])
  unfold N at hr
  have hright : (n : ℝ) / 2 ^ (s.level + 1) / 2 ≤ ((s.count - (j + 1) : ℕ) : ℝ) := by
    rw [Nat.cast_sub hj, Nat.cast_succ, pow_succ, ← div_div]
    linarith only [hhi, hr]
  have hpos : (0 : ℝ) < ((s.count - (j + 1) : ℕ) : ℝ) := lt_of_lt_of_le (by positivity) hright
  refine ⟨Nat.sub_pos_iff_lt.mp (by exact_mod_cast hpos), ?_, hright⟩
  rw [Nat.cast_add, Nat.cast_one, pow_succ, ← div_div]
  linarith only [hlo, hr]

-- Include the step to the exclusive right endpoint, so that joining two
-- adjacent blocks preserves the same bound even across their boundary.
private def Spaced (G : ℕ) (s : Subproblem) (t : ZenoTree) : Prop :=
  t.slot 0 = s.firstSlot ∧
  (∀ j, j + 1 < s.count → t.slot (j + 1) ≤ t.slot j + G) ∧
  s.firstSlot + s.width ≤ t.slot (s.count - 1) + G

private theorem spaced_leaf {s : Subproblem} {n D : ℕ} (hn : 0 < n)
    (hc : (n : ℝ) / 2 ^ s.level / 2 ≤ s.count)
    (hw : (s.width : ℝ) ≤ D * ((n : ℝ) / 2 ^ s.level) + 1) :
    Spaced (2 * D + 1) s (.leaf s) := by
  have hpos : (0 : ℝ) < s.count := lt_of_lt_of_le (by positivity) hc
  have hc' : 1 ≤ s.count := by exact_mod_cast hpos
  have hone : (1 : ℝ) ≤ s.count := by exact_mod_cast hc'
  have hwidth : s.width ≤ (2 * D + 1) * s.count := by
    have h : (s.width : ℝ) ≤ (2 * (D : ℝ) + 1) * s.count := by
      linarith only [hw, hone, mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) D)]
    exact_mod_cast h
  have step (j : ℕ) :
      (j + 1) * s.width / s.count ≤ j * s.width / s.count + (2 * D + 1) := by
    rw [Nat.succ_mul, ← Nat.add_mul_div_right _ _ hc']
    exact Nat.div_le_div_right (Nat.add_le_add_left hwidth _)
  refine ⟨by simp [ZenoTree.slot], ?_, ?_⟩
  · intro j _
    simp only [ZenoTree.slot, add_assoc]
    exact Nat.add_le_add_left (step j) _
  · have h := step (s.count - 1)
    rw [Nat.sub_add_cancel hc', Nat.mul_div_cancel_left _ hc'] at h
    simp only [ZenoTree.slot, add_assoc]
    exact Nat.add_le_add_left h _

private theorem spaced_branch {s : Subproblem} {k G : ℕ} {l r : ZenoTree}
    (hk : 0 < k) (hk' : k < s.count)
    (hl : Spaced G ⟨s.level + 1, s.firstRank, k, s.firstSlot, s.width / 2⟩ l)
    (hr : Spaced G ⟨s.level + 1, s.firstRank + k, s.count - k,
      s.firstSlot + s.width / 2, s.width - s.width / 2⟩ r) :
    Spaced G s (.branch s k l r) := by
  simp only [Spaced] at hl hr
  obtain ⟨hl0, hls, hle⟩ := hl
  obtain ⟨hr0, hrs, hre⟩ := hr
  refine ⟨by simpa only [ZenoTree.slot, if_pos hk] using hl0, ?_, ?_⟩
  · intro j hj
    simp only [ZenoTree.slot]
    by_cases h : j + 1 < k
    · rw [if_pos h, if_pos (by omega : j < k)]
      exact hls j h
    rw [if_neg h]
    by_cases hjk : j < k
    · rw [if_pos hjk, show j + 1 - k = 0 by omega, hr0]
      rwa [show k - 1 = j by omega] at hle
    · rw [if_neg hjk, show j + 1 - k = j - k + 1 by omega]
      exact hrs _ (by omega)
  · rw [ZenoTree.slot, if_neg (by omega : ¬ s.count - 1 < k),
        show s.count - 1 - k = s.count - k - 1 by omega]
    omega

private theorem built_spaced {n D : ℕ} {ε : ℝ} (hn : 0 < n) (hε : ε < 1)
    (hlog : 2 ≤ Real.sqrt (logCost n)) (p : Priority) (fuel : ℕ) (s : Subproblem)
    (hc : (n : ℝ) / 2 ^ s.level / 2 ≤ s.count)
    (hw : (s.width : ℝ) ≤ D * ((n : ℝ) / 2 ^ s.level) + 1) :
    Spaced (2 * D + 1) s (buildZenoTree n ε p fuel s) := by
  induction fuel generalizing s with
  | zero =>
    rw [buildZenoTree]
    exact spaced_leaf hn hc hw
  | succ fuel ih =>
    simp only [buildZenoTree]
    split
    · exact spaced_leaf hn hc hw
    · rename_i hsplit
      have hj := pivot_mem hsplit (fun j => p s.level (s.firstRank + j))
      obtain ⟨hlt, hl, hr⟩ := split_counts hn hε hlog hc hj
      have half (w : ℕ) (h : 2 * w ≤ s.width + 1) :
          (w : ℝ) ≤ D * ((n : ℝ) / 2 ^ (s.level + 1)) + 1 := by
        have hh : 2 * (w : ℝ) ≤ s.width + 1 := by exact_mod_cast h
        rw [pow_succ, ← div_div]
        linarith only [hw, hh]
      apply spaced_branch (Nat.succ_pos _) hlt
      · exact ih _ hl (half (s.width / 2) (by omega))
      · exact ih _ hr (half (s.width - s.width / 2) (by omega))

private theorem layout_gaps {m n D : ℕ} {ε : ℝ} (hn : 16 ≤ n) (hε : ε < 1)
    (hm : (m : ℝ) ≤ D * (n : ℝ)) (p : Priority) :
    BoundedGaps (2 * D + 1) (zenoLayout m n ε p) := by
  have hn' : (16 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog : 2 ≤ Real.sqrt (logCost n) := by
    apply Real.le_sqrt_of_sq_le
    unfold logCost
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]
    norm_num [Real.rpow_ofNat]
    exact hn
  have ht : Spaced (2 * D + 1) ⟨0, 0, n, 0, m⟩ (zenoTree m n ε p) := by
    unfold zenoTree
    apply built_spaced (by omega) hε hlog
    · simp only [pow_zero, div_one]
      linarith
    · simp only [pow_zero, div_one]
      linarith
  intro i
  exact Nat.sub_le_iff_le_add'.mpr (ht.2.1 i.val (by dsimp; omega))

private theorem law_gaps {m n D : ℕ} {ε : ℝ} {r : Fin (n + 1)} {p : LayoutPair n}
    (hn : 16 ≤ n) (hε : ε < 1) (hm : (m : ℝ) ≤ D * (n : ℝ))
    (hp : p ∈ (zenoLaw m n ε r).support) :
    BoundedGaps (2 * D + 1) p.1 ∧ BoundedGaps (2 * D + 1) p.2 := by
  rw [zenoLaw, PMF.mem_support_map_iff] at hp
  obtain ⟨table, _, rfl⟩ := hp
  have hm' : (m : ℝ) ≤ D * ((n + 1 : ℕ) : ℝ) :=
    hm.trans (mul_le_mul_of_nonneg_left (by simp) (by positivity))
  unfold zenoPair
  exact ⟨layout_gaps hn hε hm _, layout_gaps (by omega) hε hm' _⟩

private theorem crop_gaps {G q n N : ℕ} {a : RawLayout N} (ha : BoundedGaps G a)
    (h : q + n ≤ N) :
    BoundedGaps G (fun i : Fin n => a ⟨q + i.val, by omega⟩ - q) := by
  intro i
  have hi := ha ⟨q + i.val, by omega⟩
  dsimp only at hi ⊢
  rw [show (⟨q + (i.val + 1), by omega⟩ : Fin N) = ⟨q + i.val + 1, by omega⟩ from
    Fin.ext (Nat.add_assoc _ _ _).symm]
  omega

theorem solution:
    ∀ K : ℝ, 1 ≤ K → ∃ G n₀ : ℕ, 2 ≤ n₀ ∧
      ∀ (m n : ℕ) (ε : ℝ), n₀ ≤ n → 0 < ε → ε < 1 →
        (1 + ε) * ((n + 1 : ℕ) : ℝ) ≤ m → (m : ℝ) ≤ K * (n : ℝ) →
          ∀ (r : Fin (n + 1)) (p : LayoutPair n),
            p ∈ (zenoLaw m n ε r).support ∨ p ∈ (shiftedZenoLaw m n ε r).support →
              BoundedGaps G p.1 ∧ BoundedGaps G p.2 := by
  intro K _
  let D := max 2 ⌈K⌉₊
  refine ⟨2 * D + 1, 16, by decide, ?_⟩
  intro m n ε hn hε hε1 _ hm r p hp
  rcases hp with hp | hp
  · have hD : K ≤ (D : ℝ) :=
      (Nat.le_ceil K).trans (Nat.cast_le.mpr (le_max_right _ _))
    exact law_gaps hn hε1 (hm.trans (mul_le_mul_of_nonneg_right hD (by positivity))) hp
  · rw [shiftedZenoLaw, PMF.mem_support_bind_iff] at hp
    obtain ⟨q, _, hp⟩ := hp
    rw [PMF.mem_support_map_iff] at hp
    obtain ⟨a, ha, rfl⟩ := hp
    have hm' : ((2 * m : ℕ) : ℝ) ≤ D * ((m + n : ℕ) : ℝ) := by
      exact_mod_cast (show 2 * m ≤ D * (m + n) from
        Nat.mul_le_mul (le_max_left _ _) (by omega))
    have hε' : ε / (2 + ε) < 1 := by
      rw [div_lt_iff₀ (by linarith)]
      linarith
    obtain ⟨h₁, h₂⟩ := law_gaps (by omega) hε' hm' ha
    exact ⟨crop_gaps (q := q.val) h₁ (by omega), crop_gaps (q := q.val) h₂ (by omega)⟩
