-- Prove2me | solution 1 for ColorfulSteinitz.colorful_steinitz_sup
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:49:46.409415+00:00
-- url     : https://prove2.me/submissions/3b081838-0aef-44de-a35e-4c5ba04cea1e

import Mathlib
open Finset
namespace FourBlockIP.FPT.L5.K2
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
def Good (v : ℕ → E) (d K : ℕ) (α : ℕ → ℝ) : Prop :=
  (∀ i, |α i| ≤ 1) ∧ (∀ i, K ≤ i → α i = 0) ∧ (∑ i ∈ range K, α i • v i = 0) ∧
  ((range K).filter (fun i => |α i| < 1)).card ≤ d
theorem good_step [FiniteDimensional ℝ E] (v : ℕ → E) (d K : ℕ)
    (hd : Module.finrank ℝ E = d) (α : ℕ → ℝ) (hα : Good v d K α) :
    ∃ α' : ℕ → ℝ, Good v d (K+1) α' ∧ ∀ i < K, |α i| = 1 → α' i = α i := by
  classical
  obtain ⟨hb, hz, hs, hc⟩ := hα
  set F := (range (K+1)).filter (fun i => |α i| < 1) with hF
  have hsF : ∑ i ∈ range (K+1), α i • v i = 0 := by
    rw [sum_range_succ, hs, hz K le_rfl, zero_smul, add_zero]
  have hFsub : F ⊆ insert K ((range K).filter (fun i => |α i| < 1)) := by
    intro i hi
    simp only [hF, mem_filter, mem_range] at hi
    simp only [mem_insert, mem_filter, mem_range]
    by_cases h : i = K
    · left; exact h
    · right; exact ⟨by omega, hi.2⟩
  have hFcard : F.card ≤ d + 1 :=
    (card_le_card hFsub).trans ((card_insert_le _ _).trans (by omega))
  by_cases hFd : F.card ≤ d
  · exact ⟨α, ⟨hb, fun i hi => hz i (by omega), hsF, hFd⟩, fun i _ _ => rfl⟩
  have hnli : ¬ LinearIndependent ℝ (fun i : F => v i) := by
    intro hli
    have := hli.fintype_card_le_finrank
    rw [Fintype.card_coe, hd] at this
    exact hFd this
  rw [Fintype.not_linearIndependent_iff] at hnli
  obtain ⟨g, hg0, i0, hi0⟩ := hnli
  set μ : ℕ → ℝ := fun i => if h : i ∈ F then g ⟨i, h⟩ else 0 with hμ
  have hμout : ∀ i, i ∉ F → μ i = 0 := fun i hi => by simp [hμ, hi]
  have hμF : ∑ i ∈ F, μ i • v i = 0 := by
    rw [← Finset.sum_coe_sort F, ← hg0]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp [hμ, i.2]
  have hμR : ∑ i ∈ range (K+1), μ i • v i = 0 := by
    rw [← hμF]
    symm
    apply Finset.sum_subset (filter_subset _ _)
    intro i _ hi; rw [hμout i hi, zero_smul]
  have hFlt : ∀ i ∈ F, |α i| < 1 := fun i hi => (mem_filter.mp hi).2
  have hμnz : ∀ i, μ i ≠ 0 → i ∈ F := fun i h => by
    by_contra hc; exact h (hμout i hc)
  set G := F.filter (fun i => μ i ≠ 0) with hG
  have hi0G : (i0 : ℕ) ∈ G := by
    simp only [hG, mem_filter]
    refine ⟨i0.2, ?_⟩
    simp [hμ, i0.2, hi0]
  set τ : ℕ → ℝ := fun i => if 0 < μ i then (1 - α i) / μ i else (-1 - α i) / μ i with hτ
  obtain ⟨i1, hi1G, hmin⟩ := G.exists_min_image τ ⟨_, hi0G⟩
  have hτpos : ∀ i ∈ G, 0 < τ i := by
    intro i hi
    obtain ⟨hiF, hne⟩ := mem_filter.mp hi
    have ha := abs_lt.mp (hFlt i hiF)
    simp only [hτ]
    split_ifs with h
    · exact div_pos (by linarith) h
    · have : μ i < 0 := lt_of_le_of_ne (not_lt.mp h) hne
      exact div_pos_of_neg_of_neg (by linarith) this
  set t := τ i1 with ht
  have ht0 : 0 < t := hτpos i1 hi1G
  set α' : ℕ → ℝ := fun i => α i + t * μ i with hα'
  have hbnd : ∀ i, |α' i| ≤ 1 := by
    intro i
    by_cases hz0 : μ i = 0
    · simp [hα', hz0, hb i]
    · have hiG : i ∈ G := mem_filter.mpr ⟨hμnz i hz0, hz0⟩
      have hti : t ≤ τ i := hmin i hiG
      have ha := abs_le.mp (hb i)
      rw [abs_le]
      simp only [hα']
      rcases lt_or_gt_of_ne hz0 with hneg | hpos
      · have hti' : t ≤ (-1 - α i) / μ i := by
          simpa [hτ, not_lt.mpr hneg.le] using hti
        have := (le_div_iff_of_neg hneg).mp hti'
        constructor
        · linarith
        · nlinarith
      · have hti' : t ≤ (1 - α i) / μ i := by simpa [hτ, hpos] using hti
        have := (le_div_iff₀ hpos).mp hti'
        constructor
        · nlinarith
        · linarith
  have hi1 : |α' i1| = 1 := by
    have hne : μ i1 ≠ 0 := (mem_filter.mp hi1G).2
    simp only [hα', ht, hτ]
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · rw [if_neg (not_lt.mpr hneg.le)]
      field_simp
      ring_nf; simp
    · rw [if_pos hpos]
      field_simp
      ring_nf; simp
  refine ⟨α', ⟨hbnd, ?_, ?_, ?_⟩, ?_⟩
  · intro i hi
    have hiF : i ∉ F := by
      intro h; have := (mem_filter.mp h).1; rw [mem_range] at this; omega
    simp [hα', hz i (by omega), hμout i hiF]
  · simp only [hα', add_smul, sum_add_distrib, mul_smul, ← smul_sum, hsF, hμR, smul_zero,
      add_zero]
  · have hsub : (range (K+1)).filter (fun i => |α' i| < 1) ⊆ F.erase i1 := by
      intro i hi
      obtain ⟨hir, hlt⟩ := mem_filter.mp hi
      rw [mem_erase]
      constructor
      · intro h; rw [h, hi1] at hlt; exact lt_irrefl _ hlt
      · by_cases hz0 : μ i = 0
        · refine mem_filter.mpr ⟨hir, ?_⟩
          simpa [hα', hz0] using hlt
        · exact hμnz i hz0
    have h1 : i1 ∈ F := (mem_filter.mp hi1G).1
    have := card_le_card hsub
    rw [card_erase_of_mem h1] at this
    omega
  · intro i hi h1
    have hiF : i ∉ F := by
      intro h; have := hFlt i h; rw [h1] at this; exact lt_irrefl _ this
    simp [hα', hμout i hiF]
theorem chain [FiniteDimensional ℝ E] (v : ℕ → E) (d : ℕ) (hd : Module.finrank ℝ E = d) :
    ∀ K, ∃ α : ℕ → ℝ, Good v d K α ∧
      ∀ m ≤ K, ∃ β : ℕ → ℝ, Good v d m β ∧ ∀ i < m, |β i| = 1 → α i = β i := by
  intro K
  induction K with
  | zero =>
    refine ⟨0, ⟨by simp, by simp, by simp, by simp⟩, ?_⟩
    intro m hm
    obtain rfl : m = 0 := by omega
    refine ⟨0, ⟨by simp, by simp, by simp, by simp⟩, ?_⟩
    intro i hi; omega
  | succ K ih =>
    obtain ⟨α, hα, hhist⟩ := ih
    obtain ⟨α', hα', hfr⟩ := good_step v d K hd α hα
    refine ⟨α', hα', ?_⟩
    intro m hm
    rcases Nat.lt_or_ge m (K+1) with h | h
    · obtain ⟨β, hβ, hβα⟩ := hhist m (by omega)
      refine ⟨β, hβ, fun i hi h1 => ?_⟩
      have := hβα i hi h1
      rw [hfr i (by omega) (by rw [this]; exact h1), this]
    · have : m = K + 1 := by omega
      subst this
      exact ⟨α', hα', fun _ _ _ => rfl⟩
theorem signs [FiniteDimensional ℝ E] (d : ℕ) (hd : Module.finrank ℝ E = d) (v : ℕ → E)
    (L : ℝ) (hv : ∀ i, ‖v i‖ ≤ L) (N : ℕ) :
    ∃ ε : ℕ → ℝ, (∀ i, ε i = 1 ∨ ε i = -1) ∧
      ∀ m ≤ N, ‖∑ i ∈ range m, ε i • v i‖ ≤ 2 * d * L := by
  classical
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hv 0)
  obtain ⟨α, hα, hhist⟩ := chain v d hd N
  refine ⟨fun i => if 0 ≤ α i then 1 else -1, fun i => by dsimp only; split_ifs <;> simp, ?_⟩
  intro m hm
  obtain ⟨β, ⟨hβb, _, hβs, hβc⟩, hβα⟩ := hhist m hm
  set ε : ℕ → ℝ := fun i => if 0 ≤ α i then 1 else -1 with hε
  have heq : ∑ i ∈ range m, ε i • v i = ∑ i ∈ range m, (ε i - β i) • v i := by
    simp [sub_smul, sum_sub_distrib, hβs]
  rw [heq]
  calc ‖∑ i ∈ range m, (ε i - β i) • v i‖
      ≤ ∑ i ∈ range m, ‖(ε i - β i) • v i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ range m, (if |β i| < 1 then 2 * L else 0) := by
        apply sum_le_sum
        intro i hi
        rw [norm_smul, Real.norm_eq_abs]
        split_ifs with h
        · have h1 : |ε i| ≤ 1 := by simp only [hε]; split_ifs <;> simp
          have h2 : |ε i - β i| ≤ 2 := by
            calc |ε i - β i| ≤ |ε i| + |β i| := abs_sub _ _
              _ ≤ 2 := by linarith [hβb i]
          exact mul_le_mul h2 (hv i) (norm_nonneg _) (by norm_num)
        · have h1 : |β i| = 1 := le_antisymm (hβb i) (not_lt.mp h)
          have h2 := hβα i (mem_range.mp hi) h1
          have h3 : ε i = β i := by
            rcases abs_eq (zero_le_one) |>.mp h1 with h4 | h4
            · simp [hε, h2, h4]
            · simp [hε, h2, h4]
          simp [h3]
    _ = (((range m).filter (fun i => |β i| < 1)).card : ℝ) * (2 * L) := by
        rw [← sum_filter, sum_const, nsmul_eq_mul]
    _ ≤ (d : ℝ) * (2 * L) := by
        apply mul_le_mul_of_nonneg_right _ (by linarith)
        exact_mod_cast hβc
    _ = 2 * d * L := by ring
theorem sum_pairs (g : ℕ → E) (m : ℕ) :
    ∑ i ∈ range m, (g (2*i) + g (2*i+1)) = ∑ i ∈ range (2*m), g i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih, show 2*(m+1) = 2*m+1+1 by ring, sum_range_succ, sum_range_succ]
    abel
theorem sum_blocks (g : ℕ → E) (m k : ℕ) :
    ∑ t ∈ range (m*k), g t = ∑ i ∈ range m, ∑ j ∈ range k, g (i*k + j) := by
  induction m with
  | zero => simp
  | succ m ih => rw [show (m+1)*k = m*k + k by ring, sum_range_add, ih, sum_range_succ]
theorem sum_perm_range (n : ℕ) (f : ℕ → ℕ) (hmap : ∀ q < n, f q < n)
    (hinj : ∀ q1 q2, q1 < n → q2 < n → f q1 = f q2 → q1 = q2) (g : ℕ → E) :
    ∑ q ∈ range n, g (f q) = ∑ i ∈ range n, g i := by
  classical
  have hinj' : Set.InjOn f (range n : Set ℕ) := by
    intro a ha b hb h
    exact hinj a b (mem_range.mp ha) (mem_range.mp hb) h
  have himg : (range n).image f = range n := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨q, hq, rfl⟩ := mem_image.mp hx
      exact mem_range.mpr (hmap q (mem_range.mp hq))
    · rw [card_image_of_injOn hinj']
  rw [← sum_image (f := g) hinj', himg]
theorem transfer_step (k n : ℕ) (A : Fin k → ℕ → E) (L U V : ℝ) (hL0 : 0 ≤ L)
    (hAL : ∀ j i, ‖A j i‖ ≤ L)
    (hsum : ∑ j, ∑ i ∈ range n, A j i = 0)
    (hU : ∀ m ≤ n, ‖∑ j, ∑ i ∈ range m, A j i‖ ≤ U)
    (hV : ∀ w : ℕ → E, (∀ i, ‖w i‖ ≤ L) → ∀ N, ∃ ε : ℕ → ℝ, (∀ i, ε i = 1 ∨ ε i = -1) ∧
      ∀ m ≤ N, ‖∑ i ∈ range m, ε i • w i‖ ≤ V) :
    ∃ f : Fin k → ℕ → ℕ, (∀ j q, q < n → f j q < n) ∧
      (∀ j q1 q2, q1 < n → q2 < n → f j q1 = f j q2 → q1 = q2) ∧
      ∀ m ≤ n, ‖∑ j, ∑ q ∈ range m, A j (f j q)‖ ≤ U / 2 + V := by
  classical
  have hU0 : 0 ≤ U := (norm_nonneg _).trans (hU 0 (Nat.zero_le _))
  have hV0 : 0 ≤ V := by
    obtain ⟨ε, -, hε⟩ := hV (fun _ => 0) (fun _ => by simpa using hL0) 0
    simpa using hε 0 le_rfl
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨fun _ q => q, fun _ q h => h, fun _ _ _ _ _ h => h, fun m _ => ?_⟩
    simp only [Finset.univ_eq_empty, sum_empty, norm_zero]
    linarith
  set p := n / 2 with hp
  set B : Fin k → ℕ → E := fun j i => (1/2 : ℝ) • (A j (2*i) - A j (2*i+1)) with hB
  have hBL : ∀ j i, ‖B j i‖ ≤ L := by
    intro j i
    simp only [hB, norm_smul]
    have := norm_sub_le (A j (2*i)) (A j (2*i+1))
    have h1 := hAL j (2*i); have h2 := hAL j (2*i+1)
    rw [Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    linarith
  set w : ℕ → E := fun t => B ⟨t % k, Nat.mod_lt t hk⟩ (t / k) with hw
  obtain ⟨ε, hε, hεV⟩ := hV w (fun t => hBL _ _) (p * k)
  set e : Fin k → ℕ → ℝ := fun j i => ε (i * k + j) with he
  have he1 : ∀ j i, e j i = 1 ∨ e j i = -1 := fun j i => hε _
  have hsign : ∀ m ≤ p, ‖∑ j, ∑ i ∈ range m, e j i • B j i‖ ≤ V := by
    intro m hm
    have hrw : ∑ j, ∑ i ∈ range m, e j i • B j i = ∑ t ∈ range (m*k), ε t • w t := by
      rw [sum_blocks, Finset.sum_comm]
      refine sum_congr rfl (fun i _ => ?_)
      rw [← Fin.sum_univ_eq_sum_range (fun j => ε (i * k + j) • w (i * k + j)) k]
      refine sum_congr rfl (fun j _ => ?_)
      have h1 : (i * k + (j : ℕ)) % k = j := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]
      have h2 : (i * k + (j : ℕ)) / k = i := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt j.2, zero_add]
      simp only [hw, he]
      congr 2
      · exact Fin.ext h1.symm
      · exact h2.symm
    rw [hrw]
    exact hεV _ (Nat.mul_le_mul_right _ hm)
  set c : Fin k → ℕ → ℕ := fun j i => if 0 < e j i then 0 else 1 with hc
  have hc1 : ∀ j i, c j i ≤ 1 := fun j i => by simp only [hc]; split_ifs <;> omega
  set f : Fin k → ℕ → ℕ := fun j q => if q < p then 2*q + c j q
    else if n - p ≤ q then 2*(n-1-q) + 1 - c j (n-1-q) else n - 1 with hf
  have hmap : ∀ j q, q < n → f j q < n := by
    intro j q hq
    have := hc1 j q; have := hc1 j (n-1-q)
    simp only [hf]
    split_ifs <;> omega
  have hinj : ∀ j q1 q2, q1 < n → q2 < n → f j q1 = f j q2 → q1 = q2 := by
    intro j q1 q2 h1 h2 heq
    have a1 := hc1 j q1; have a2 := hc1 j q2
    have a3 := hc1 j (n-1-q1); have a4 := hc1 j (n-1-q2)
    simp only [hf] at heq
    split_ifs at heq with g1 g2 g3 g4 g5 g6 g7 g8 <;> try omega
    · have hq : q1 = n - 1 - q2 := by omega
      have : c j q1 = c j (n-1-q2) := by rw [hq]
      omega
    · have hq : q2 = n - 1 - q1 := by omega
      have : c j q2 = c j (n-1-q1) := by rw [hq]
      omega
  have hfront : ∀ j q, q < p →
      A j (f j q) = (1/2 : ℝ) • (A j (2*q) + A j (2*q+1)) + e j q • B j q := by
    intro j q hq
    have hfq : f j q = 2*q + c j q := by simp only [hf, if_pos hq]
    rw [hfq]
    rcases he1 j q with h | h
    · have : c j q = 0 := by simp [hc, h]
      rw [this, h, add_zero]; simp only [hB]; module
    · have : c j q = 1 := by simp [hc, h]
      rw [this, h]; simp only [hB]; module
  have hback : ∀ j i, i < p → p < n - 1 - i + 1 →
      A j (f j (n-1-i)) = (1/2 : ℝ) • (A j (2*i) + A j (2*i+1)) - e j i • B j i := by
    intro j i hi hgt
    have hn : n - 1 - i < n := by omega
    have hfq : f j (n-1-i) = 2*i + 1 - c j i := by
      have h1 : ¬ (n - 1 - i < p) := by omega
      have h2 : n - p ≤ n - 1 - i := by omega
      have h3 : n - 1 - (n - 1 - i) = i := by omega
      simp only [hf, if_neg h1, if_pos h2, h3]
    rw [hfq]
    rcases he1 j i with h | h
    · have : c j i = 0 := by simp [hc, h]
      rw [this, h, Nat.sub_zero]; simp only [hB]; module
    · have : c j i = 1 := by simp [hc, h]
      rw [this, h, Nat.add_sub_cancel]; simp only [hB]; module
  refine ⟨f, hmap, hinj, ?_⟩
  intro m hm
  by_cases hmp : m ≤ p
  · have hrow : ∀ j, ∑ q ∈ range m, A j (f j q) =
        (1/2 : ℝ) • ∑ i ∈ range (2*m), A j i + ∑ i ∈ range m, e j i • B j i := by
      intro j
      rw [← sum_pairs, smul_sum, ← sum_add_distrib]
      exact sum_congr rfl (fun q hq => hfront j q (by have := mem_range.mp hq; omega))
    simp only [hrow, sum_add_distrib, ← smul_sum]
    calc ‖(1/2 : ℝ) • ∑ j, ∑ i ∈ range (2*m), A j i + ∑ j, ∑ i ∈ range m, e j i • B j i‖
        ≤ ‖(1/2 : ℝ) • ∑ j, ∑ i ∈ range (2*m), A j i‖ + ‖∑ j, ∑ i ∈ range m, e j i • B j i‖ :=
          norm_add_le _ _
      _ ≤ (1/2) * U + V := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
          gcongr
          · exact hU _ (by omega)
          · exact hsign m hmp
      _ = U / 2 + V := by ring
  · push Not at hmp
    have hrow : ∀ j, ∑ q ∈ range m, A j (f j q) = ∑ i ∈ range n, A j i -
        ((1/2 : ℝ) • ∑ i ∈ range (2*(n-m)), A j i - ∑ i ∈ range (n-m), e j i • B j i) := by
      intro j
      have hsplit := sum_range_add_sum_Ico (fun q => A j (f j q)) hm
      rw [sum_perm_range n (f j) (hmap j) (hinj j)] at hsplit
      have hT : ∑ q ∈ Ico m n, A j (f j q) = (1/2 : ℝ) • ∑ i ∈ range (2*(n-m)), A j i -
          ∑ i ∈ range (n-m), e j i • B j i := by
        rw [sum_Ico_eq_sum_range, ← sum_range_reflect]
        rw [← sum_pairs, smul_sum, ← sum_sub_distrib]
        refine sum_congr rfl (fun i hi => ?_)
        have hi' := mem_range.mp hi
        have h1 : m + (n - m - 1 - i) = n - 1 - i := by omega
        rw [h1]
        exact hback j i (by omega) (by omega)
      rw [← hsplit, hT]
      abel
    simp only [hrow, sum_sub_distrib, hsum, ← smul_sum, zero_sub, norm_neg]
    calc ‖(1/2 : ℝ) • ∑ j, ∑ i ∈ range (2*(n-m)), A j i - ∑ j, ∑ i ∈ range (n-m), e j i • B j i‖
        ≤ ‖(1/2 : ℝ) • ∑ j, ∑ i ∈ range (2*(n-m)), A j i‖ +
          ‖∑ j, ∑ i ∈ range (n-m), e j i • B j i‖ := norm_sub_le _ _
      _ ≤ (1/2) * U + V := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
          gcongr
          · exact hU _ (by omega)
          · exact hsign _ (by omega)
      _ = U / 2 + V := by ring
def Rearr (n k : ℕ) (A A' : Fin k → ℕ → E) : Prop :=
  ∀ j, ∃ g : ℕ → ℕ, (∀ q < n, g q < n) ∧ (∀ q1 q2, q1 < n → q2 < n → g q1 = g q2 → q1 = q2) ∧
    ∀ q < n, A' j q = A j (g q)
theorem iterate (k n : ℕ) (A : Fin k → ℕ → E) (L U0 V : ℝ) (hL0 : 0 ≤ L)
    (hAL : ∀ j i, ‖A j i‖ ≤ L) (hsum : ∑ j, ∑ i ∈ range n, A j i = 0)
    (hU0 : ∀ m ≤ n, ‖∑ j, ∑ i ∈ range m, A j i‖ ≤ U0)
    (hV : ∀ w : ℕ → E, (∀ i, ‖w i‖ ≤ L) → ∀ N, ∃ ε : ℕ → ℝ, (∀ i, ε i = 1 ∨ ε i = -1) ∧
      ∀ m ≤ N, ‖∑ i ∈ range m, ε i • w i‖ ≤ V) (hV0 : 0 ≤ V) :
    ∀ t : ℕ, ∃ A' : Fin k → ℕ → E, Rearr n k A A' ∧ (∀ j i, ‖A' j i‖ ≤ L) ∧
      (∑ j, ∑ i ∈ range n, A' j i = 0) ∧
      ∀ m ≤ n, ‖∑ j, ∑ i ∈ range m, A' j i‖ ≤ U0 / 2 ^ t + 2 * V := by
  intro t
  induction t with
  | zero =>
    refine ⟨A, fun j => ⟨id, fun q h => h, fun _ _ _ _ h => h, fun _ _ => rfl⟩, hAL, hsum, ?_⟩
    intro m hm
    have := hU0 m hm
    simp only [pow_zero, div_one]
    linarith
  | succ t ih =>
    obtain ⟨A', hR, hL', hs', hb'⟩ := ih
    obtain ⟨f, hmap, hinj, hbnd⟩ :=
      transfer_step k n A' L (U0 / 2 ^ t + 2 * V) V hL0 hL' hs' hb' hV
    refine ⟨fun j q => A' j (f j q), ?_, fun j i => hL' _ _, ?_, ?_⟩
    · intro j
      obtain ⟨g, hg1, hg2, hg3⟩ := hR j
      refine ⟨fun q => g (f j q), fun q hq => hg1 _ (hmap j q hq),
        fun q1 q2 h1 h2 h => hinj j q1 q2 h1 h2 (hg2 _ _ (hmap j _ h1) (hmap j _ h2) h),
        fun q hq => hg3 _ (hmap j q hq)⟩
    · simp only
      rw [← hs']
      exact sum_congr rfl (fun j _ => sum_perm_range n (f j) (hmap j) (hinj j) (A' j))
    · intro m hm
      have := hbnd m hm
      have h2 : U0 / 2 ^ (t+1) = (U0 / 2 ^ t) / 2 := by rw [pow_succ, div_div]
      rw [h2]
      linarith
theorem sum_fin_filter (n m : ℕ) (hm : m ≤ n) (F : Fin n → E) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < m), F i =
      ∑ q ∈ range m, (if h : q < n then F ⟨q, h⟩ else 0) := by
  classical
  rw [sum_filter]
  have hr : range m = (range n).filter (fun q => q < m) := by
    ext q; simp only [mem_range, mem_filter]; omega
  rw [hr, sum_filter, ← Fin.sum_univ_eq_sum_range
    (fun q => if q < m then (if h : q < n then F ⟨q, h⟩ else 0) else 0) n]
  refine sum_congr rfl (fun i _ => ?_)
  simp [i.2]
end FourBlockIP.FPT.L5.K2
namespace FourBlockIP.FPT.L5
open FourBlockIP.FPT.L5.K2 in
theorem colorful_steinitz (d k n : ℕ) (a : Fin k → Fin n → (Fin d → ℝ)) (L : ℝ) (hL0 : 0 ≤ L)
    (hL : ∀ j i, ‖a j i‖ ≤ L) (hsum : ∑ j, ∑ i, a j i = 0) :
    ∃ π : Fin k → Equiv.Perm (Fin n), ∀ m : ℕ, m ≤ n →
      ‖∑ j, ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < m), a j (π j i)‖ ≤
        (4 * d + 1 : ℝ) * L := by
  classical
  set A : Fin k → ℕ → (Fin d → ℝ) := fun j i => if h : i < n then a j ⟨i, h⟩ else 0 with hA
  have hAL : ∀ j i, ‖A j i‖ ≤ L := by
    intro j i; simp only [hA]; split_ifs
    · exact hL _ _
    · simpa using hL0
  have hAsum : ∑ j, ∑ i ∈ range n, A j i = 0 := by
    rw [← hsum]
    refine sum_congr rfl (fun j _ => ?_)
    rw [← Fin.sum_univ_eq_sum_range (fun i => A j i) n]
    refine sum_congr rfl (fun i _ => ?_)
    simp [hA, i.2]
  have hU0 : ∀ m ≤ n, ‖∑ j, ∑ i ∈ range m, A j i‖ ≤ (k * n : ℝ) * L := by
    intro m hm
    calc ‖∑ j, ∑ i ∈ range m, A j i‖ ≤ ∑ j : Fin k, ∑ i ∈ range m, ‖A j i‖ := by
          refine (norm_sum_le _ _).trans (sum_le_sum (fun j _ => norm_sum_le _ _))
      _ ≤ ∑ j : Fin k, ∑ i ∈ range m, L := sum_le_sum (fun j _ => sum_le_sum (fun i _ => hAL j i))
      _ = (k * m : ℝ) * L := by simp; ring
      _ ≤ (k * n : ℝ) * L := by
          apply mul_le_mul_of_nonneg_right _ hL0
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact_mod_cast hm
  have hdim : Module.finrank ℝ (Fin d → ℝ) = d := Module.finrank_fin_fun ℝ
  have hV : ∀ w : ℕ → (Fin d → ℝ), (∀ i, ‖w i‖ ≤ L) → ∀ N, ∃ ε : ℕ → ℝ,
      (∀ i, ε i = 1 ∨ ε i = -1) ∧ ∀ m ≤ N, ‖∑ i ∈ range m, ε i • w i‖ ≤ 2 * d * L :=
    fun w hw N => signs d hdim w L hw N
  obtain ⟨A', hR, -, -, hb⟩ := iterate k n A L ((k * n : ℝ) * L) (2 * d * L) hL0 hAL hAsum hU0
    hV (by positivity) (k * n)
  choose g hg1 hg2 hg3 using hR
  let σ : Fin k → Fin n → Fin n := fun j q => ⟨g j q, hg1 j q q.2⟩
  have hσinj : ∀ j, Function.Injective (σ j) := by
    intro j q1 q2 h
    exact Fin.ext (hg2 j q1 q2 q1.2 q2.2 (congrArg Fin.val h))
  refine ⟨fun j => Equiv.ofBijective (σ j) (Finite.injective_iff_bijective.mp (hσinj j)), ?_⟩
  intro m hm
  have hrow : ∀ j, ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < m),
      a j (Equiv.ofBijective (σ j) (Finite.injective_iff_bijective.mp (hσinj j)) i) =
      ∑ q ∈ range m, A' j q := by
    intro j
    rw [sum_fin_filter n m hm]
    refine sum_congr rfl (fun q hq => ?_)
    have hqn : q < n := lt_of_lt_of_le (mem_range.mp hq) hm
    rw [dif_pos hqn, hg3 j q hqn]
    simp [hA, σ, hg1 j q hqn]
  simp only [hrow]
  refine (hb m hm).trans ?_
  have hkn : (k * n : ℝ) * L / 2 ^ (k * n) ≤ L := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : ((k * n : ℕ) : ℝ) ≤ (2 : ℝ) ^ (k * n) := by
      exact_mod_cast (Nat.lt_two_pow_self (n := k * n)).le
    push_cast at h1
    nlinarith
  linarith
end FourBlockIP.FPT.L5
theorem solution (d k n : ℕ) (a : Fin k → Fin n → (Fin d → ℝ)) (L : ℝ) (hL0 : 0 ≤ L)
    (hL : ∀ j i, ‖a j i‖ ≤ L) (hsum : ∑ j, ∑ i, a j i = 0) :
    ∃ π : Fin k → Equiv.Perm (Fin n), ∀ m : ℕ, m ≤ n →
      ‖∑ j, ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < m), a j (π j i)‖ ≤
        (4 * d + 1 : ℝ) * L :=
  FourBlockIP.FPT.L5.colorful_steinitz d k n a L hL0 hL hsum
