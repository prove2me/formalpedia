-- Prove2me | solution 1 for CoordBoundaries.Throughput.global_job_rounding
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:07:01.481115+00:00
-- url     : https://prove2.me/submissions/fda19d4d-6b54-45da-b80b-2095afc218f8

import Mathlib
import Definitions.hex_81.hex_77.Def_CoordBoundaries_Throughput_GlobalRounding

open Classical
namespace CoordBoundaries.Throughput
namespace GR
variable {I : Instance}
theorem filter_hi_le (P : Partition I.T) (B : Fin P.len) (t : ℕ) (h1 : P.lo B ≤ t)
    (h2 : t < P.hi B) :
    (Finset.univ.filter fun k : Fin P.len => P.hi k ≤ t) = Finset.Iio B := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
  constructor
  · intro hk
    by_contra hc
    push Not at hc
    have hc' : B.val ≤ k.val := hc
    have : P.hi B ≤ P.hi k := P.pt_mono.monotone ((Fin.le_iff_val_le_val).2 (by rw [Fin.val_succ, Fin.val_succ]; omega))
    omega
  · intro hk
    have hk' : k.val < B.val := hk
    have : P.hi k ≤ P.lo B := P.pt_mono.monotone ((Fin.le_iff_val_le_val).2 (by rw [Fin.val_succ, Fin.val_castSucc]; omega))
    omega
theorem filter_hi_lt (P : Partition I.T) (B : Fin P.len) (t : ℕ) (h1 : P.lo B < t)
    (h2 : t ≤ P.hi B) :
    (Finset.univ.filter fun k : Fin P.len => P.hi k < t) = Finset.Iio B := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
  constructor
  · intro hk
    by_contra hc
    push Not at hc
    have hc' : B.val ≤ k.val := hc
    have : P.hi B ≤ P.hi k := P.pt_mono.monotone ((Fin.le_iff_val_le_val).2 (by rw [Fin.val_succ, Fin.val_succ]; omega))
    omega
  · intro hk
    have hk' : k.val < B.val := hk
    have : P.hi k ≤ P.lo B := P.pt_mono.monotone ((Fin.le_iff_val_le_val).2 (by rw [Fin.val_succ, Fin.val_castSucc]; omega))
    omega
theorem BL_eq (P : Partition I.T) (B : Fin P.len) (j : Fin I.n) (h1 : P.lo B ≤ I.r j)
    (h2 : I.r j < P.hi B) : P.BL j = B := by
  unfold Partition.BL; rw [filter_hi_le P B _ h1 h2]; simp
theorem BR_eq (P : Partition I.T) (B : Fin P.len) (j : Fin I.n) (h1 : P.lo B < I.d j)
    (h2 : I.d j ≤ P.hi B) : P.BR j = B := by
  unfold Partition.BR; rw [filter_hi_lt P B _ h1 h2]; simp
theorem global_not_both (P : Partition I.T) (B : Fin P.len) (j : Fin I.n) (hg : P.IsGlobal j)
    (h1 : P.lo B ≤ I.r j) (h2 : I.r j < P.hi B) (h3 : P.lo B < I.d j) (h4 : I.d j ≤ P.hi B) :
    False := hg (by rw [BL_eq P B j h1 h2, BR_eq P B j h3 h4])
theorem lo_lt_hi (P : Partition I.T) (B : Fin P.len) : P.lo B < P.hi B :=
  P.pt_mono ((Fin.lt_def).2 (by rw [Fin.val_succ, Fin.val_castSucc]; omega))
theorem hi_le_lo (P : Partition I.T) (B B' : Fin P.len) (h : B < B') : P.hi B ≤ P.lo B' :=
  have h' : B.val < B'.val := h
  P.pt_mono.monotone ((Fin.le_iff_val_le_val).2 (by rw [Fin.val_succ, Fin.val_castSucc]; omega))
theorem hi_le_T (P : Partition I.T) (B : Fin P.len) : P.hi B ≤ I.T := by
  have := P.pt_mono.monotone (Fin.le_last B.succ)
  unfold Partition.hi; exact this.trans P.pt_last.le
variable {P : Partition I.T} {K : ℕ} (s : ConfigSol I P K)
theorem store_some_iff (B : Fin P.len) (C : Finset (Fin I.n)) (hC : C ∈ P.configs K B)
    (j : Fin I.n) : (s.store B C j).isSome ↔ j ∈ C := by
  have h := (s.store_ok B C hC).2.1
  constructor
  · intro hs; rw [← h]; simp [scheduled, hs]
  · intro hj; rw [← h] at hj; simpa [scheduled] using hj
theorem store_exec (B : Fin P.len) (C : Finset (Fin I.n)) (hC : C ∈ P.configs K B)
    (j : Fin I.n) (i : Fin I.m) (S : ℝ) (h : s.store B C j = some (i, S)) :
    (P.lo B : ℝ) ≤ S ∧ S + I.p j ≤ P.hi B ∧ (I.r j : ℝ) ≤ S ∧ S + I.p j ≤ I.d j := by
  have hw := s.store_ok B C hC
  have h1 := hw.2.2 j i S h
  have h2 := hw.1.1 j i S h
  exact ⟨h1.1, h1.2, h2.1, h2.2⟩
theorem ind_sum (B : Fin P.len) (C : Finset (Fin I.n)) (hC : C ∈ P.configs K B) (j : Fin I.n) :
    (∑ i : Fin I.m, (if ∃ S : ℝ, s.store B C j = some (i, S) then (1:ℝ) else 0)) =
      if j ∈ C then 1 else 0 := by
  have hiff := store_some_iff s B C hC j
  rcases hst : s.store B C j with _ | ⟨i0, S0⟩
  · rw [hst] at hiff
    have : j ∉ C := fun h => by simpa using hiff.2 h
    simp [this]
  · rw [hst] at hiff
    have : j ∈ C := hiff.1 rfl
    simp only [this, if_true]
    rw [Finset.sum_eq_single i0]
    · simp
    · intro b _ hb; simp only [Option.some.injEq, Prod.mk.injEq]; rw [if_neg]; rintro ⟨S, h, _⟩; exact hb h.symm
    · simp
theorem ymach_nonneg (j : Fin I.n) (B : Fin P.len) (i : Fin I.m) : 0 ≤ s.ymach j B i :=
  Finset.sum_nonneg fun C _ => mul_nonneg (s.x_nonneg B C) (by split_ifs <;> norm_num)
theorem sum_ymach (j : Fin I.n) (B : Fin P.len) : ∑ i, s.ymach j B i = s.y j B := by
  unfold ConfigSol.ymach ConfigSol.y
  rw [Finset.sum_comm]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro C hC
  rw [← Finset.mul_sum, ind_sum s B C hC j]
  split_ifs <;> simp
theorem y_nonneg (j : Fin I.n) (k : Fin P.len) : 0 ≤ s.y j k :=
  Finset.sum_nonneg fun C _ => s.x_nonneg k C
theorem sum_sum_ymach (j : Fin I.n) : ∑ B, ∑ i, s.ymach j B i = s.yj j := by
  unfold ConfigSol.yj; exact Finset.sum_congr rfl fun B _ => sum_ymach s j B
theorem yj_le_one (j : Fin I.n) : s.yj j ≤ 1 := s.job_le j
theorem yj_nonneg (j : Fin I.n) : 0 ≤ s.yj j := Finset.sum_nonneg fun k _ => y_nonneg s j k
theorem eta_pos (q : ℕ) (hq : 100 ≤ q) : 0 < eta q := by
  unfold eta; have : (100:ℝ) ≤ q := by exact_mod_cast hq
  positivity
theorem eta_le (q : ℕ) (hq : 100 ≤ q) : eta q ≤ 1 / 100 := by
  unfold eta; have : (100:ℝ) ≤ q := by exact_mod_cast hq
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
theorem asgProb_nonneg (q : ℕ) (hq : 100 ≤ q) (j : Fin I.n) (o : Option (Fin P.len × Fin I.m)) :
    0 ≤ s.asgProb q j o := by
  have he := eta_le q hq; have he0 := eta_pos q hq
  rcases o with _ | ⟨B, i⟩
  · simp only [ConfigSol.asgProb]
    split_ifs
    · rw [sum_sum_ymach]; have := yj_le_one s j; have := yj_nonneg s j; nlinarith
    · norm_num
  · simp only [ConfigSol.asgProb]
    split_ifs
    · exact mul_nonneg (by linarith) (ymach_nonneg s j B i)
    · exact le_refl 0
theorem asgProb_sum (q : ℕ) (j : Fin I.n) : ∑ o, s.asgProb q j o = 1 := by
  rw [Fintype.sum_option]
  simp only [ConfigSol.asgProb]
  rw [Fintype.sum_prod_type]
  split_ifs
  · rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]; ring
  · simp
theorem law_prod (q : ℕ) (g : Fin I.n → Option (Fin P.len × Fin I.m) → ℝ) :
    ∑ α : Assign I P, s.asgLaw q α * ∏ j, g j (α j) = ∏ j, ∑ o, s.asgProb q j o * g j o := by
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl; intro α _
  unfold ConfigSol.asgLaw; rw [← Finset.prod_mul_distrib]
theorem law_nonneg (q : ℕ) (hq : 100 ≤ q) (α : Assign I P) : 0 ≤ s.asgLaw q α :=
  Finset.prod_nonneg fun j _ => asgProb_nonneg s q hq j _
theorem law_ind (q : ℕ) (j : Fin I.n) (o : Option (Fin P.len × Fin I.m)) :
    ∑ α : Assign I P, s.asgLaw q α * (if α j = o then (1:ℝ) else 0) = s.asgProb q j o := by
  have := law_prod s q (fun k o' => if k = j then (if o' = o then 1 else 0) else 1)
  have h2 : ∀ α : Assign I P, (∏ k, (fun k o' => if k = j then (if o' = o then (1:ℝ) else 0) else 1) k (α k))
      = if α j = o then 1 else 0 := by
    intro α; rw [Finset.prod_eq_single j]; · simp
    · intro b _ hb; simp [hb]
    · simp
  simp_rw [h2] at this; rw [this, Finset.prod_eq_single j]
  · simp
  · intro b _ hb; simp only [hb, if_false, mul_one]; exact asgProb_sum s q b
  · simp
theorem law_ne_zero (q : ℕ) (α : Assign I P) (h : s.asgLaw q α ≠ 0) (j : Fin I.n) :
    s.asgProb q j (α j) ≠ 0 := by
  intro h0; apply h; unfold ConfigSol.asgLaw
  exact Finset.prod_eq_zero (Finset.mem_univ j) h0
theorem pos_exec (q : ℕ) (j : Fin I.n) (B : Fin P.len) (i : Fin I.m)
    (h : s.asgProb q j (some (B, i)) ≠ 0) :
    P.IsGlobal j ∧ ∃ C ∈ P.configs K B, ∃ S : ℝ, s.store B C j = some (i, S) := by
  simp only [ConfigSol.asgProb] at h
  split_ifs at h with hg
  · refine ⟨hg, ?_⟩
    have hy : s.ymach j B i ≠ 0 := fun h0 => h (by rw [h0, mul_zero])
    unfold ConfigSol.ymach at hy
    obtain ⟨C, hC, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
    refine ⟨C, hC, ?_⟩
    by_contra hc; apply hne; rw [if_neg hc, mul_zero]
  · exact absurd rfl h
end GR
end CoordBoundaries.Throughput
open Classical
namespace CoordBoundaries.Throughput
namespace GR
theorem pack_sum {ι : Type*} (A : Finset ι) (S w : ι → ℝ) (hw : ∀ k ∈ A, 0 ≤ w k)
    (u ℓ : ℝ) (hℓ : 0 ≤ ℓ) (hin : ∀ k ∈ A, u ≤ S k ∧ S k + w k ≤ u + ℓ)
    (hdisj : ∀ k ∈ A, ∀ k' ∈ A, k ≠ k' → S k + w k ≤ S k' ∨ S k' + w k' ≤ S k) :
    ∑ k ∈ A, w k ≤ ℓ := by
  have hd : (A : Set ι).PairwiseDisjoint (fun k => Set.Ico (S k) (S k + w k)) := by
    intro k hk k' hk' hne
    refine Set.disjoint_left.2 (fun x hx hx' => ?_)
    rcases hdisj k hk k' hk' hne with h | h
    · linarith [hx.2, hx'.1]
    · linarith [hx.1, hx'.2]
  have hmeas := MeasureTheory.measure_biUnion_finset (μ := MeasureTheory.volume) hd
    (fun k _ => measurableSet_Ico)
  have hsub : (⋃ k ∈ A, Set.Ico (S k) (S k + w k)) ⊆ Set.Ico u (u + ℓ) := by
    intro x hx
    simp only [Set.mem_iUnion] at hx
    obtain ⟨k, hk, hx⟩ := hx
    have := hin k hk
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hle := MeasureTheory.measure_mono (μ := MeasureTheory.volume) hsub
  rw [hmeas] at hle
  simp only [Real.volume_Ico, add_sub_cancel_left] at hle
  rw [← ENNReal.ofReal_sum_of_nonneg hw] at hle
  exact (ENNReal.ofReal_le_ofReal_iff hℓ).1 hle
variable {I : Instance} {P : Partition I.T} {K : ℕ} (s : ConfigSol I P K)
noncomputable def stS (B : Fin P.len) (C : Finset (Fin I.n)) (j : Fin I.n) : ℝ :=
  ((s.store B C j).map Prod.snd).getD 0
theorem stS_eq (B : Fin P.len) (C : Finset (Fin I.n)) (j : Fin I.n) (i : Fin I.m) (S : ℝ)
    (h : s.store B C j = some (i, S)) : stS s B C j = S := by
  unfold stS; rw [h]; rfl
theorem store_disj (B : Fin P.len) (C : Finset (Fin I.n)) (hC : C ∈ P.configs K B)
    (i : Fin I.m) (j k : Fin I.n) (hjk : j ≠ k) (S S' : ℝ)
    (hj : s.store B C j = some (i, S)) (hk : s.store B C k = some (i, S')) :
    S + I.p j ≤ S' ∨ S' + I.p k ≤ S :=
  (s.store_ok B C hC).1.2 j k i S S' hjk hj hk
theorem store_pack (B : Fin P.len) (C : Finset (Fin I.n)) (hC : C ∈ P.configs K B)
    (i : Fin I.m) (A : Finset (Fin I.n))
    (hA : ∀ j ∈ A, ∃ S : ℝ, s.store B C j = some (i, S)) (u ℓ : ℝ) (hℓ : 0 ≤ ℓ)
    (hin : ∀ j ∈ A, ∀ S : ℝ, s.store B C j = some (i, S) → u ≤ S ∧ S + I.p j ≤ u + ℓ) :
    ∑ j ∈ A, (I.p j : ℝ) ≤ ℓ := by
  apply pack_sum A (stS s B C) (fun j => (I.p j : ℝ)) (fun _ _ => by positivity) u ℓ hℓ
  · intro j hj; obtain ⟨S, hS⟩ := hA j hj; rw [stS_eq s B C j i S hS]; exact hin j hj S hS
  · intro j hj k hk hne
    obtain ⟨S, hS⟩ := hA j hj; obtain ⟨S', hS'⟩ := hA k hk
    rw [stS_eq s B C j i S hS, stS_eq s B C k i S' hS']
    exact store_disj s B C hC i j k hne S S' hS hS'
theorem eta4_pos (q : ℕ) (hq : 100 ≤ q) : 0 < eta q ^ 4 := pow_pos (eta_pos q hq) 4
theorem long_count (hI : I.Valid) (q : ℕ) (hq : 100 ≤ q) (B : Fin P.len) (C : Finset (Fin I.n))
    (hC : C ∈ P.configs K B) (i : Fin I.m) :
    ((Finset.univ.filter (fun j => P.IsGlobal j ∧ eta q ^ 4 * P.usableLen j B < I.p j ∧
        ∃ S : ℝ, s.store B C j = some (i, S))).card : ℝ) ≤
      4 * ((Nat.log 2 I.T : ℝ) + 1) / eta q ^ 4 := by
  set A := Finset.univ.filter (fun j => P.IsGlobal j ∧ eta q ^ 4 * P.usableLen j B < I.p j ∧
        ∃ S : ℝ, s.store B C j = some (i, S)) with hAdef
  set L := Nat.log 2 I.T
  have he4 := eta4_pos q hq
  have mem : ∀ j ∈ A, P.IsGlobal j ∧ eta q ^ 4 * P.usableLen j B < I.p j ∧
      ∃ S : ℝ, s.store B C j = some (i, S) := fun j hj => (Finset.mem_filter.1 hj).2
  have hmaps : ∀ j ∈ A, Nat.log 2 (I.p j) ∈ Finset.range (L + 1) := by
    intro j hj
    obtain ⟨_, _, S, hS⟩ := mem j hj
    obtain ⟨h1, h2, _, _⟩ := store_exec s B C hC j i S hS
    have hlo : (0:ℝ) ≤ P.lo B := by positivity
    have hT : (P.hi B : ℝ) ≤ I.T := by exact_mod_cast hi_le_T P B
    have : (I.p j : ℝ) ≤ I.T := by linarith
    have : I.p j ≤ I.T := by exact_mod_cast this
    exact Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.log_mono_right this))
  have hcard := Finset.card_eq_sum_card_fiberwise hmaps
  have side_bound : ∀ h : ℕ, ∀ side : Bool,
      (((A.filter fun j => Nat.log 2 (I.p j) = h).filter
          (fun j => (decide (I.r j ≤ P.lo B)) = side)).card : ℝ) ≤ 2 / eta q ^ 4 := by
    intro h side
    set F := (A.filter fun j => Nat.log 2 (I.p j) = h).filter
          (fun j => (decide (I.r j ≤ P.lo B)) = side)
    have hF : ∀ j ∈ F, j ∈ A ∧ Nat.log 2 (I.p j) = h ∧ (decide (I.r j ≤ P.lo B)) = side := by
      intro j hj; simp only [F, Finset.mem_filter] at hj; exact ⟨hj.1.1, hj.1.2, hj.2⟩
    have hp : ∀ j ∈ F, (2:ℝ) ^ h ≤ I.p j ∧ (I.p j : ℝ) < 2 ^ (h + 1) := by
      intro j hj
      obtain ⟨hjA, hl, _⟩ := hF j hj
      have hp0 : I.p j ≠ 0 := (Nat.pos_of_ne_zero (by have := (hI j).1; omega)).ne'
      rw [← hl]
      constructor
      · exact_mod_cast Nat.pow_log_le_self 2 hp0
      · exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) (I.p j)
    set ℓ : ℝ := 2 ^ (h + 1) / eta q ^ 4
    have hℓ : 0 ≤ ℓ := by positivity
    have hsum : ∑ j ∈ F, (I.p j : ℝ) ≤ ℓ := by
      cases side
      ·
        apply store_pack s B C hC i F (fun j hj => (mem j (hF j hj).1).2.2) (P.hi B - ℓ) ℓ hℓ
        intro j hj S hS
        obtain ⟨hjA, _, hsd⟩ := hF j hj
        obtain ⟨hg, hlong, _⟩ := mem j hjA
        obtain ⟨h1, h2, h3, h4⟩ := store_exec s B C hC j i S hS
        have hr : P.lo B < I.r j := by simpa using hsd
        have hrd := (hI j).2
        have hdhi : P.hi B < I.d j := by
          by_contra hc; push Not at hc
          have hrhi : (I.r j : ℝ) < P.hi B := by
            have : (0:ℝ) < I.p j := by exact_mod_cast (hI j).1
            linarith
          exact global_not_both P B j hg hr.le (by exact_mod_cast hrhi) (by omega) hc
        have hus : (P.hi B : ℝ) - S ≤ P.usableLen j B := by
          unfold Partition.usableLen
          have e1 : (min (P.hi B) (I.d j) : ℝ) = P.hi B := by
            rw [min_eq_left]; exact_mod_cast hdhi.le
          have e2 : (max (P.lo B) (I.r j) : ℝ) = I.r j := by
            rw [max_eq_right]; exact_mod_cast hr.le
          rw [e1, e2]; exact le_max_of_le_right (by linarith)
        have hpj := (hp j hj).2
        have : (P.hi B : ℝ) - S < ℓ := by
          have h5 : eta q ^ 4 * ((P.hi B : ℝ) - S) < 2 ^ (h + 1) := by
            calc eta q ^ 4 * ((P.hi B : ℝ) - S) ≤ eta q ^ 4 * P.usableLen j B :=
                  mul_le_mul_of_nonneg_left hus he4.le
              _ < I.p j := hlong
              _ < 2 ^ (h + 1) := hpj
          simp only [ℓ]; rw [lt_div_iff₀ he4]; linarith
        constructor <;> linarith
      ·
        apply store_pack s B C hC i F (fun j hj => (mem j (hF j hj).1).2.2) (P.lo B) ℓ hℓ
        intro j hj S hS
        obtain ⟨hjA, _, hsd⟩ := hF j hj
        obtain ⟨hg, hlong, _⟩ := mem j hjA
        obtain ⟨h1, h2, h3, h4⟩ := store_exec s B C hC j i S hS
        have hr : I.r j ≤ P.lo B := by simpa using hsd
        have hus : S + I.p j - P.lo B ≤ P.usableLen j B := by
          unfold Partition.usableLen
          have e2 : (max (P.lo B) (I.r j) : ℝ) = P.lo B := by
            rw [max_eq_left]; exact_mod_cast hr
          rw [e2]; exact le_max_of_le_right (by
            have := le_min h2 h4
            linarith)
        have hpj := (hp j hj).2
        have : S + I.p j - P.lo B < ℓ := by
          have h5 : eta q ^ 4 * (S + I.p j - P.lo B) < 2 ^ (h + 1) := by
            calc eta q ^ 4 * (S + I.p j - P.lo B) ≤ eta q ^ 4 * P.usableLen j B :=
                  mul_le_mul_of_nonneg_left hus he4.le
              _ < I.p j := hlong
              _ < 2 ^ (h + 1) := hpj
          simp only [ℓ]; rw [lt_div_iff₀ he4]; linarith
        constructor <;> linarith
    have hlow : (F.card : ℝ) * 2 ^ h ≤ ∑ j ∈ F, (I.p j : ℝ) := by
      have := Finset.card_nsmul_le_sum F (fun j => (I.p j : ℝ)) (2 ^ h) (fun j hj => (hp j hj).1)
      simpa [nsmul_eq_mul] using this
    have h3 : (F.card : ℝ) * 2 ^ h ≤ 2 ^ (h + 1) / eta q ^ 4 := hlow.trans hsum
    rw [pow_succ, le_div_iff₀ he4] at h3
    have h2 : (0:ℝ) < 2 ^ h := by positivity
    rw [le_div_iff₀ he4]
    have : (F.card : ℝ) * eta q ^ 4 * 2 ^ h ≤ 2 * 2 ^ h := by linarith
    have := le_of_mul_le_mul_right this h2
    linarith
  have : (A.card : ℝ) ≤ ∑ h ∈ Finset.range (L + 1), (4 / eta q ^ 4) := by
    rw [hcard]; push_cast
    apply Finset.sum_le_sum; intro h _
    set fib := A.filter (fun j => Nat.log 2 (I.p j) = h)
    have e : fib.filter (fun j => ¬ (decide (I.r j ≤ P.lo B)) = true) =
        fib.filter (fun j => (decide (I.r j ≤ P.lo B)) = false) :=
      Finset.filter_congr (fun j _ => by simp)
    have hs := Finset.card_filter_add_card_filter_not (s := fib) (fun j => (decide (I.r j ≤ P.lo B)) = true)
    rw [e] at hs
    have hs' : (fib.card : ℝ) = (fib.filter (fun j => (decide (I.r j ≤ P.lo B)) = true)).card +
        (fib.filter (fun j => (decide (I.r j ≤ P.lo B)) = false)).card := by exact_mod_cast hs.symm
    rw [hs']
    have h1 : ((fib.filter (fun j => (decide (I.r j ≤ P.lo B)) = true)).card : ℝ) ≤ 2 / eta q ^ 4 :=
      side_bound h true
    have h2 : ((fib.filter (fun j => (decide (I.r j ≤ P.lo B)) = false)).card : ℝ) ≤ 2 / eta q ^ 4 :=
      side_bound h false
    have : (4:ℝ) / eta q ^ 4 = 2 / eta q ^ 4 + 2 / eta q ^ 4 := by ring
    linarith
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
  calc (A.card : ℝ) ≤ ((L + 1 : ℕ) : ℝ) * (4 / eta q ^ 4) := this
    _ = 4 * ((L : ℝ) + 1) / eta q ^ 4 := by push_cast; ring
end GR
end CoordBoundaries.Throughput
open Classical
namespace CoordBoundaries.Throughput
namespace GR
theorem numeric (η : ℝ) (h0 : 0 < η) (h1 : η ≤ 1 / 100) :
    Real.exp (-(η / 2) / η ^ 4 + η / 2 + (Real.exp (η / 2) - 1) * (1 - 2 * η) / η ^ 4) ≤ η := by
  set θ := η / 2 with hθ
  have hb := Real.abs_exp_sub_one_sub_id_le (x := θ) (by rw [abs_le]; constructor <;> linarith)
  have hexp : Real.exp θ - 1 ≤ θ + θ ^ 2 := by
    have := (abs_le.1 hb).2; linarith
  have h4 : 0 < η ^ 4 := by positivity
  set E := -θ / η ^ 4 + θ + (Real.exp θ - 1) * (1 - 2 * η) / η ^ 4
  have hE : E ≤ -1 / (2 * η ^ 2) := by
    have key : η ^ 4 * E ≤ -η ^ 2 / 2 := by
      have e1 : η ^ 4 * E = -θ + θ * η ^ 4 + (Real.exp θ - 1) * (1 - 2 * η) := by
        simp only [E]; field_simp
      rw [e1]
      have : (Real.exp θ - 1) * (1 - 2 * η) ≤ (θ + θ ^ 2) * (1 - 2 * η) :=
        mul_le_mul_of_nonneg_right hexp (by linarith)
      have h2 : η ^ 4 ≤ η ^ 2 := by
        have e : η ^ 4 = η ^ 2 * η ^ 2 := by ring
        have : η ^ 2 ≤ 1 := by nlinarith
        rw [e]; nlinarith [pow_pos h0 2]
      rw [hθ] at this ⊢
      nlinarith [pow_pos h0 2, pow_pos h0 3]
    have : E ≤ (-η ^ 2 / 2) / η ^ 4 := by rw [le_div_iff₀ h4]; linarith
    calc E ≤ (-η ^ 2 / 2) / η ^ 4 := this
      _ = -1 / (2 * η ^ 2) := by field_simp
  calc Real.exp E ≤ Real.exp (-1 / (2 * η ^ 2)) := Real.exp_le_exp.2 hE
    _ ≤ η := by
      have hx : 1 / η ≤ Real.exp (1 / (2 * η ^ 2)) := by
        have := Real.add_one_le_exp (1 / (2 * η ^ 2))
        have : 1 / η ≤ 1 / (2 * η ^ 2) := by
          rw [div_le_div_iff₀ h0 (by positivity)]; nlinarith
        linarith
      rw [show -1 / (2 * η ^ 2) = -(1 / (2 * η ^ 2)) by ring, Real.exp_neg]
      rw [inv_le_comm₀ (Real.exp_pos _) h0]
      rwa [one_div] at hx
theorem exp_convex_bound (θ t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.exp (θ * t) - 1 ≤ t * (Real.exp θ - 1) := by
  have := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ θ) (by linarith : 0 ≤ 1 - t) ht0
    (by ring : 1 - t + t = 1)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at this
  rw [mul_comm] at this
  linarith
variable {I : Instance} {P : Partition I.T} {K : ℕ} (s : ConfigSol I P K)
theorem test_fail (q : ℕ) (hq : 100 ≤ q) (j : Fin I.n) (B : Fin P.len) (i : Fin I.m)
    (cnt : Fin I.n → Prop) [DecidablePred cnt] (ℓ : ℕ) (hℓ : 0 < ℓ) (hcj : cnt j)
    (hsj : (I.p j : ℝ) ≤ eta q ^ 4 * P.usableLen j B)
    (hus : ∀ k, cnt k → P.usableLen k B ≤ ℓ)
    (hpack : ∀ C ∈ P.configs K B,
      ∑ k ∈ Finset.univ.filter (fun k => cnt k ∧ ∃ S : ℝ, s.store B C k = some (i, S)),
        (I.p k : ℝ) ≤ ℓ) :
    ∑ α : Assign I P, s.asgLaw q α *
      (if α j = some (B, i) ∧ ℓ < ∑ k ∈ (P.shortAssigned q α B i).filter cnt, I.p k then (1:ℝ)
        else 0) ≤ eta q * s.asgProb q j (some (B, i)) := by
  set η := eta q with hηdef
  have hη0 : 0 < η := eta_pos q hq
  have hη1 : η ≤ 1 / 100 := eta_le q hq
  have h4 : 0 < η ^ 4 := by positivity
  have hℓr : (0:ℝ) < ℓ := by exact_mod_cast hℓ
  set θ := η / 2
  set c : ℝ := θ / (η ^ 4 * ℓ) with hc
  have hc0 : 0 ≤ c := by positivity
  set Ysc : Fin I.n → Prop := fun k => (I.p k : ℝ) ≤ η ^ 4 * P.usableLen k B ∧ cnt k
  set g : Fin I.n → Option (Fin P.len × Fin I.m) → ℝ := fun k o =>
    (if k = j then (if o = some (B, i) then 1 else 0) else 1) *
      Real.exp (c * (if o = some (B, i) ∧ Ysc k then (I.p k : ℝ) else 0)) with hg
  have hpt : ∀ α : Assign I P,
      (if α j = some (B, i) ∧ ℓ < ∑ k ∈ (P.shortAssigned q α B i).filter cnt, I.p k then (1:ℝ)
        else 0) ≤ Real.exp (-(c * ℓ)) * ∏ k, g k (α k) := by
    intro α
    have hprod : ∏ k, g k (α k) = (if α j = some (B, i) then 1 else 0) *
        Real.exp (c * ∑ k, (if α k = some (B, i) ∧ Ysc k then (I.p k : ℝ) else 0)) := by
      simp only [hg]
      rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.mul_sum]
      congr 1
      rw [Finset.prod_eq_single j]
      · simp
      · intro b _ hb; simp [hb]
      · simp
    have hload : ∀ (hα : α j = some (B, i)),
        ((∑ k ∈ (P.shortAssigned q α B i).filter cnt, I.p k : ℕ) : ℝ) =
          ∑ k, (if α k = some (B, i) ∧ Ysc k then (I.p k : ℝ) else 0) := by
      intro _
      push_cast
      rw [← Finset.sum_filter]
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext k; simp [Partition.shortAssigned, Ysc, and_assoc, hηdef]
    rw [hprod]
    split_ifs with h1 h2
    · obtain ⟨hα, hlt⟩ := h1
      rw [one_mul, ← Real.exp_add]
      apply Real.one_le_exp
      have := hload hα
      have hlt' : (ℓ : ℝ) < ((∑ k ∈ (P.shortAssigned q α B i).filter cnt, I.p k : ℕ) : ℝ) := by
        exact_mod_cast hlt
      rw [this] at hlt'
      nlinarith
    · exact absurd h1.1 h2
    · positivity
    · simp
  have hE : ∑ α : Assign I P, s.asgLaw q α *
      (if α j = some (B, i) ∧ ℓ < ∑ k ∈ (P.shortAssigned q α B i).filter cnt, I.p k then (1:ℝ)
        else 0) ≤ Real.exp (-(c * ℓ)) * ∏ k, ∑ o, s.asgProb q k o * g k o := by
    rw [← law_prod, Finset.mul_sum]
    apply Finset.sum_le_sum; intro α _
    have := mul_le_mul_of_nonneg_left (hpt α) (law_nonneg s q hq α)
    linarith [this]
  have hYj : Ysc j := ⟨hsj, hcj⟩
  have hfj : ∑ o, s.asgProb q j o * g j o =
      s.asgProb q j (some (B, i)) * Real.exp (c * I.p j) := by
    simp only [hg, if_true]
    rw [Finset.sum_eq_single (some (B, i))]
    · simp [hYj]
    · intro o _ ho; simp [ho]
    · simp
  set t : Fin I.n → ℝ := fun k => (I.p k : ℝ) / (η ^ 4 * ℓ)
  set w : Fin I.n → ℝ := fun k => if Ysc k then s.asgProb q k (some (B, i)) * t k else 0
  have hw0 : ∀ k, 0 ≤ w k := by
    intro k; simp only [w]; split_ifs
    · exact mul_nonneg (asgProb_nonneg s q hq k _) (by positivity)
    · exact le_refl 0
  have hfk : ∀ k, k ≠ j → ∑ o, s.asgProb q k o * g k o ≤ Real.exp (w k * (Real.exp θ - 1)) := by
    intro k hk
    have hsplit : ∀ o, s.asgProb q k o * g k o = s.asgProb q k o +
        (if o = some (B, i) then (if Ysc k then s.asgProb q k o * (Real.exp (c * I.p k) - 1) else 0)
          else 0) := by
      intro o
      simp only [hg, hk, if_false, one_mul]
      by_cases ho : o = some (B, i)
      · by_cases hy : Ysc k
        · simp [ho, hy]; ring
        · simp [ho, hy]
      · simp [ho]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, asgProb_sum, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, if_true]
    have hle : (if Ysc k then s.asgProb q k (some (B, i)) * (Real.exp (c * I.p k) - 1) else 0)
        ≤ w k * (Real.exp θ - 1) := by
      simp only [w]
      split_ifs with hy
      · have ht1 : t k ≤ 1 := by
          simp only [t]; rw [div_le_one (by positivity)]
          have := hy.1; have := hus k hy.2
          calc (I.p k : ℝ) ≤ η ^ 4 * P.usableLen k B := hy.1
            _ ≤ η ^ 4 * ℓ := mul_le_mul_of_nonneg_left this h4.le
        have hct : c * I.p k = θ * t k := by simp only [c, t]; field_simp
        rw [hct, mul_assoc]
        exact mul_le_mul_of_nonneg_left (exp_convex_bound θ (t k) (by positivity) ht1)
          (asgProb_nonneg s q hq k _)
      · simp
    have := Real.add_one_le_exp (w k * (Real.exp θ - 1))
    linarith
  have hwsum : ∑ k, w k ≤ (1 - 2 * η) / η ^ 4 := by
    have hw' : ∀ k, w k ≤ (1 - 2 * η) * (if cnt k then s.ymach k B i * I.p k else 0) / (η ^ 4 * ℓ) := by
      intro k; simp only [w, t]
      split_ifs with hy hc'
      · simp only [ConfigSol.asgProb]
        split_ifs
        · apply le_of_eq; ring
        · rw [zero_mul]; apply div_nonneg _ (by positivity)
          exact mul_nonneg (by linarith) (mul_nonneg (ymach_nonneg s k B i) (by positivity))
      · exact absurd hy.2 hc'
      · apply div_nonneg _ (by positivity)
        exact mul_nonneg (by linarith) (mul_nonneg (ymach_nonneg s k B i) (by positivity))
      · simp
    have hsum : ∑ k, (if cnt k then s.ymach k B i * I.p k else 0) ≤ ℓ := by
      have e : ∑ k, (if cnt k then s.ymach k B i * I.p k else 0) =
          ∑ C ∈ P.configs K B, s.x B C *
            ∑ k ∈ Finset.univ.filter (fun k => cnt k ∧ ∃ S : ℝ, s.store B C k = some (i, S)),
              (I.p k : ℝ) := by
        simp only [ConfigSol.ymach]
        simp_rw [Finset.mul_sum, Finset.sum_filter]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro k _
        split_ifs with hk
        · rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro C _
          by_cases hh : ∃ S : ℝ, s.store B C k = some (i, S) <;> simp [hh, hk]
        · symm; apply Finset.sum_eq_zero; intro C _; simp [hk]
      rw [e]
      calc ∑ C ∈ P.configs K B, s.x B C *
            ∑ k ∈ Finset.univ.filter (fun k => cnt k ∧ ∃ S : ℝ, s.store B C k = some (i, S)),
              (I.p k : ℝ) ≤ ∑ C ∈ P.configs K B, s.x B C * ℓ :=
            Finset.sum_le_sum fun C hC => mul_le_mul_of_nonneg_left (hpack C hC) (s.x_nonneg B C)
        _ = ℓ := by rw [← Finset.sum_mul, s.x_sum B, one_mul]
    calc ∑ k, w k ≤ ∑ k, (1 - 2 * η) * (if cnt k then s.ymach k B i * I.p k else 0) / (η ^ 4 * ℓ) :=
          Finset.sum_le_sum fun k _ => hw' k
      _ = (1 - 2 * η) * (∑ k, (if cnt k then s.ymach k B i * I.p k else 0)) / (η ^ 4 * ℓ) := by
          rw [← Finset.sum_div, ← Finset.mul_sum]
      _ ≤ (1 - 2 * η) * ℓ / (η ^ 4 * ℓ) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left hsum (by linarith)
      _ = (1 - 2 * η) / η ^ 4 := by field_simp
  have hθ0 : 0 ≤ Real.exp θ - 1 := by
    have := Real.add_one_le_exp θ; have : 0 ≤ θ := by positivity
    linarith
  have hprod : ∏ k, ∑ o, s.asgProb q k o * g k o ≤
      s.asgProb q j (some (B, i)) * Real.exp (c * I.p j) *
        Real.exp ((∑ k, w k) * (Real.exp θ - 1)) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), hfj]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (asgProb_nonneg s q hq j _) (Real.exp_pos _).le)
    calc ∏ k ∈ Finset.univ.erase j, ∑ o, s.asgProb q k o * g k o
        ≤ ∏ k ∈ Finset.univ.erase j, Real.exp (w k * (Real.exp θ - 1)) := by
          apply Finset.prod_le_prod
          · intro k hk
            apply Finset.sum_nonneg; intro o _
            exact mul_nonneg (asgProb_nonneg s q hq k o) (mul_nonneg (by split_ifs <;> norm_num) (Real.exp_pos _).le)
          · intro k hk; exact hfk k (Finset.ne_of_mem_erase hk)
      _ = Real.exp ((∑ k ∈ Finset.univ.erase j, w k) * (Real.exp θ - 1)) := by
          rw [← Real.exp_sum, Finset.sum_mul]
      _ ≤ Real.exp ((∑ k, w k) * (Real.exp θ - 1)) := by
          apply Real.exp_le_exp.2
          apply mul_le_mul_of_nonneg_right _ hθ0
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun k _ _ => hw0 k)
  have hcp : c * I.p j ≤ θ := by
    simp only [c]
    have : (I.p j : ℝ) ≤ η ^ 4 * ℓ :=
      hsj.trans (mul_le_mul_of_nonneg_left (hus j hcj) h4.le)
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have hcl : c * ℓ = θ / η ^ 4 := by simp only [c]; field_simp
  have hfinal : Real.exp (-(c * ℓ)) * (Real.exp (c * I.p j) *
        Real.exp ((∑ k, w k) * (Real.exp θ - 1))) ≤ η := by
    rw [← Real.exp_add, ← Real.exp_add, hcl]
    calc Real.exp (-(θ / η ^ 4) + (c * I.p j + (∑ k, w k) * (Real.exp θ - 1)))
        ≤ Real.exp (-(η / 2) / η ^ 4 + η / 2 + (Real.exp (η / 2) - 1) * (1 - 2 * η) / η ^ 4) := by
          apply Real.exp_le_exp.2
          have := mul_le_mul_of_nonneg_right hwsum hθ0
          have e : (1 - 2 * η) / η ^ 4 * (Real.exp θ - 1) = (Real.exp (η / 2) - 1) * (1 - 2 * η) / η ^ 4 := by
            ring
          simp only [θ] at *
          rw [neg_div]; linarith
      _ ≤ η := numeric η hη0 hη1
  calc _ ≤ Real.exp (-(c * ℓ)) * ∏ k, ∑ o, s.asgProb q k o * g k o := hE
    _ ≤ Real.exp (-(c * ℓ)) * (s.asgProb q j (some (B, i)) * Real.exp (c * I.p j) *
        Real.exp ((∑ k, w k) * (Real.exp θ - 1))) :=
          mul_le_mul_of_nonneg_left hprod (Real.exp_pos _).le
    _ = s.asgProb q j (some (B, i)) * (Real.exp (-(c * ℓ)) * (Real.exp (c * I.p j) *
        Real.exp ((∑ k, w k) * (Real.exp θ - 1)))) := by ring
    _ ≤ s.asgProb q j (some (B, i)) * η :=
          mul_le_mul_of_nonneg_left hfinal (asgProb_nonneg s q hq j _)
    _ = η * s.asgProb q j (some (B, i)) := by ring
end GR
end CoordBoundaries.Throughput
open Classical
namespace CoordBoundaries.Throughput
namespace GR
variable {I : Instance} {P : Partition I.T} {K : ℕ} (s : ConfigSol I P K)
theorem surv_lower (hI : I.Valid) (q : ℕ) (hq : 100 ≤ q) (j : Fin I.n) (hg : P.IsGlobal j)
    (B : Fin P.len) (i : Fin I.m) (hsj : (I.p j : ℝ) ≤ eta q ^ 4 * P.usableLen j B) :
    (1 - 2 * eta q) * s.asgProb q j (some (B, i)) ≤
      ∑ α : Assign I P, s.asgLaw q α *
        (if α j = some (B, i) ∧ j ∈ P.survivors q α B i then (1:ℝ) else 0) := by
  set η := eta q with hηdef
  set o : Option (Fin P.len × Fin I.m) := some (B, i)
  have hloh := lo_lt_hi P B
  set J := fun α : Assign I P => P.shortAssigned q α B i
  have T1 := test_fail s q hq j B i (fun _ => True) (P.hi B - P.lo B) (by omega) trivial hsj
    (by
      intro k _
      unfold Partition.usableLen
      apply max_le (by positivity)
      have := min_le_left ((P.hi B : ℕ) : ℝ) (I.d k)
      have := le_max_left ((P.lo B : ℕ) : ℝ) (I.r k)
      rw [Nat.cast_sub hloh.le]; linarith)
    (by
      intro C hC
      apply store_pack s B C hC i _ (fun k hk => (Finset.mem_filter.1 hk).2.2) (P.lo B)
        ((P.hi B - P.lo B : ℕ) : ℝ) (by positivity)
      intro k _ S hS
      obtain ⟨h1, h2, _, _⟩ := store_exec s B C hC k i S hS
      rw [Nat.cast_sub hloh.le]; constructor <;> linarith)
  have T2 : ∀ (h1 : P.lo B < I.d j) (h2 : I.d j < P.hi B), ∑ α : Assign I P, s.asgLaw q α *
      (if α j = o ∧ I.d j - P.lo B < ∑ k ∈ (J α).filter (fun k => I.d k ≤ I.d j), I.p k
        then (1:ℝ) else 0) ≤ η * s.asgProb q j o := by
    intro h1 h2
    exact test_fail s q hq j B i (fun k => I.d k ≤ I.d j) (I.d j - P.lo B) (by omega) le_rfl hsj
      (by
        intro k hk
        unfold Partition.usableLen
        apply max_le (by positivity)
        have := min_le_right ((P.hi B : ℕ) : ℝ) (I.d k)
        have := le_max_left ((P.lo B : ℕ) : ℝ) (I.r k)
        have hk' : (I.d k : ℝ) ≤ I.d j := by exact_mod_cast hk
        rw [Nat.cast_sub h1.le]; linarith)
      (by
        intro C hC
        apply store_pack s B C hC i _ (fun k hk => (Finset.mem_filter.1 hk).2.2) (P.lo B)
          ((I.d j - P.lo B : ℕ) : ℝ) (by positivity)
        intro k hk S hS
        obtain ⟨h1', h2', _, h4'⟩ := store_exec s B C hC k i S hS
        have hk' : (I.d k : ℝ) ≤ I.d j := by exact_mod_cast (Finset.mem_filter.1 hk).2.1
        rw [Nat.cast_sub h1.le]; constructor <;> linarith)
  have T3 : ∀ (h1 : P.lo B < I.r j) (h2 : I.r j < P.hi B), ∑ α : Assign I P, s.asgLaw q α *
      (if α j = o ∧ P.hi B - I.r j < ∑ k ∈ (J α).filter (fun k => I.r j ≤ I.r k), I.p k
        then (1:ℝ) else 0) ≤ η * s.asgProb q j o := by
    intro h1 h2
    exact test_fail s q hq j B i (fun k => I.r j ≤ I.r k) (P.hi B - I.r j) (by omega) le_rfl hsj
      (by
        intro k hk
        unfold Partition.usableLen
        apply max_le (by positivity)
        have := min_le_left ((P.hi B : ℕ) : ℝ) (I.d k)
        have := le_max_right ((P.lo B : ℕ) : ℝ) (I.r k)
        have hk' : (I.r j : ℝ) ≤ I.r k := by exact_mod_cast hk
        rw [Nat.cast_sub h2.le]; linarith)
      (by
        intro C hC
        apply store_pack s B C hC i _ (fun k hk => (Finset.mem_filter.1 hk).2.2) (I.r j)
          ((P.hi B - I.r j : ℕ) : ℝ) (by positivity)
        intro k hk S hS
        obtain ⟨h1', h2', h3', _⟩ := store_exec s B C hC k i S hS
        have hk' : (I.r j : ℝ) ≤ I.r k := by exact_mod_cast (Finset.mem_filter.1 hk).2.1
        rw [Nat.cast_sub h2.le]; constructor <;> linarith)
  set app2 : Prop := P.lo B < I.d j ∧ I.d j < P.hi B
  set app3 : Prop := P.lo B < I.r j ∧ I.r j < P.hi B
  have hnot : ¬ (app2 ∧ app3) := by
    rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩
    exact global_not_both P B j hg c.le d a b.le
  set f1 := fun α : Assign I P =>
    (if α j = o ∧ P.hi B - P.lo B < ∑ k ∈ (J α).filter (fun _ => True), I.p k then (1:ℝ) else 0)
  set f2 := fun α : Assign I P => if app2 then
    (if α j = o ∧ I.d j - P.lo B < ∑ k ∈ (J α).filter (fun k => I.d k ≤ I.d j), I.p k
      then (1:ℝ) else 0) else 0
  set f3 := fun α : Assign I P => if app3 then
    (if α j = o ∧ P.hi B - I.r j < ∑ k ∈ (J α).filter (fun k => I.r j ≤ I.r k), I.p k
      then (1:ℝ) else 0) else 0
  have E1 : ∑ α : Assign I P, s.asgLaw q α * f1 α ≤ η * s.asgProb q j o := T1
  have E2 : ∑ α : Assign I P, s.asgLaw q α * f2 α ≤ if app2 then η * s.asgProb q j o else 0 := by
    simp only [f2]
    split_ifs with h
    · exact T2 h.1 h.2
    · simp
  have E3 : ∑ α : Assign I P, s.asgLaw q α * f3 α ≤ if app3 then η * s.asgProb q j o else 0 := by
    simp only [f3]
    split_ifs with h
    · exact T3 h.1 h.2
    · simp
  have hpt : ∀ α : Assign I P, (if α j = o then (1:ℝ) else 0) - f1 α - f2 α - f3 α ≤
      (if α j = o ∧ j ∈ P.survivors q α B i then (1:ℝ) else 0) := by
    intro α
    have hf1 : 0 ≤ f1 α := by simp only [f1]; split_ifs <;> norm_num
    have hf2 : 0 ≤ f2 α := by simp only [f2]; split_ifs <;> norm_num
    have hf3 : 0 ≤ f3 α := by simp only [f3]; split_ifs <;> norm_num
    by_cases hα : α j = o
    · have hjJ : j ∈ J α := by
        simp only [J, Partition.shortAssigned, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hα, hsj⟩
      by_cases hsv : j ∈ P.survivors q α B i
      · rw [if_pos (show α j = o ∧ j ∈ P.survivors q α B i from ⟨hα, hsv⟩), if_pos hα]; linarith
      · rw [if_neg (show ¬ (α j = o ∧ j ∈ P.survivors q α B i) from fun h => hsv h.2), if_pos hα]
        have hfail : ¬ P.PassesTests (J α) B j := fun h => hsv (by
          simp only [Partition.survivors, Finset.mem_filter]; exact ⟨hjJ, h⟩)
        simp only [Partition.PassesTests, not_and_or, _root_.not_imp] at hfail
        rcases hfail with h | ⟨a, b, h⟩ | ⟨a, b, h⟩
        · have : f1 α = 1 := by
            simp only [f1]; rw [if_pos]; refine ⟨hα, ?_⟩
            rw [Finset.filter_true_of_mem (fun _ _ => trivial)]; omega
          linarith
        · have : f2 α = 1 := by
            simp only [f2]; rw [if_pos ⟨a, b⟩, if_pos]; exact ⟨hα, by omega⟩
          linarith
        · have : f3 α = 1 := by
            simp only [f3]; rw [if_pos ⟨a, b⟩, if_pos]; exact ⟨hα, by omega⟩
          linarith
    · rw [if_neg (show ¬ (α j = o ∧ j ∈ P.survivors q α B i) from fun h => hα h.1), if_neg hα]; linarith
  have hsum := Finset.sum_le_sum (fun α (_ : α ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (hpt α) (law_nonneg s q hq α))
  simp only [mul_sub, Finset.sum_sub_distrib] at hsum
  rw [law_ind] at hsum
  have hp0 := asgProb_nonneg s q hq j o
  have : (if app2 then η * s.asgProb q j o else 0) + (if app3 then η * s.asgProb q j o else 0)
      ≤ η * s.asgProb q j o := by
    have := mul_nonneg (eta_pos q hq).le hp0
    by_cases h2 : app2 <;> by_cases h3 : app3
    · exact absurd ⟨h2, h3⟩ hnot
    all_goals simp only [h2, h3, if_true, if_false]; linarith
  linarith
end GR
end CoordBoundaries.Throughput
open Classical
namespace CoordBoundaries.Throughput
namespace GR
variable {I : Instance} {P : Partition I.T} {K : ℕ} (s : ConfigSol I P K)
theorem long_mass (hI : I.Valid) (q : ℕ) (hq : 100 ≤ q) (B : Fin P.len) (i : Fin I.m) :
    ∑ j, (if P.IsGlobal j ∧ eta q ^ 4 * P.usableLen j B < I.p j then s.ymach j B i else 0) ≤
      4 * ((Nat.log 2 I.T : ℝ) + 1) / eta q ^ 4 := by
  have e : ∑ j, (if P.IsGlobal j ∧ eta q ^ 4 * P.usableLen j B < I.p j then s.ymach j B i else 0) =
      ∑ C ∈ P.configs K B, s.x B C *
        ((Finset.univ.filter (fun j => P.IsGlobal j ∧ eta q ^ 4 * P.usableLen j B < I.p j ∧
          ∃ S : ℝ, s.store B C j = some (i, S))).card : ℝ) := by
    simp only [ConfigSol.ymach]
    simp_rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    split_ifs with hk
    · apply Finset.sum_congr rfl; intro C _
      by_cases hh : ∃ S : ℝ, s.store B C j = some (i, S) <;> simp [hh, hk]
    · symm; apply Finset.sum_eq_zero; intro C _
      rw [if_neg (fun h => hk ⟨h.1, h.2.1⟩)]; simp
  rw [e]
  calc ∑ C ∈ P.configs K B, s.x B C *
        ((Finset.univ.filter (fun j => P.IsGlobal j ∧ eta q ^ 4 * P.usableLen j B < I.p j ∧
          ∃ S : ℝ, s.store B C j = some (i, S))).card : ℝ)
      ≤ ∑ C ∈ P.configs K B, s.x B C * (4 * ((Nat.log 2 I.T : ℝ) + 1) / eta q ^ 4) :=
        Finset.sum_le_sum fun C hC => mul_le_mul_of_nonneg_left (long_count s hI q hq B C hC i)
          (s.x_nonneg B C)
    _ = _ := by rw [← Finset.sum_mul, s.x_sum B, one_mul]
theorem aglob_eq (q : ℕ) (α : Assign I P) :
    (P.Aglob q α : ℝ) = ∑ j, ∑ B, ∑ i,
      (if α j = some (B, i) ∧ j ∈ P.survivors q α B i then (1:ℝ) else 0) := by
  unfold Partition.Aglob
  rw [Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_congr rfl; intro j _
  rcases hα : α j with _ | ⟨B0, i0⟩
  · simp
  · rw [Finset.sum_eq_single B0, Finset.sum_eq_single i0]
    · by_cases h : j ∈ P.survivors q α B0 i0 <;> simp [h]
    · intro b _ hb; simp [hb.symm]
    · simp
    · intro b _ hb
      apply Finset.sum_eq_zero; intro i _
      rw [if_neg]; rintro ⟨h, _⟩; simp only [Option.some.injEq, Prod.mk.injEq] at h; exact hb h.1.symm
    · simp
theorem G_le_F : s.G ≤ s.F := by
  unfold ConfigSol.G ConfigSol.F
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun j _ _ => yj_nonneg s j)
theorem G_nonneg : 0 ≤ s.G := Finset.sum_nonneg fun j _ => yj_nonneg s j
theorem expect_bound (hI : I.Valid) {Δ q : ℕ} (hq : 100 ≤ q)
    (hΔ : 4 * ((Nat.log 2 I.T : ℝ) + 1) / eta q ^ 4 ≤ Δ) (hD₁ : s.DenseBlocks Δ q) :
    s.G - 5 * eta q * s.F ≤ ∑ α : Assign I P, s.asgLaw q α * (P.Aglob q α : ℝ) := by
  set η := eta q with hηdef
  have hη0 : 0 < η := eta_pos q hq
  have hη1 : η ≤ 1 / 100 := eta_le q hq
  set sh : Fin I.n → Fin P.len → Prop := fun j B => (I.p j : ℝ) ≤ η ^ 4 * P.usableLen j B
  have h1 : ∑ α : Assign I P, s.asgLaw q α * (P.Aglob q α : ℝ) =
      ∑ j, ∑ B, ∑ i, ∑ α : Assign I P, s.asgLaw q α *
        (if α j = some (B, i) ∧ j ∈ P.survivors q α B i then (1:ℝ) else 0) := by
    simp_rw [aglob_eq, Finset.mul_sum]
    rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro j _
    rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro B _
    rw [Finset.sum_comm]
  have h2 : ∀ j B i, (if P.IsGlobal j ∧ sh j B then (1 - 2 * η) * ((1 - 2 * η) * s.ymach j B i) else 0)
      ≤ ∑ α : Assign I P, s.asgLaw q α *
        (if α j = some (B, i) ∧ j ∈ P.survivors q α B i then (1:ℝ) else 0) := by
    intro j B i
    split_ifs with h
    · have := surv_lower s hI q hq j h.1 B i h.2
      simp only [ConfigSol.asgProb, if_pos h.1] at this
      exact this
    · exact Finset.sum_nonneg fun α _ => mul_nonneg (law_nonneg s q hq α) (by split_ifs <;> norm_num)
  set Lg := ∑ j, ∑ B, ∑ i, (if P.IsGlobal j ∧ η ^ 4 * P.usableLen j B < I.p j then s.ymach j B i else 0)
  have h3 : ∑ j, ∑ B, ∑ i, (if P.IsGlobal j ∧ sh j B then s.ymach j B i else 0) = s.G - Lg := by
    have : ∀ j B i, (if P.IsGlobal j ∧ sh j B then s.ymach j B i else 0) =
        (if P.IsGlobal j then s.ymach j B i else 0) -
          (if P.IsGlobal j ∧ η ^ 4 * P.usableLen j B < I.p j then s.ymach j B i else 0) := by
      intro j B i
      by_cases hg : P.IsGlobal j
      · by_cases hs : sh j B
        · have : ¬ (η ^ 4 * P.usableLen j B < I.p j) := not_lt.2 hs
          simp [hg, hs, this]
        · have : η ^ 4 * P.usableLen j B < I.p j := lt_of_not_ge hs
          simp [hg, hs, this]
      · simp [hg]
    simp_rw [this, Finset.sum_sub_distrib]
    congr 1
    unfold ConfigSol.G
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl; intro j _
    split_ifs with hg
    · exact sum_sum_ymach s j
    · simp
  have h4 : Lg ≤ P.len * I.m * Δ := by
    simp only [Lg]
    rw [Finset.sum_comm]
    calc ∑ B, ∑ j, ∑ i, (if P.IsGlobal j ∧ η ^ 4 * P.usableLen j B < I.p j then s.ymach j B i else 0)
        = ∑ B, ∑ i, ∑ j, (if P.IsGlobal j ∧ η ^ 4 * P.usableLen j B < I.p j then s.ymach j B i else 0) := by
          apply Finset.sum_congr rfl; intro B _; rw [Finset.sum_comm]
      _ ≤ ∑ B : Fin P.len, ∑ i : Fin I.m, (Δ : ℝ) :=
          Finset.sum_le_sum fun B _ => Finset.sum_le_sum fun i _ => (long_mass s hI q hq B i).trans hΔ
      _ = P.len * I.m * Δ := by simp; ring
  have hLg0 : 0 ≤ Lg := Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun B _ =>
    Finset.sum_nonneg fun i _ => by split_ifs; exact ymach_nonneg s j B i; exact le_refl 0
  have hD : (P.len : ℝ) * I.m * Δ ≤ η * s.F := by
    unfold ConfigSol.DenseBlocks at hD₁
    rw [div_le_iff₀ hη0] at hD₁; linarith
  have hE : (1 - 2 * η) * ((1 - 2 * η) * (s.G - Lg)) ≤
      ∑ α : Assign I P, s.asgLaw q α * (P.Aglob q α : ℝ) := by
    rw [h1, ← h3]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro j _
    apply Finset.sum_le_sum; intro B _
    apply Finset.sum_le_sum; intro i _
    refine le_trans (le_of_eq ?_) (h2 j B i)
    split_ifs <;> ring
  have hG := G_le_F s; have hG0 := G_nonneg s
  have hsh0 : 0 ≤ s.G - Lg := by
    rw [← h3]
    exact Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun B _ =>
      Finset.sum_nonneg fun i _ => by split_ifs; exact ymach_nonneg s j B i; exact le_refl 0
  nlinarith [mul_nonneg hη0.le hG0, mul_nonneg hη0.le hLg0, mul_nonneg (mul_nonneg hη0.le hη0.le) hG0]
end GR
end CoordBoundaries.Throughput
open Classical
namespace CoordBoundaries.Throughput
namespace GR
theorem prefix_bound {ι : Type*} (A : Finset ι) (lt : ι → ι → Prop) [DecidableRel lt]
    (hirr : ∀ a, ¬ lt a a) (w : ι → ℕ) (x : ι) (hx : x ∈ A) :
    (∑ z ∈ A.filter (fun z => lt z x), w z) + w x ≤ ∑ z ∈ A, w z := by
  have hnot : x ∉ A.filter (fun z => lt z x) := fun h => hirr x (Finset.mem_filter.1 h).2
  rw [add_comm, ← Finset.sum_insert hnot]
  apply Finset.sum_le_sum_of_subset
  intro z hz; rcases Finset.mem_insert.1 hz with rfl | hz
  · exact hx
  · exact (Finset.mem_filter.1 hz).1
theorem prefix_disj {ι : Type*} (A : Finset ι) (lt : ι → ι → Prop) [DecidableRel lt]
    (htr : ∀ a b c, lt a b → lt b c → lt a c) (hirr : ∀ a, ¬ lt a a)
    (htot : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → lt x y ∨ lt y x) (w : ι → ℕ)
    (x : ι) (hx : x ∈ A) (y : ι) (hy : y ∈ A) (hxy : x ≠ y) :
    (∑ z ∈ A.filter (fun z => lt z x), w z) + w x ≤ ∑ z ∈ A.filter (fun z => lt z y), w z ∨
      (∑ z ∈ A.filter (fun z => lt z y), w z) + w y ≤ ∑ z ∈ A.filter (fun z => lt z x), w z := by
  have key : ∀ a ∈ A, ∀ b ∈ A, lt a b →
      (∑ z ∈ A.filter (fun z => lt z a), w z) + w a ≤ ∑ z ∈ A.filter (fun z => lt z b), w z := by
    intro a ha b hb hab
    have hnot : a ∉ A.filter (fun z => lt z a) := fun h => hirr a (Finset.mem_filter.1 h).2
    rw [add_comm, ← Finset.sum_insert hnot]
    apply Finset.sum_le_sum_of_subset
    intro z hz; rcases Finset.mem_insert.1 hz with rfl | hz
    · exact Finset.mem_filter.2 ⟨ha, hab⟩
    · have := Finset.mem_filter.1 hz
      exact Finset.mem_filter.2 ⟨this.1, htr _ _ _ this.2 hab⟩
  rcases htot x hx y hy hxy with h | h
  · exact Or.inl (key x hx y hy h)
  · exact Or.inr (key y hy x hx h)
variable {I : Instance} {P : Partition I.T}
theorem place_ok (key : Fin I.n → ℕ) (hkey : Function.Injective key) (B : Fin P.len)
    (J J' : Finset (Fin I.n)) (hJ' : J' ⊆ J) (hpass : ∀ j ∈ J', P.PassesTests J B j)
    (hfact : ∀ k ∈ J', P.IsGlobal k ∧ I.r k < P.hi B ∧ P.lo B < I.d k) :
    ∀ j ∈ J', (I.r j ≤ P.placeStart key J' B j ∧ P.placeStart key J' B j + I.p j ≤ I.d j) ∧
      (P.lo B ≤ P.placeStart key J' B j ∧ P.placeStart key J' B j + I.p j ≤ P.hi B) ∧
      ∀ k ∈ J', j ≠ k → P.placeStart key J' B j + I.p j ≤ P.placeStart key J' B k ∨
        P.placeStart key J' B k + I.p k ≤ P.placeStart key J' B j := by
  set lo := P.lo B
  set hi := P.hi B
  have hloh : lo < hi := lo_lt_hi P B
  set G1 := J'.filter fun k => P.lo B < I.d k ∧ I.d k < P.hi B with hG1
  set G3 := J'.filter fun k => P.lo B < I.r k ∧ I.r k < P.hi B with hG3
  set G2 := (J' \ G1) \ G3 with hG2
  set pre1 := fun j => ∑ k ∈ G1.filter (fun k => I.d k < I.d j ∨ (I.d k = I.d j ∧ key k < key j)), I.p k
  set suf3 := fun j => ∑ k ∈ G3.filter (fun k => I.r j < I.r k ∨ (I.r k = I.r j ∧ key j ≤ key k)), I.p k
  set pre3 := fun j => ∑ k ∈ G3.filter (fun k => I.r j < I.r k ∨ (I.r k = I.r j ∧ key j < key k)), I.p k
  set pre2 := fun j => ∑ k ∈ G2.filter (fun k => key k < key j), I.p k
  set W := fun X : Finset (Fin I.n) => ∑ k ∈ X, I.p k
  have hst : ∀ j, P.placeStart key J' B j =
      if j ∈ G1 then lo + pre1 j else if j ∈ G3 then hi - suf3 j else lo + W G1 + pre2 j := by
    intro j; rfl
  have h13 : ∀ k, k ∈ G1 → k ∉ G3 := by
    intro k h1 h3
    have a := (Finset.mem_filter.1 h1).2; have b := (Finset.mem_filter.1 h3).2
    exact global_not_both P B k (hfact k (Finset.mem_filter.1 h1).1).1 b.1.le b.2 a.1 a.2.le
  have hsub1 : G1 ⊆ J' := Finset.filter_subset _ _
  have hsub3 : G3 ⊆ J' := Finset.filter_subset _ _
  have hsub2 : G2 ⊆ J' := fun k hk => (Finset.mem_sdiff.1 (Finset.mem_sdiff.1 hk).1).1
  have hWJ' : W G1 + W G2 + W G3 = W J' := by
    simp only [W]
    have e1 : J' = G1 ∪ (J' \ G1) := (Finset.union_sdiff_of_subset hsub1).symm
    have e2 : J' \ G1 = G2 ∪ G3 := by
      rw [hG2, Finset.sdiff_union_of_subset]
      intro k hk; exact Finset.mem_sdiff.2 ⟨hsub3 hk, fun h => h13 k h hk⟩
    rw [e1, Finset.sum_union Finset.disjoint_sdiff, e2,
      Finset.sum_union (Finset.sdiff_disjoint), ← add_assoc]
  have hWJ : W J' ≤ W J := Finset.sum_le_sum_of_subset hJ'
  have htot : ∀ j ∈ J', W J ≤ hi - lo := fun j hj => (hpass j hj).1
  have hkey' : ∀ a b, key a = key b → a = b := fun a b h => hkey h
  intro j hj
  have hW : W G1 + W G2 + W G3 ≤ hi - lo := by have := htot j hj; omega
  have b1 : ∀ x ∈ G1, pre1 x + I.p x ≤ W G1 := by
    intro x hx
    exact prefix_bound G1 (fun k x => I.d k < I.d x ∨ (I.d k = I.d x ∧ key k < key x))
      (fun a h => by rcases h with h | h <;> omega) _ x hx
  have b2 : ∀ x ∈ G2, pre2 x + I.p x ≤ W G2 := by
    intro x hx
    exact prefix_bound G2 (fun k x => key k < key x) (fun a h => lt_irrefl _ h) _ x hx
  have e3 : ∀ x ∈ G3, suf3 x = I.p x + pre3 x := by
    intro x hx
    simp only [suf3, pre3]
    have hnot : x ∉ G3.filter (fun k => I.r x < I.r k ∨ (I.r k = I.r x ∧ key x < key k)) := by
      intro h; rcases (Finset.mem_filter.1 h).2 with h | h <;> omega
    rw [← Finset.sum_insert hnot]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext k; simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hk, h | ⟨h1, h2⟩⟩
      · exact Or.inr ⟨hk, Or.inl h⟩
      · rcases Nat.lt_or_eq_of_le h2 with h2 | h2
        · exact Or.inr ⟨hk, Or.inr ⟨h1, h2⟩⟩
        · exact Or.inl (hkey' _ _ h2).symm
    · rintro (rfl | ⟨hk, h | ⟨h1, h2⟩⟩)
      · exact ⟨hx, Or.inr ⟨rfl, le_rfl⟩⟩
      · exact ⟨hk, Or.inl h⟩
      · exact ⟨hk, Or.inr ⟨h1, h2.le⟩⟩
  have b3 : ∀ x ∈ G3, suf3 x ≤ W G3 := by
    intro x hx; rw [e3 x hx]
    have := prefix_bound G3 (fun k x => I.r x < I.r k ∨ (I.r k = I.r x ∧ key x < key k))
      (fun a h => by rcases h with h | h <;> omega) (fun k => I.p k) x hx
    simp only [pre3, W]; omega
  have d1 : ∀ x ∈ G1, ∀ y ∈ G1, x ≠ y → pre1 x + I.p x ≤ pre1 y ∨ pre1 y + I.p y ≤ pre1 x := by
    intro x hx y hy hxy
    exact prefix_disj G1 (fun k x => I.d k < I.d x ∨ (I.d k = I.d x ∧ key k < key x))
      (fun a b c h1 h2 => by rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> omega)
      (fun a h => by rcases h with h | h <;> omega)
      (fun a _ b _ hab => by
        have : key a ≠ key b := fun h => hab (hkey' _ _ h)
        omega) _ x hx y hy hxy
  have d2 : ∀ x ∈ G2, ∀ y ∈ G2, x ≠ y → pre2 x + I.p x ≤ pre2 y ∨ pre2 y + I.p y ≤ pre2 x := by
    intro x hx y hy hxy
    exact prefix_disj G2 (fun k x => key k < key x) (fun a b c h1 h2 => lt_trans h1 h2)
      (fun a h => lt_irrefl _ h)
      (fun a _ b _ hab => by
        have : key a ≠ key b := fun h => hab (hkey' _ _ h)
        omega) _ x hx y hy hxy
  have d3 : ∀ x ∈ G3, ∀ y ∈ G3, x ≠ y → pre3 x + I.p x ≤ pre3 y ∨ pre3 y + I.p y ≤ pre3 x := by
    intro x hx y hy hxy
    exact prefix_disj G3 (fun k x => I.r x < I.r k ∨ (I.r k = I.r x ∧ key x < key k))
      (fun a b c h1 h2 => by rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> omega)
      (fun a h => by rcases h with h | h <;> omega)
      (fun a _ b _ hab => by
        have : key a ≠ key b := fun h => hab (hkey' _ _ h)
        omega) _ x hx y hy hxy
  have w1 : ∀ x ∈ G1, I.r x < lo ∧ lo + pre1 x + I.p x ≤ I.d x ∧ I.d x < hi := by
    intro x hx
    have hxJ := hsub1 hx
    obtain ⟨hg, hr, hd⟩ := hfact x hxJ
    have hx' := (Finset.mem_filter.1 hx).2
    refine ⟨?_, ?_, hx'.2⟩
    · by_contra hc; push Not at hc
      exact global_not_both P B x hg hc hr hx'.1 hx'.2.le
    · have t2 := (hpass x hxJ).2.1 hx'.1 hx'.2
      have : pre1 x + I.p x ≤ ∑ k ∈ J.filter (fun k => I.d k ≤ I.d x), I.p k := by
        have hnot : x ∉ G1.filter (fun k => I.d k < I.d x ∨ (I.d k = I.d x ∧ key k < key x)) := by
          intro h; rcases (Finset.mem_filter.1 h).2 with h | h <;> omega
        simp only [pre1]
        rw [add_comm, ← Finset.sum_insert hnot]
        apply Finset.sum_le_sum_of_subset
        intro z hz; rcases Finset.mem_insert.1 hz with rfl | hz
        · exact Finset.mem_filter.2 ⟨hJ' hxJ, le_rfl⟩
        · have := Finset.mem_filter.1 hz
          refine Finset.mem_filter.2 ⟨hJ' (hsub1 this.1), ?_⟩
          rcases this.2 with h | h <;> omega
      omega
  have w3 : ∀ x ∈ G3, lo < I.r x ∧ suf3 x + I.r x ≤ hi ∧ hi < I.d x ∧ I.p x ≤ suf3 x := by
    intro x hx
    have hxJ := hsub3 hx
    obtain ⟨hg, hr, hd⟩ := hfact x hxJ
    have hx' := (Finset.mem_filter.1 hx).2
    refine ⟨hx'.1, ?_, ?_, by rw [e3 x hx]; omega⟩
    · have t3 := (hpass x hxJ).2.2 hx'.1 hx'.2
      have : suf3 x ≤ ∑ k ∈ J.filter (fun k => I.r x ≤ I.r k), I.p k := by
        simp only [suf3]
        apply Finset.sum_le_sum_of_subset
        intro z hz
        have := Finset.mem_filter.1 hz
        refine Finset.mem_filter.2 ⟨hJ' (hsub3 this.1), ?_⟩
        rcases this.2 with h | h <;> omega
      omega
    · by_contra hc; push Not at hc
      exact global_not_both P B x hg hx'.1.le hx'.2 (by omega) hc
  have w2 : ∀ x ∈ J', x ∉ G1 → x ∉ G3 → I.r x ≤ lo ∧ hi ≤ I.d x := by
    intro x hx h1 h3
    obtain ⟨hg, hr, hd⟩ := hfact x hx
    constructor
    · by_contra hc; push Not at hc
      exact h3 (Finset.mem_filter.2 ⟨hx, hc, hr⟩)
    · by_contra hc; push Not at hc
      exact h1 (Finset.mem_filter.2 ⟨hx, hd, hc⟩)
  have mem2 : ∀ x ∈ J', x ∉ G1 → x ∉ G3 → x ∈ G2 := fun x hx h1 h3 =>
    Finset.mem_sdiff.2 ⟨Finset.mem_sdiff.2 ⟨hx, h1⟩, h3⟩
  have hjJ := hj
  refine ⟨?_, ?_, ?_⟩
  · rw [hst j]
    by_cases h1 : j ∈ G1
    · rw [if_pos h1]; have := w1 j h1; omega
    · rw [if_neg h1]
      by_cases h3 : j ∈ G3
      · rw [if_pos h3]; have := w3 j h3; have := b3 j h3; omega
      · rw [if_neg h3]; have := w2 j hj h1 h3; have := b2 j (mem2 j hj h1 h3); omega
  · rw [hst j]
    by_cases h1 : j ∈ G1
    · rw [if_pos h1]; have := w1 j h1; omega
    · rw [if_neg h1]
      by_cases h3 : j ∈ G3
      · rw [if_pos h3]; have := w3 j h3; have := b3 j h3; omega
      · rw [if_neg h3]; have := b2 j (mem2 j hj h1 h3); omega
  · intro k hk hjk
    rw [hst j, hst k]
    by_cases hj1 : j ∈ G1 <;> by_cases hk1 : k ∈ G1
    · rw [if_pos hj1, if_pos hk1]; have := d1 j hj1 k hk1 hjk; omega
    · rw [if_pos hj1, if_neg hk1]
      have := b1 j hj1
      by_cases hk3 : k ∈ G3
      · rw [if_pos hk3]; have := b3 k hk3; omega
      · rw [if_neg hk3]; omega
    · rw [if_neg hj1, if_pos hk1]
      have := b1 k hk1
      by_cases hj3 : j ∈ G3
      · rw [if_pos hj3]; have := b3 j hj3; have := w3 j hj3; omega
      · rw [if_neg hj3]; omega
    · rw [if_neg hj1, if_neg hk1]
      by_cases hj3 : j ∈ G3 <;> by_cases hk3 : k ∈ G3
      · rw [if_pos hj3, if_pos hk3]
        have := d3 j hj3 k hk3 hjk
        have := e3 j hj3; have := e3 k hk3; have := b3 j hj3; have := b3 k hk3
        omega
      · rw [if_pos hj3, if_neg hk3]
        have := b3 j hj3; have := b2 k (mem2 k hk hk1 hk3); have := w3 j hj3; omega
      · rw [if_neg hj3, if_pos hk3]
        have := b3 k hk3; have := b2 j (mem2 j hj hj1 hj3); have := w3 k hk3; omega
      · rw [if_neg hj3, if_neg hk3]
        have := d2 j (mem2 j hj hj1 hj3) k (mem2 k hk hk1 hk3) hjk; omega
end GR
end CoordBoundaries.Throughput
open Classical
namespace CoordBoundaries.Throughput
namespace GR
variable {I : Instance} {P : Partition I.T} {K : ℕ}
theorem globSched_some (q : ℕ) (key : Fin I.n → ℕ) (α : Assign I P) (j : Fin I.n) (i : Fin I.m)
    (S : ℝ) (h : P.globSched q key α j = some (i, S)) :
    ∃ B, α j = some (B, i) ∧ j ∈ P.survivors q α B i ∧
      S = (P.placeStart key (P.survivors q α B i) B j : ℝ) := by
  unfold Partition.globSched at h
  rcases hα : α j with _ | ⟨B, i'⟩
  · rw [hα] at h; exact absurd h (by simp)
  · rw [hα] at h
    simp only at h
    split_ifs at h with hs
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨B, rfl, hs, rfl⟩
theorem surv_assigned (q : ℕ) (α : Assign I P) (B : Fin P.len) (i : Fin I.m) (k : Fin I.n)
    (hk : k ∈ P.survivors q α B i) : α k = some (B, i) := by
  unfold Partition.survivors Partition.shortAssigned at hk
  exact (Finset.mem_filter.1 (Finset.mem_filter.1 hk).1).2.1
theorem surv_fact (s : ConfigSol I P K) (hI : I.Valid) (q : ℕ) (α : Assign I P)
    (hα : s.asgLaw q α ≠ 0) (B : Fin P.len) (i : Fin I.m) (k : Fin I.n)
    (hk : k ∈ P.survivors q α B i) : P.IsGlobal k ∧ I.r k < P.hi B ∧ P.lo B < I.d k := by
  have ha := surv_assigned q α B i k hk
  have hne := law_ne_zero s q α hα k
  rw [ha] at hne
  obtain ⟨hg, C, hC, S, hS⟩ := pos_exec s q k B i hne
  obtain ⟨h1, h2, h3, h4⟩ := store_exec s B C hC k i S hS
  have hp : (0 : ℝ) < I.p k := by exact_mod_cast (hI k).1
  refine ⟨hg, ?_, ?_⟩
  · have : (I.r k : ℝ) < P.hi B := by linarith
    exact_mod_cast this
  · have : (P.lo B : ℝ) < I.d k := by linarith
    exact_mod_cast this
theorem feasible_part (s : ConfigSol I P K) (hI : I.Valid) (q : ℕ) (key : Fin I.n → ℕ)
    (hkey : Function.Injective key) (α : Assign I P) (hα : s.asgLaw q α ≠ 0) :
    Feasible I (P.globSched q key α) := by
  have place_block := fun (B : Fin P.len) (i : Fin I.m) =>
    place_ok key hkey B (P.shortAssigned q α B i) (P.survivors q α B i)
      (Finset.filter_subset _ _) (fun j hj => (Finset.mem_filter.1 hj).2)
      (fun k hk => surv_fact s hI q α hα B i k hk)
  constructor
  · intro j i S h
    obtain ⟨B, hB, hs, rfl⟩ := globSched_some q key α j i S h
    obtain ⟨⟨a, b⟩, -, -⟩ := place_block B i j hs
    constructor
    · exact_mod_cast a
    · exact_mod_cast b
  · intro j k i S S' hjk hj hk
    obtain ⟨B, hB, hs, rfl⟩ := globSched_some q key α j i S hj
    obtain ⟨B', hB', hs', rfl⟩ := globSched_some q key α k i S' hk
    obtain ⟨-, ⟨l1, u1⟩, dj⟩ := place_block B i j hs
    obtain ⟨-, ⟨l2, u2⟩, -⟩ := place_block B' i k hs'
    rcases lt_trichotomy B B' with hlt | heq | hgt
    · left
      have := hi_le_lo P B B' hlt
      exact_mod_cast (show _ ≤ _ by omega)
    · subst heq
      rcases dj k hs' hjk with h | h
      · left; exact_mod_cast h
      · right; exact_mod_cast h
    · right
      have := hi_le_lo P B' B hgt
      exact_mod_cast (show _ ≤ _ by omega)
end GR
end CoordBoundaries.Throughput
open CoordBoundaries.Throughput in
theorem solution {I : Instance} (hI : I.Valid) {P : Partition I.T} {K Δ q : ℕ}
    (hq : 100 ≤ q) (s : ConfigSol I P K)
    (hΔ : 4 * ((Nat.log 2 I.T : ℝ) + 1) / eta q ^ 4 ≤ Δ) (hD₁ : s.DenseBlocks Δ q) :
    (∀ key : Fin I.n → ℕ, Function.Injective key →
      ∀ α : Assign I P, s.asgLaw q α ≠ 0 → Feasible I (P.globSched q key α)) ∧
    s.G - 5 * eta q * s.F ≤ ∑ α : Assign I P, s.asgLaw q α * (P.Aglob q α : ℝ) :=
  ⟨fun key hkey α hα => GR.feasible_part s hI q key hkey α hα, GR.expect_bound s hI hq hΔ hD₁⟩
