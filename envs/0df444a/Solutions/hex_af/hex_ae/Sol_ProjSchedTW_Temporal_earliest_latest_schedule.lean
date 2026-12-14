-- Prove2me | solution 1 for ProjSchedTW.Temporal.earliest_latest_schedule
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-13T23:42:22.701742+00:00
-- url     : https://prove2.me/submissions/16914029-05f6-4c15-bfa9-0369d19a661c

import Mathlib
import Definitions.hex_f1.hex_f5.Def_ProjSchedTW_Temporal_TimeQuantities
set_option autoImplicit false
namespace ProjSchedTW.Temporal
namespace ELS

variable {n : ℕ}

def seqLen (N : Network n) (W : ℕ → Fin (n+2)) (m : ℕ) : ℤ :=
  ∑ t ∈ Finset.range m, N.δ (W t) (W (t+1))

def IsSeqPath (N : Network n) (m : ℕ) (W : ℕ → Fin (n+2)) (i j : Fin (n+2)) : Prop :=
  (∀ t < m, (W t, W (t+1)) ∈ N.E) ∧ (∀ s ≤ m, ∀ t ≤ m, W s = W t → s = t) ∧ W 0 = i ∧ W m = j

lemma walkLength_ofSeq (N : Network n) (m : ℕ) (W : ℕ → Fin (n+2)) :
    walkLength N (fun k : Fin (m+1) => W k.val) = seqLen N W m := by
  unfold walkLength seqLen
  rw [← Fin.sum_univ_eq_sum_range (fun t => N.δ (W t) (W (t+1))) m]
  simp

lemma seq_of_path (N : Network n) {m : ℕ} (w : Fin (m+1) → Fin (n+2)) (hw : IsPath N w) :
    ∃ W : ℕ → Fin (n+2), IsSeqPath N m W (w 0) (w (Fin.last m)) ∧
      seqLen N W m = walkLength N w := by
  let W : ℕ → Fin (n+2) := fun t => w ⟨min t m, by omega⟩
  have hW : ∀ (t : ℕ) (h : t < m+1), W t = w ⟨t, h⟩ := by
    intro t h
    simp only [W]
    congr 1
    ext
    simp only
    omega
  refine ⟨W, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro t ht
    have := hw.1 ⟨t, ht⟩
    rw [hW t (by omega), hW (t+1) (by omega)]
    exact this
  · intro s hs t ht h
    rw [hW s (by omega), hW t (by omega)] at h
    have := congrArg Fin.val (hw.2 h)
    simpa using this
  · rw [hW 0 (by omega)]; rfl
  · rw [hW m (by omega)]; rfl
  · rw [← walkLength_ofSeq]
    have : (fun k : Fin (m+1) => W k.val) = w := by
      funext k
      rw [hW k.val k.isLt]
    rw [this]

lemma mem_pathLengths {N : Network n} {m : ℕ} {W : ℕ → Fin (n+2)} {i j : Fin (n+2)}
    (h : IsSeqPath N m W i j) : seqLen N W m ∈ pathLengths N i j := by
  classical
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hinj : Function.Injective (fun k : Fin (m+1) => W k.val) := by
    intro a b hab
    exact Fin.ext (h2 a (by omega) b (by omega) hab)
  have hm : m < n+2 := by
    have := Fintype.card_le_of_injective _ hinj
    simp at this
    omega
  unfold pathLengths
  rw [Finset.mem_image]
  refine ⟨⟨⟨m, hm⟩, fun k => W k.val⟩, ?_, ?_⟩
  · rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ⟨?_, hinj⟩, ?_, ?_⟩
    · intro k
      exact h1 k.val k.isLt
    · exact h3
    · exact h4
  · exact walkLength_ofSeq N m W

lemma le_dist {N : Network n} {m : ℕ} {W : ℕ → Fin (n+2)} {i j : Fin (n+2)}
    (h : IsSeqPath N m W i j) : ((seqLen N W m : ℤ) : WithBot ℤ) ≤ dist N i j :=
  Finset.le_max (mem_pathLengths h)

lemma dist_ne_bot {N : Network n} {m : ℕ} {W : ℕ → Fin (n+2)} {i j : Fin (n+2)}
    (h : IsSeqPath N m W i j) : dist N i j ≠ ⊥ := by
  intro hb
  have := le_dist h
  rw [hb] at this
  exact absurd (le_bot_iff.mp this) WithBot.coe_ne_bot

lemma exists_path {N : Network n} {i j : Fin (n+2)} (h : dist N i j ≠ ⊥) :
    ∃ (m : ℕ) (W : ℕ → Fin (n+2)), IsSeqPath N m W i j ∧
      dist N i j = ((seqLen N W m : ℤ) : WithBot ℤ) := by
  classical
  obtain ⟨a, ha⟩ := WithBot.ne_bot_iff_exists.mp h
  have hmem : a ∈ pathLengths N i j := Finset.mem_of_max ha.symm
  unfold pathLengths at hmem
  rw [Finset.mem_image] at hmem
  obtain ⟨w, hw, hwl⟩ := hmem
  rw [Finset.mem_filter] at hw
  obtain ⟨_, hpath, h0, hl⟩ := hw
  obtain ⟨W, hW, hlen⟩ := seq_of_path N w.2 hpath
  rw [h0, hl] at hW
  refine ⟨w.1.val, W, hW, ?_⟩
  rw [← ha, hlen, hwl]

lemma tele (N : Network n) (X : Fin (n+2) → ℝ) (m : ℕ) (W : ℕ → Fin (n+2))
    (h : ∀ t < m, (N.δ (W t) (W (t+1)) : ℝ) ≤ X (W (t+1)) - X (W t)) :
    (seqLen N W m : ℝ) ≤ X (W m) - X (W 0) := by
  have h2 : ∑ t ∈ Finset.range m, (X (W (t+1)) - X (W t)) = X (W m) - X (W 0) :=
    Finset.sum_range_sub (fun t => X (W t)) m
  rw [← h2]
  unfold seqLen
  push_cast
  exact Finset.sum_le_sum (fun t ht => h t (Finset.mem_range.mp ht))

lemma cyc_le {N : Network n} (hL : ¬ HasPositiveCycle N) (C : ℕ → Fin (n+2)) (q : ℕ)
    (hq : 0 < q) (h1 : ∀ t < q, (C t, C (t+1)) ∈ N.E) (h2 : C 0 = C q)
    (h3 : ∀ s < q, ∀ t < q, C s = C t → s = t) : seqLen N C q ≤ 0 := by
  by_contra hpos
  push Not at hpos
  apply hL
  refine ⟨q, fun k : Fin (q+1) => C k.val, ⟨?_, hq, ?_, ?_⟩, ?_⟩
  · intro k
    exact h1 k.val k.isLt
  · exact h2
  · intro a b hab
    have hab' : C a.val = C b.val := hab
    exact Fin.ext (h3 a.val a.isLt b.val b.isLt hab')
  · rw [walkLength_ofSeq]; exact hpos

def extE (W : ℕ → Fin (n+2)) (m : ℕ) (c : Fin (n+2)) : ℕ → Fin (n+2) :=
  fun t => if t ≤ m then W t else c

lemma append_path {N : Network n} {m : ℕ} {W : ℕ → Fin (n+2)} {a b : Fin (n+2)}
    (c : Fin (n+2)) (h : IsSeqPath N m W a b)
    (hnot : ∀ k ≤ m, W k ≠ c) (he : (b, c) ∈ N.E) :
    IsSeqPath N (m+1) (extE W m c) a c ∧
      seqLen N (extE W m c) (m+1) = seqLen N W m + N.δ b c := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have e1 : ∀ t ≤ m, extE W m c t = W t := fun t ht => by simp [extE, ht]
  have e2 : extE W m c (m+1) = c := by simp [extE]
  refine ⟨⟨?_, ?_, ?_, e2⟩, ?_⟩
  · intro t ht
    by_cases htm : t < m
    · rw [e1 t htm.le, e1 (t+1) htm]; exact h1 t htm
    · have : t = m := by omega
      rw [this, e1 m le_rfl, e2, h4]; exact he
  · intro s hs t ht hst
    by_cases hs' : s ≤ m <;> by_cases ht' : t ≤ m
    · rw [e1 s hs', e1 t ht'] at hst; exact h2 s hs' t ht' hst
    · have : t = m+1 := by omega
      rw [e1 s hs', this, e2] at hst; exact absurd hst (hnot s hs')
    · have : s = m+1 := by omega
      rw [e1 t ht', this, e2] at hst; exact absurd hst.symm (hnot t ht')
    · omega
  · rw [e1 0 (by omega)]; exact h3
  · unfold seqLen
    rw [Finset.sum_range_succ]
    congr 1
    · apply Finset.sum_congr rfl
      intro t ht
      have := Finset.mem_range.mp ht
      rw [e1 t (by omega), e1 (t+1) (by omega)]
    · rw [e1 m le_rfl, e2, h4]

def preE (W : ℕ → Fin (n+2)) (c : Fin (n+2)) : ℕ → Fin (n+2) :=
  fun t => if t = 0 then c else W (t-1)

lemma preE_zero (W : ℕ → Fin (n+2)) (c : Fin (n+2)) : preE W c 0 = c := by simp [preE]
lemma preE_succ (W : ℕ → Fin (n+2)) (c : Fin (n+2)) (t : ℕ) : preE W c (t+1) = W t := by
  simp [preE]

lemma prepend_path {N : Network n} {m : ℕ} {W : ℕ → Fin (n+2)} {a b : Fin (n+2)}
    (c : Fin (n+2)) (h : IsSeqPath N m W a b)
    (hnot : ∀ k ≤ m, W k ≠ c) (he : (c, a) ∈ N.E) :
    IsSeqPath N (m+1) (preE W c) c b ∧
      seqLen N (preE W c) (m+1) = seqLen N W m + N.δ c a := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨⟨?_, ?_, preE_zero W c, ?_⟩, ?_⟩
  · intro t ht
    cases t with
    | zero => rw [preE_zero, preE_succ, h3]; exact he
    | succ s => rw [preE_succ, preE_succ]; exact h1 s (by omega)
  · intro s hs t ht hst
    cases s with
    | zero =>
      cases t with
      | zero => rfl
      | succ t' =>
        rw [preE_zero, preE_succ] at hst
        exact absurd hst.symm (hnot t' (by omega))
    | succ s' =>
      cases t with
      | zero =>
        rw [preE_zero, preE_succ] at hst
        exact absurd hst (hnot s' (by omega))
      | succ t' =>
        rw [preE_succ, preE_succ] at hst
        have := h2 s' (by omega) t' (by omega) hst
        omega
  · rw [preE_succ]; exact h4
  · unfold seqLen
    rw [Finset.sum_range_succ']
    rw [preE_zero, preE_succ, h3]
    congr 1

lemma fwd {N : Network n} (hL : ¬ HasPositiveCycle N) {m : ℕ} {W : ℕ → Fin (n+2)}
    {i j : Fin (n+2)} (h : IsSeqPath N m W 0 i) (he : (i, j) ∈ N.E) :
    ∃ (m' : ℕ) (W' : ℕ → Fin (n+2)), IsSeqPath N m' W' 0 j ∧
      seqLen N W m + N.δ i j ≤ seqLen N W' m' := by
  by_cases hk : ∃ k ≤ m, W k = j
  · obtain ⟨k, hkm, hkj⟩ := hk
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hkm
    obtain ⟨h1, h2, h3, h4⟩ := h
    let C : ℕ → Fin (n+2) := fun t => if t ≤ r then W (k+t) else j
    have hC1 : ∀ t ≤ r, C t = W (k+t) := fun t ht => by simp [C, ht]
    have hC2 : C (r+1) = j := by simp [C]
    have hcyc : seqLen N C (r+1) ≤ 0 := by
      apply cyc_le hL C (r+1) (by omega)
      · intro t ht
        by_cases htr : t < r
        · rw [hC1 t htr.le, hC1 (t+1) htr]
          exact h1 (k+t) (by omega)
        · have : t = r := by omega
          rw [this, hC1 r le_rfl, hC2, h4]; exact he
      · rw [hC2, hC1 0 (by omega)]; simpa using hkj
      · intro s hs t ht hst
        rw [hC1 s (by omega), hC1 t (by omega)] at hst
        have := h2 (k+s) (by omega) (k+t) (by omega) hst
        omega
    have hsplit : seqLen N W (k+r) = seqLen N W k + seqLen N (fun t => W (k+t)) r := by
      unfold seqLen
      exact Finset.sum_range_add _ _ _
    have hCsum : seqLen N C (r+1) = seqLen N (fun t => W (k+t)) r + N.δ i j := by
      unfold seqLen
      rw [Finset.sum_range_succ]
      congr 1
      · apply Finset.sum_congr rfl
        intro t ht
        have := Finset.mem_range.mp ht
        have e1 := hC1 t (by omega)
        have e2 := hC1 (t+1) (by omega)
        simp only [e1, e2]
      · rw [hC1 r le_rfl, hC2, h4]
    refine ⟨k, W, ⟨?_, ?_, h3, hkj⟩, ?_⟩
    · intro t ht; exact h1 t (by omega)
    · intro s hs t ht hst; exact h2 s (by omega) t (by omega) hst
    · rw [hsplit]
      rw [hCsum] at hcyc
      linarith
  · push Not at hk
    obtain ⟨a1, a2⟩ := append_path j h hk he
    exact ⟨m+1, extE W m j, a1, by rw [a2]⟩

lemma bwd {N : Network n} (hL : ¬ HasPositiveCycle N) {m : ℕ} {W : ℕ → Fin (n+2)}
    {i j : Fin (n+2)} (h : IsSeqPath N m W j 0) (he : (i, j) ∈ N.E) :
    ∃ (m' : ℕ) (W' : ℕ → Fin (n+2)), IsSeqPath N m' W' i 0 ∧
      seqLen N W m + N.δ i j ≤ seqLen N W' m' := by
  by_cases hk : ∃ k ≤ m, W k = i
  · obtain ⟨k, hkm, hki⟩ := hk
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hkm
    obtain ⟨h1, h2, h3, h4⟩ := h
    have hcyc : seqLen N (preE W i) (k+1) ≤ 0 := by
      apply cyc_le hL (preE W i) (k+1) (by omega)
      · intro t ht
        cases t with
        | zero => rw [preE_zero, preE_succ, h3]; exact he
        | succ s => rw [preE_succ, preE_succ]; exact h1 s (by omega)
      · rw [preE_zero, preE_succ, hki]
      · intro s hs t ht hst
        cases s with
        | zero =>
          cases t with
          | zero => rfl
          | succ t' =>
            rw [preE_zero, preE_succ] at hst
            have := h2 k (by omega) t' (by omega) (by rw [hki, hst])
            omega
        | succ s' =>
          cases t with
          | zero =>
            rw [preE_zero, preE_succ] at hst
            have := h2 k (by omega) s' (by omega) (by rw [hki, hst])
            omega
          | succ t' =>
            rw [preE_succ, preE_succ] at hst
            have := h2 s' (by omega) t' (by omega) hst
            omega
    have hsplit : seqLen N W (k+r) = seqLen N W k + seqLen N (fun t => W (k+t)) r := by
      unfold seqLen
      exact Finset.sum_range_add _ _ _
    have hCsum : seqLen N (preE W i) (k+1) = seqLen N W k + N.δ i j := by
      unfold seqLen
      simp only [Finset.sum_range_succ', preE_zero, preE_succ, h3]
    refine ⟨r, fun t => W (k+t), ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro t ht; exact h1 (k+t) (by omega)
    · intro s hs t ht hst; have := h2 (k+s) (by omega) (k+t) (by omega) hst; omega
    · simpa using hki
    · exact h4
    · rw [hsplit]
      rw [hCsum] at hcyc
      linarith
  · push Not at hk
    obtain ⟨a1, a2⟩ := prepend_path i h hk he
    exact ⟨m+1, preE W i, a1, by rw [a2]⟩

lemma plus_mono (N : Network n) (L : ℤ) {a b : Fin (n+2)} (h : (a, b) ∈ N.E) :
    (a, b) ∈ (N.plus L).E ∧ N.δ a b ≤ (N.plus L).δ a b := by
  refine ⟨Finset.mem_insert_of_mem h, ?_⟩
  by_cases h1 : a = Fin.last (n+1) ∧ b = 0
  · obtain ⟨rfl, rfl⟩ := h1
    simp [Network.plus, h]
  · simp [Network.plus, h1]

lemma plus_delta_eq (N : Network n) (L : ℤ) {a b : Fin (n+2)}
    (h : ¬ (a = Fin.last (n+1) ∧ b = 0)) : (N.plus L).δ a b = N.δ a b := by
  simp [Network.plus, h]

lemma plus_last_delta (N : Network n) (L : ℤ) :
    (N.plus L).δ (Fin.last (n+1)) 0 =
      if (Fin.last (n+1), (0 : Fin (n+2))) ∈ N.E then max (N.δ (Fin.last (n+1)) 0) (-L)
      else -L := by
  simp [Network.plus]

lemma plus_last_ge (N : Network n) (L : ℤ) : -L ≤ (N.plus L).δ (Fin.last (n+1)) 0 := by
  rw [plus_last_delta]
  split_ifs
  · exact le_max_right _ _
  · exact le_rfl

lemma plus_mem (N : Network n) (L : ℤ) {a b : Fin (n+2)} (h : (a, b) ∈ (N.plus L).E) :
    (a, b) ∈ N.E ∨ (a = Fin.last (n+1) ∧ b = 0) := by
  rcases Finset.mem_insert.mp h with h | h
  · right
    simpa using h
  · left; exact h

lemma lift_plus {N : Network n} (L : ℤ) {m : ℕ} {W : ℕ → Fin (n+2)} {a b : Fin (n+2)}
    (h : IsSeqPath N m W a b) : IsSeqPath (N.plus L) m W a b :=
  ⟨fun t ht => (plus_mono N L (h.1 t ht)).1, h.2.1, h.2.2.1, h.2.2.2⟩

lemma seqLen_mono {N : Network n} (L : ℤ) {m : ℕ} {W : ℕ → Fin (n+2)} {a b : Fin (n+2)}
    (h : IsSeqPath N m W a b) : seqLen N W m ≤ seqLen (N.plus L) W m := by
  unfold seqLen
  exact Finset.sum_le_sum (fun t ht => (plus_mono N L (h.1 t (Finset.mem_range.mp ht))).2)

theorem main {n : ℕ} (P : Project n) (hP : P.StandingAssumption)
    (L : ℤ) (hL : ¬ HasPositiveCycle (P.N.plus L)) :
    (∀ i, dist (P.N.plus L) 0 i ≠ ⊥ ∧ dist (P.N.plus L) i 0 ≠ ⊥) ∧
    IsTimeFeasible P.N (fun i => (P.ES L i : ℝ)) ∧
    (∀ S : Fin (n + 2) → ℝ, IsTimeFeasible P.N S → ∀ i, (P.ES L i : ℝ) ≤ S i) ∧
    IsTimeFeasible P.N (fun i => (P.LS L i : ℝ)) ∧
    P.LS L (Fin.last (n + 1)) ≤ L ∧
    (∀ S : Fin (n + 2) → ℝ, IsTimeFeasible P.N S → S (Fin.last (n + 1)) ≤ L →
      ∀ i, S i ≤ (P.LS L i : ℝ)) := by
  have hfin0 : ∀ i, dist (P.N.plus L) 0 i ≠ ⊥ := by
    intro i
    obtain ⟨⟨m, w, hw, h0, hl, _⟩, _⟩ := hP i
    obtain ⟨W, hW, _⟩ := seq_of_path P.N w hw
    rw [h0, hl] at hW
    exact dist_ne_bot (lift_plus L hW)
  have hlast : (Fin.last (n+1), (0 : Fin (n+2))) ∈ (P.N.plus L).E := by
    simp [Network.plus]
  have hfin1 : ∀ i, dist (P.N.plus L) i 0 ≠ ⊥ := by
    intro i
    obtain ⟨_, ⟨m, w, hw, h0, hl, _⟩⟩ := hP i
    obtain ⟨W, hW, _⟩ := seq_of_path P.N w hw
    rw [h0, hl] at hW
    have hW' := lift_plus L hW
    by_cases hk : ∃ k ≤ m, W k = 0
    · obtain ⟨k, hkm, hk0⟩ := hk
      exact dist_ne_bot ⟨fun t ht => hW'.1 t (by omega),
        fun s hs t ht => hW'.2.1 s (by omega) t (by omega), hW'.2.2.1, hk0⟩
    · push Not at hk
      obtain ⟨a1, _⟩ := append_path 0 hW' hk hlast
      exact dist_ne_bot a1
  have hE : ∀ i, dist (P.N.plus L) 0 i = ((P.ES L i : ℤ) : WithBot ℤ) := by
    intro i
    obtain ⟨a, ha⟩ := WithBot.ne_bot_iff_exists.mp (hfin0 i)
    rw [Project.ES, ← ha]
    simp
  have hD : ∀ i, dist (P.N.plus L) i 0 = ((-(P.LS L i) : ℤ) : WithBot ℤ) := by
    intro i
    obtain ⟨a, ha⟩ := WithBot.ne_bot_iff_exists.mp (hfin1 i)
    rw [Project.LS, ← ha]
    simp
  have hES_nonneg : ∀ i, 0 ≤ P.ES L i := by
    intro i
    obtain ⟨⟨m, w, hw, h0, hl, hlen⟩, _⟩ := hP i
    obtain ⟨W, hW, hs⟩ := seq_of_path P.N w hw
    rw [h0, hl] at hW
    have h1 := le_dist (lift_plus L hW)
    have h2 := seqLen_mono L hW
    rw [hE i] at h1
    have h3 := WithBot.coe_le_coe.mp h1
    omega
  have hES_arc : ∀ a b, (a, b) ∈ (P.N.plus L).E →
      P.ES L a + (P.N.plus L).δ a b ≤ P.ES L b := by
    intro a b hab
    obtain ⟨m, W, hW, hd⟩ := exists_path (hfin0 a)
    rw [hE a] at hd
    have hs := WithBot.coe_injective hd
    obtain ⟨m', W', hW', hle⟩ := fwd hL hW hab
    have h1 := le_dist hW'
    rw [hE b] at h1
    have h2 := WithBot.coe_le_coe.mp h1
    omega
  have hLS_arc : ∀ a b, (a, b) ∈ (P.N.plus L).E →
      P.LS L a + (P.N.plus L).δ a b ≤ P.LS L b := by
    intro a b hab
    obtain ⟨m, W, hW, hd⟩ := exists_path (hfin1 b)
    rw [hD b] at hd
    have hs := WithBot.coe_injective hd
    obtain ⟨m', W', hW', hle⟩ := bwd hL hW hab
    have h1 := le_dist hW'
    rw [hD a] at h1
    have h2 := WithBot.coe_le_coe.mp h1
    omega
  have hES0 : P.ES L 0 = 0 := by
    obtain ⟨m, W, hW, hd⟩ := exists_path (hfin0 0)
    have hm : m = 0 := (hW.2.1 0 (by omega) m le_rfl (by rw [hW.2.2.1, hW.2.2.2])).symm
    subst hm
    rw [hE 0] at hd
    have : seqLen (P.N.plus L) W 0 = 0 := by simp [seqLen]
    rw [this] at hd
    exact WithBot.coe_injective hd
  have hLS0 : P.LS L 0 = 0 := by
    have := WithBot.coe_injective ((hD 0).symm.trans (hE 0))
    omega
  have hdual : ∀ X : Fin (n+2) → ℝ,
      (∀ a b, (a, b) ∈ (P.N.plus L).E → (((P.N.plus L).δ a b : ℤ) : ℝ) ≤ X b - X a) →
      ∀ i, ((-(P.LS L i) : ℤ) : ℝ) ≤ X 0 - X i := by
    intro X hX i
    obtain ⟨m, W, hW, hd⟩ := exists_path (hfin1 i)
    rw [hD i] at hd
    have hs := WithBot.coe_injective hd
    have h1 := tele (P.N.plus L) X m W (fun t ht => hX _ _ (hW.1 t ht))
    rw [hW.2.2.1, hW.2.2.2, ← hs] at h1
    exact h1
  have hSM : ∀ S : Fin (n+2) → ℝ, IsTimeFeasible P.N S → S (Fin.last (n+1)) ≤ L →
      ∀ a b, (a, b) ∈ (P.N.plus L).E → (((P.N.plus L).δ a b : ℤ) : ℝ) ≤ S b - S a := by
    intro S hS hSL a b hab
    by_cases hc : a = Fin.last (n+1) ∧ b = 0
    · obtain ⟨rfl, rfl⟩ := hc
      have h0 : S 0 = 0 := hS.1.1
      rw [plus_last_delta]
      split_ifs with h1
      · push_cast
        exact max_le (hS.2 _ h1) (by rw [h0]; linarith)
      · push_cast
        rw [h0]; linarith
    · rw [plus_delta_eq P.N L hc]
      rcases plus_mem P.N L hab with h | h
      · exact hS.2 (a, b) h
      · exact absurd h hc
  have hEmin : ∀ S : Fin (n+2) → ℝ, IsTimeFeasible P.N S → ∀ i, (P.ES L i : ℝ) ≤ S i := by
    intro S hS i
    obtain ⟨m, W, hW, hd⟩ := exists_path (hfin0 i)
    rw [hE i] at hd
    have hs := WithBot.coe_injective hd
    have h1 := tele (P.N.plus L) S m W (fun t ht => by
      have harc := hW.1 t ht
      have hne : W (t+1) ≠ 0 := by
        intro h0
        have := hW.2.1 0 (by omega) (t+1) (by omega) (by rw [hW.2.2.1, h0])
        omega
      have hc : ¬ (W t = Fin.last (n+1) ∧ W (t+1) = 0) := fun h => hne h.2
      rw [plus_delta_eq P.N L hc]
      rcases plus_mem P.N L harc with h | h
      · exact hS.2 (W t, W (t+1)) h
      · exact absurd h hc)
    rw [hW.2.2.1, hW.2.2.2, ← hs, hS.1.1] at h1
    linarith
  have hES_feas : IsTimeFeasible P.N (fun i => (P.ES L i : ℝ)) := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · show ((P.ES L 0 : ℤ) : ℝ) = 0
      rw [hES0]; simp
    · intro i
      show (0:ℝ) ≤ ((P.ES L i : ℤ) : ℝ)
      exact_mod_cast hES_nonneg i
    · intro e he
      have h1 := hES_arc e.1 e.2 (plus_mono P.N L (a := e.1) (b := e.2) he).1
      have h2 := (plus_mono P.N L (a := e.1) (b := e.2) he).2
      have h3 : P.N.δ e.1 e.2 ≤ P.ES L e.2 - P.ES L e.1 := by omega
      show (P.N.δ e.1 e.2 : ℝ) ≤ ((P.ES L e.2 : ℤ) : ℝ) - ((P.ES L e.1 : ℤ) : ℝ)
      exact_mod_cast h3
  have hLS_last : P.LS L (Fin.last (n+1)) ≤ L := by
    have h1 := hLS_arc _ _ hlast
    have h2 := plus_last_ge P.N L
    omega
  refine ⟨fun i => ⟨hfin0 i, hfin1 i⟩, hES_feas, hEmin, ?_, hLS_last, ?_⟩
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · show ((P.LS L 0 : ℤ) : ℝ) = 0
      rw [hLS0]; simp
    · intro i
      show (0:ℝ) ≤ ((P.LS L i : ℤ) : ℝ)
      have h1 := hdual (fun i => (P.ES L i : ℝ)) (fun a b hab => by
        have := hES_arc a b hab
        have h' : (P.N.plus L).δ a b ≤ P.ES L b - P.ES L a := by omega
        exact_mod_cast h') i
      have h2 : ((P.ES L 0 : ℤ) : ℝ) = 0 := by rw [hES0]; simp
      have h3 : (0:ℝ) ≤ ((P.ES L i : ℤ) : ℝ) := by exact_mod_cast hES_nonneg i
      push_cast at h1
      linarith
    · intro e he
      have h1 := hLS_arc e.1 e.2 (plus_mono P.N L (a := e.1) (b := e.2) he).1
      have h2 := (plus_mono P.N L (a := e.1) (b := e.2) he).2
      have h3 : P.N.δ e.1 e.2 ≤ P.LS L e.2 - P.LS L e.1 := by omega
      show (P.N.δ e.1 e.2 : ℝ) ≤ ((P.LS L e.2 : ℤ) : ℝ) - ((P.LS L e.1 : ℤ) : ℝ)
      exact_mod_cast h3
  · intro S hS hSL i
    have h1 := hdual S (hSM S hS hSL) i
    rw [hS.1.1] at h1
    push_cast at h1
    linarith

end ELS
end ProjSchedTW.Temporal

theorem solution {n : ℕ} (P : ProjSchedTW.Temporal.Project n) (hP : P.StandingAssumption)
    (L : ℤ) (hL : ¬ ProjSchedTW.Temporal.HasPositiveCycle (P.N.plus L)) :
    (∀ i, ProjSchedTW.Temporal.dist (P.N.plus L) 0 i ≠ ⊥ ∧
      ProjSchedTW.Temporal.dist (P.N.plus L) i 0 ≠ ⊥) ∧
    ProjSchedTW.Temporal.IsTimeFeasible P.N (fun i => (P.ES L i : ℝ)) ∧
    (∀ S : Fin (n + 2) → ℝ, ProjSchedTW.Temporal.IsTimeFeasible P.N S →
      ∀ i, (P.ES L i : ℝ) ≤ S i) ∧
    ProjSchedTW.Temporal.IsTimeFeasible P.N (fun i => (P.LS L i : ℝ)) ∧
    P.LS L (Fin.last (n + 1)) ≤ L ∧
    (∀ S : Fin (n + 2) → ℝ, ProjSchedTW.Temporal.IsTimeFeasible P.N S →
      S (Fin.last (n + 1)) ≤ L → ∀ i, S i ≤ (P.LS L i : ℝ)) :=
  ProjSchedTW.Temporal.ELS.main P hP L hL
