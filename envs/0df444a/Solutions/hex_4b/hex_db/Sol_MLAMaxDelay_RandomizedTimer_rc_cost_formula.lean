-- Prove2me | solution 1 for MLAMaxDelay.RandomizedTimer.rc_cost_formula
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:52:03.022734+00:00
-- url     : https://prove2.me/submissions/374445fc-3be0-46dd-b247-443e12e2cf54

import Theorems.hex_88.hex_40.Thm_MLAMaxDelay_RandomizedTimer_rc_busy_block_cost_ge

open MLAMaxDelay.RandomizedTimer
open scoped List
set_option linter.unusedSectionVars false

namespace RC_MG

variable {V : Type} [Fintype V] [DecidableEq V]

lemma mem_footprint (T : WeightedTree V) (I : Input V) (A : Finset ℕ) (v : V) :
    v ∈ footprint T I A ↔ v = T.root ∨
      ∃ r ∈ A, HarelTarjan.Compressed.IsAncestor T.toRootedTree v (I.location r) := by
  unfold footprint; simp

lemma mem_cleared (I : Input V) (R : Finset ℕ) (s : Service V) (r : ℕ) :
    r ∈ cleared I R s ↔ r ∈ R ∧ I.arrival r ≤ s.1 ∧ I.location r ∈ s.2 := by
  unfold cleared; simp

lemma sw_nonneg (T : WeightedTree V) (S : Finset V) : 0 ≤ spatialWeight T S :=
  Finset.sum_nonneg (fun v hv => T.nonneg v (Finset.ne_of_mem_erase hv))

lemma sw_mono (T : WeightedTree V) {S S' : Finset V} (h : S ⊆ S') :
    spatialWeight T S ≤ spatialWeight T S' :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset_erase _ h)
    (fun v hv _ => T.nonneg v (Finset.ne_of_mem_erase hv))

lemma root_mem_fp (T : WeightedTree V) (I : Input V) (A : Finset ℕ) :
    T.root ∈ footprint T I A := (mem_footprint T I A _).2 (Or.inl rfl)

lemma loc_mem_fp (T : WeightedTree V) (I : Input V) {A : Finset ℕ} {r : ℕ} (hr : r ∈ A) :
    I.location r ∈ footprint T I A :=
  (mem_footprint T I A _).2 (Or.inr ⟨r, hr, 0, rfl⟩)

lemma fp_rooted (T : WeightedTree V) (I : Input V) (A : Finset ℕ) :
    RootedService T.toRootedTree (footprint T I A) := by
  refine ⟨root_mem_fp T I A, fun v hv => ?_⟩
  rcases (mem_footprint T I A v).1 hv with h | ⟨r, hr, i, hi⟩
  · subst h; rw [T.parent_root]; exact root_mem_fp T I A
  · exact (mem_footprint T I A _).2
      (Or.inr ⟨r, hr, i+1, by rw [Function.iterate_succ_apply', hi]⟩)

lemma iter_root (T : WeightedTree V) (i : ℕ) : T.parent^[i] T.root = T.root :=
  Function.iterate_fixed T.parent_root i

lemma fp_sub (T : WeightedTree V) (I : Input V) {A : Finset ℕ} {r : ℕ}
    (h : I.location r ∈ footprint T I A) : footprint T I {r} ⊆ footprint T I A := by
  intro v hv
  rcases (mem_footprint T I _ v).1 hv with h1 | ⟨r', hr', i, hi⟩
  · rw [h1]; exact root_mem_fp T I A
  · rw [Finset.mem_singleton] at hr'; subst hr'
    rcases (mem_footprint T I A _).1 h with h2 | ⟨u, hu, j, hj⟩
    · rw [h2, iter_root] at hi; rw [← hi]; exact root_mem_fp T I A
    · exact (mem_footprint T I A _).2
        (Or.inr ⟨u, hu, i + j, by rw [Function.iterate_add_apply, hj, hi]⟩)

lemma weight_zero_of_kappa_zero (T : WeightedTree V) (I : Input V) {u : ℕ}
    (hu : kappa T I {u} = 0) {v : V} (hv : v ∈ footprint T I {u}) (hvr : v ≠ T.root) :
    T.weight v = 0 := by
  unfold kappa spatialWeight at hu
  exact (Finset.sum_eq_zero_iff_of_nonneg
    (fun w hw => T.nonneg w (Finset.ne_of_mem_erase hw))).1 hu v (Finset.mem_erase.2 ⟨hvr, hv⟩)

lemma sw_zero_fp (T : WeightedTree V) (I : Input V) (A : Finset ℕ)
    (hA : ∀ u ∈ A, kappa T I {u} = 0) : spatialWeight T (footprint T I A) = 0 := by
  unfold spatialWeight
  apply Finset.sum_eq_zero
  intro v hv
  obtain ⟨hvr, hv⟩ := Finset.mem_erase.1 hv
  rcases (mem_footprint T I A v).1 hv with h | ⟨u, hu, hi⟩
  · exact absurd h hvr
  · exact weight_zero_of_kappa_zero T I (hA u hu)
      ((mem_footprint T I _ _).2 (Or.inr ⟨u, Finset.mem_singleton_self u, hi⟩)) hvr

lemma pos_not_mem_fp (T : WeightedTree V) (I : Input V) (A : Finset ℕ)
    (hA : ∀ u ∈ A, kappa T I {u} = 0) {r : ℕ} (hr : 0 < kappa T I {r}) :
    I.location r ∉ footprint T I A := by
  intro h
  have := sw_mono T (fp_sub T I h)
  rw [sw_zero_fp T I A hA] at this
  unfold kappa at hr; linarith

lemma firstArrival_eq (I : Input V) (B : Finset ℕ) (hB : B.Nonempty) (t : ℝ)
    (h : ∀ r ∈ B, I.arrival r = t) : firstArrival I B = t := by
  unfold firstArrival
  rw [dif_pos hB]
  apply le_antisymm
  · obtain ⟨r, hr⟩ := hB
    exact (Finset.min'_le _ _ (Finset.mem_image_of_mem _ hr)).trans (h r hr).le
  · apply Finset.le_min'
    intro y hy
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hy
    exact (h r hr).ge

lemma le_lastArrival (I : Input V) {B : Finset ℕ} {r : ℕ} (hr : r ∈ B) :
    I.arrival r ≤ lastArrival I B := by
  unfold lastArrival
  rw [dif_pos ⟨r, hr⟩]
  exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ hr)

lemma pair_tail {z s : Service V} {rest : Schedule V} (h : [z, s] <+ s :: rest) (hzs : z ≠ s) :
    [z, s] <+ rest := by
  rcases List.sublist_cons_iff.1 h with h | ⟨r', hr', -⟩
  · exact h
  · simp at hr'; exact absurd hr'.1 hzs

lemma pair_tail' {z x s : Service V} {rest : Schedule V} (h : [z, x] <+ s :: rest) (hzs : z ≠ s) :
    [z, x] <+ rest := by
  rcases List.sublist_cons_iff.1 h with h | ⟨r', hr', -⟩
  · exact h
  · simp at hr'; exact absurd hr'.1 hzs

theorem G (T : WeightedTree V) (I : Input V) :
    ∀ (M : Schedule V) (RI RJ : Finset ℕ),
    M.Pairwise (fun s t => s.1 ≤ t.1) → M.Nodup →
    (∀ s ∈ M, ¬ 0 < spatialWeight T s.2 →
      spatialWeight T s.2 = 0 ∧ ∀ r, 0 < kappa T I {r} → I.location r ∉ s.2) →
    (∀ r, r ∈ RJ ↔ r ∈ RI ∧ 0 < kappa T I {r}) →
    (∀ r ∈ RI, ¬ 0 < kappa T I {r} → ∃ z ∈ M, ¬ 0 < spatialWeight T z.2 ∧
        z.1 = I.arrival r ∧ I.location r ∈ z.2 ∧
        ∀ x ∈ M, 0 < spatialWeight T x.2 → I.arrival r ≤ x.1 → [z, x] <+ M) →
    ((traceFrom T I RI M).map (fun e => e.2.2)).sum =
      ((traceFrom T I RJ (M.filter (fun s => decide (0 < spatialWeight T s.2)))).map
        (fun e => e.2.2)).sum ∧
    remainingAfter I RI M =
      remainingAfter I RJ (M.filter (fun s => decide (0 < spatialWeight T s.2)))
  | [], RI, RJ, _, _, _, hRJ, hinv => by
    have : RI = RJ := by
      ext r; rw [hRJ]
      constructor
      · intro hr; refine ⟨hr, ?_⟩; by_contra hk
        obtain ⟨z, hz, -⟩ := hinv r hr hk; simp at hz
      · exact fun h => h.1
    subst this
    simp [traceFrom, remainingAfter]
  | s :: rest, RI, RJ, hsort, hnd, hZ, hRJ, hinv => by
    obtain ⟨-, hsort'⟩ := List.pairwise_cons.1 hsort
    obtain ⟨hs_nm, hnd'⟩ := List.nodup_cons.1 hnd
    by_cases hX : 0 < spatialWeight T s.2
    · have hBeq : cleared I RI s = cleared I RJ s := by
        ext r; simp only [mem_cleared, hRJ]
        constructor
        · rintro ⟨hr, ha, hl⟩
          refine ⟨⟨hr, ?_⟩, ha, hl⟩
          by_contra hk
          obtain ⟨z, hz, hzX, hz1, hzl, hzx⟩ := hinv r hr hk
          have hsub := hzx s List.mem_cons_self hX ha
          have hzs : z ≠ s := fun h => hzX (h ▸ hX)
          exact hs_nm ((pair_tail hsub hzs).subset (by simp))
        · rintro ⟨⟨hr, -⟩, ha, hl⟩; exact ⟨hr, ha, hl⟩
      have hfil : (s :: rest).filter (fun s => decide (0 < spatialWeight T s.2)) =
          s :: rest.filter (fun s => decide (0 < spatialWeight T s.2)) := by
        simp [hX]
      rw [hfil]
      simp only [traceFrom, remainingAfter, List.map_cons, List.sum_cons]
      rw [← hBeq]
      have hA : ∀ r, r ∈ RJ \ cleared I RI s ↔ r ∈ RI \ cleared I RI s ∧ 0 < kappa T I {r} := by
        intro r; simp only [Finset.mem_sdiff, hRJ]; tauto
      have hB : ∀ r ∈ RI \ cleared I RI s, ¬ 0 < kappa T I {r} → ∃ z ∈ rest,
          ¬ 0 < spatialWeight T z.2 ∧ z.1 = I.arrival r ∧ I.location r ∈ z.2 ∧
          ∀ x ∈ rest, 0 < spatialWeight T x.2 → I.arrival r ≤ x.1 → [z, x] <+ rest := by
        intro r hr hk
        obtain ⟨hr1, -⟩ := Finset.mem_sdiff.1 hr
        obtain ⟨z, hz, hzX, hz1, hzl, hzx⟩ := hinv r hr1 hk
        have hzs : z ≠ s := fun h => hzX (h ▸ hX)
        have hz' : z ∈ rest := by
          rcases List.mem_cons.1 hz with h | h
          · exact absurd h hzs
          · exact h
        exact ⟨z, hz', hzX, hz1, hzl, fun x hx hxX hax =>
          pair_tail' (hzx x (List.mem_cons_of_mem _ hx) hxX hax) hzs⟩
      obtain ⟨h1, h2⟩ := G T I rest (RI \ cleared I RI s) (RJ \ cleared I RI s) hsort' hnd'
        (fun x hx => hZ x (List.mem_cons_of_mem _ hx)) hA hB
      exact ⟨by rw [h1], h2⟩
    · obtain ⟨hsw, hnp⟩ := hZ s List.mem_cons_self hX
      have hBzero : ∀ r ∈ cleared I RI s, ¬ 0 < kappa T I {r} := by
        intro r hr hp
        exact hnp r hp ((mem_cleared I RI s r).1 hr).2.2
      have hcharge : serviceCharge T I (cleared I RI s) s = 0 := by
        unfold serviceCharge
        rw [hsw, zero_add]
        split_ifs with hB
        · rfl
        · rw [firstArrival_eq I _ (Finset.nonempty_iff_ne_empty.2 hB) s.1 ?_, sub_self]
          intro r hr
          obtain ⟨hr1, ha, -⟩ := (mem_cleared I RI s r).1 hr
          obtain ⟨z, hz, -, hz1, -, -⟩ := hinv r hr1 (hBzero r hr)
          rcases List.mem_cons.1 hz with h | h
          · rw [← hz1, h]
          · exact le_antisymm ha (by rw [← hz1]; exact List.rel_of_pairwise_cons hsort h)
      have hfil : (s :: rest).filter (fun s => decide (0 < spatialWeight T s.2)) =
          rest.filter (fun s => decide (0 < spatialWeight T s.2)) := by
        simp [hX]
      rw [hfil]
      simp only [traceFrom, remainingAfter, List.map_cons, List.sum_cons]
      rw [hcharge, zero_add]
      apply G T I rest (RI \ cleared I RI s) RJ hsort' hnd'
        (fun x hx => hZ x (List.mem_cons_of_mem _ hx))
      · intro r; rw [hRJ, Finset.mem_sdiff]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨⟨h1, fun h => hBzero r h h2⟩, h2⟩
        · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
      · intro r hr hk
        obtain ⟨hr1, hr2⟩ := Finset.mem_sdiff.1 hr
        obtain ⟨z, hz, hzX, hz1, hzl, hzx⟩ := hinv r hr1 hk
        have hzs : z ≠ s := by
          rintro rfl
          exact hr2 ((mem_cleared I RI z r).2 ⟨hr1, hz1.ge, hzl⟩)
        have hz' : z ∈ rest := by
          rcases List.mem_cons.1 hz with h | h
          · exact absurd h hzs
          · exact h
        exact ⟨z, hz', hzX, hz1, hzl, fun x hx hxX hax =>
          pair_tail' (hzx x (List.mem_cons_of_mem _ hx) hxX hax) hzs⟩

theorem merge_main (T : WeightedTree V) (I : Input V) (Zl X : Schedule V)
    (le : Service V → Service V → Bool) (hle : ∀ s t, le s t = true ↔ s.1 ≤ t.1)
    (hZnd : Zl.Nodup) (hXnd : X.Nodup) (hXsort : X.Pairwise (fun s t => s.1 ≤ t.1))
    (hZ : ∀ s ∈ Zl, spatialWeight T s.2 = 0 ∧ ∀ r, 0 < kappa T I {r} → I.location r ∉ s.2)
    (hX : ∀ s ∈ X, 0 < spatialWeight T s.2)
    (hcover : ∀ r ∈ I.requests, ¬ 0 < kappa T I {r} →
      ∃ z ∈ Zl, z.1 = I.arrival r ∧ I.location r ∈ z.2)
    (RJ : Finset ℕ) (hRJ : ∀ r, r ∈ RJ ↔ r ∈ I.requests ∧ 0 < kappa T I {r}) :
    ((Zl ++ X).mergeSort le).Pairwise (fun s t => s.1 ≤ t.1) ∧
    ((trace T I ((Zl ++ X).mergeSort le)).map (fun e => e.2.2)).sum =
      ((traceFrom T I RJ X).map (fun e => e.2.2)).sum ∧
    remainingAfter I I.requests ((Zl ++ X).mergeSort le) = remainingAfter I RJ X := by
  have trans : ∀ a b c : Service V, le a b = true → le b c = true → le a c = true := by
    intro a b c h1 h2; rw [hle] at *; exact h1.trans h2
  have total : ∀ a b : Service V, (le a b || le b a) = true := by
    intro a b; rw [Bool.or_eq_true, hle, hle]; exact le_total _ _
  have hsortM : ((Zl ++ X).mergeSort le).Pairwise (fun s t => s.1 ≤ t.1) :=
    (List.pairwise_mergeSort trans total _).imp (fun h => (hle _ _).1 h)
  have hperm : ((Zl ++ X).mergeSort le).Perm (Zl ++ X) := List.mergeSort_perm _ _
  have hdisj : ∀ s ∈ Zl, s ∉ X := fun s hs hsX => by
    have := hX s hsX; rw [(hZ s hs).1] at this; exact lt_irrefl _ this
  have hndM : ((Zl ++ X).mergeSort le).Nodup :=
    hperm.nodup_iff.2 (List.nodup_append.2 ⟨hZnd, hXnd, fun a ha b hb hab =>
      hdisj a ha (hab ▸ hb)⟩)
  have hXsub : X <+ (Zl ++ X).mergeSort le :=
    List.sublist_mergeSort trans total (hXsort.imp (fun h => (hle _ _).2 h))
      (List.sublist_append_right Zl X)
  have h1 : X.filter (fun s => decide (0 < spatialWeight T s.2)) = X :=
    List.filter_eq_self.2 (fun s hs => by simpa using hX s hs)
  have h2 := hXsub.filter (fun s => decide (0 < spatialWeight T s.2))
  rw [h1] at h2
  have hlen : X.length = (((Zl ++ X).mergeSort le).filter
      (fun s => decide (0 < spatialWeight T s.2))).length := by
    rw [(hperm.filter _).length_eq, List.filter_append, List.length_append, h1]
    have : Zl.filter (fun s => decide (0 < spatialWeight T s.2)) = [] :=
      List.filter_eq_nil_iff.2 (fun s hs => by simp [(hZ s hs).1])
    rw [this]; simp
  have hfilX := h2.eq_of_length hlen
  have hmemM : ∀ s, s ∈ (Zl ++ X).mergeSort le ↔ s ∈ Zl ∨ s ∈ X := by
    intro s; rw [List.mem_mergeSort, List.mem_append]
  obtain ⟨g1, g2⟩ := G T I ((Zl ++ X).mergeSort le) I.requests RJ hsortM hndM
    (fun s hs hsX => by
      rcases (hmemM s).1 hs with h | h
      · exact hZ s h
      · exact absurd (hX s h) hsX)
    hRJ
    (fun r hr hk => by
      obtain ⟨z, hz, hz1, hzl⟩ := hcover r hr hk
      refine ⟨z, (hmemM z).2 (Or.inl hz), by rw [(hZ z hz).1]; exact lt_irrefl 0, hz1, hzl,
        fun x hx hxX hax => ?_⟩
      have hxX' : x ∈ X := by
        rcases (hmemM x).1 hx with h | h
        · rw [(hZ x h).1] at hxX; exact absurd hxX (lt_irrefl 0)
        · exact h
      apply List.pair_sublist_mergeSort trans total ((hle z x).2 (by rw [hz1]; exact hax))
      exact List.Sublist.append (List.singleton_sublist.2 hz) (List.singleton_sublist.2 hxX'))
  rw [← hfilX] at g1 g2
  exact ⟨hsortM, g1, g2⟩

lemma PI_mem : ∀ (P : List EpochBlock) (i j : ℕ), PartitionsInterval i j P →
    ∀ b ∈ P, i ≤ b.1 ∧ b.1 < b.2 ∧ b.2 ≤ j
  | [], i, j, _, b, hb => by simp at hb
  | c :: rest, i, j, h, b, hb => by
    simp only [PartitionsInterval] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨by omega, by omega, h3⟩
    · obtain ⟨a1, a2, a3⟩ := PI_mem rest c.2 j h4 b hb
      exact ⟨by omega, a2, a3⟩

lemma epochs_mem (I : Input V) {x : ℝ} (hx : x ∈ epochs I) : ∃ r ∈ I.requests, I.arrival r = x := by
  unfold epochs at hx
  exact Finset.mem_image.1 ((Finset.mem_sort _).1 hx)

lemma epochTime_eq (I : Input V) {i : ℕ} (hi : i < (epochs I).length) :
    epochTime I i = (epochs I)[i] := by
  unfold epochTime; rw [List.getElem?_eq_getElem hi]; rfl

lemma epochTime_mono (I : Input V) {i j : ℕ} (hij : i ≤ j) (hj : j < (epochs I).length) :
    epochTime I i ≤ epochTime I j := by
  rw [epochTime_eq I (by omega), epochTime_eq I hj]
  rcases hij.lt_or_eq with h | rfl
  · have hp : (epochs I).Pairwise (· ≤ ·) := by unfold epochs; exact Finset.pairwise_sort _ _
    exact List.pairwise_iff_getElem.1 hp i j (by omega) hj h
  · rfl

lemma epoch_req (I : Input V) {i j : ℕ} (hij : i < j) (hj : i < (epochs I).length) :
    ∃ r ∈ intervalRequests I i j, I.arrival r = epochTime I i := by
  obtain ⟨r, hr, hra⟩ := epochs_mem I (List.getElem_mem hj)
  refine ⟨r, ?_, by rw [hra, epochTime_eq I hj]⟩
  unfold intervalRequests
  rw [Finset.mem_filter]
  refine ⟨hr, ?_⟩
  rw [hra, List.mem_iff_getElem]
  refine ⟨0, ?_, ?_⟩
  · simp; omega
  · simp

lemma strict_times (T : WeightedTree V) (J : Input V) (θ : ℝ) :
    ∀ (P : List EpochBlock) (i : ℕ), PartitionsInterval i (epochs J).length P →
    StrictCuts T J θ P →
    (∀ b ∈ P, epochTime J b.1 ≤ epochTime J b.1 + intervalH T J θ b.1 b.2) →
    P.Pairwise (fun b c => epochTime J b.1 + intervalH T J θ b.1 b.2 <
      epochTime J c.1 + intervalH T J θ c.1 c.2)
  | [], _, _, _, _ => List.Pairwise.nil
  | b :: rest, i, hPI, hSC, hge => by
    have hPI' := hPI
    simp only [PartitionsInterval] at hPI'
    obtain ⟨-, -, -, hrest⟩ := hPI'
    refine List.pairwise_cons.2 ⟨?_, ?_⟩
    · intro c hc
      cases rest with
      | nil => simp at hc
      | cons c0 rest' =>
        simp only [StrictCuts] at hSC
        have hrest' := hrest
        simp only [PartitionsInterval] at hrest'
        obtain ⟨hc0, -, -, -⟩ := hrest'
        obtain ⟨c1, c2, c3⟩ := PI_mem _ _ _ hrest c hc
        have hm := epochTime_mono J (i := c0.1) (j := c.1) (by omega) (by omega)
        have hg := hge c (List.mem_cons_of_mem _ hc)
        linarith [hSC.1]
    · refine strict_times T J θ rest b.2 hrest ?_ (fun c hc => hge c (List.mem_cons_of_mem _ hc))
      cases rest with
      | nil => trivial
      | cons c0 rest' => simp only [StrictCuts] at hSC; exact hSC.2

lemma traceFrom_length (T : WeightedTree V) (I : Input V) :
    ∀ (S : Schedule V) (R : Finset ℕ), (traceFrom T I R S).length = S.length
  | [], _ => rfl
  | s :: S, R => by simp [traceFrom, traceFrom_length T I S]

lemma traceFrom_pos (T : WeightedTree V) (I : Input V) :
    ∀ (S : Schedule V) (R : Finset ℕ), traceFrom T (positiveInput T I) R S = traceFrom T I R S
  | [], _ => rfl
  | s :: S, R => by
    simp only [traceFrom]; rw [traceFrom_pos T I S]; rfl

lemma remainingAfter_pos (T : WeightedTree V) (I : Input V) :
    ∀ (S : Schedule V) (R : Finset ℕ),
      remainingAfter (positiveInput T I) R S = remainingAfter I R S
  | [], _ => rfl
  | s :: S, R => by
    simp only [remainingAfter]; rw [remainingAfter_pos T I S]; rfl

lemma mem_pos (T : WeightedTree V) (I : Input V) (r : ℕ) :
    r ∈ (positiveInput T I).requests ↔ r ∈ I.requests ∧ 0 < kappa T I {r} := by
  unfold positiveInput restrictInput
  simp only [Finset.mem_inter, Finset.mem_filter]
  tauto

lemma zs_props (T : WeightedTree V) (I : Input V) {s : Service V} (h : s ∈ zeroServices T I) :
    s.1 ∈ epochs I ∧ ∃ A : Finset ℕ, s.2 = footprint T I A ∧ ∀ u ∈ A, kappa T I {u} = 0 := by
  unfold zeroServices at h
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 h
  exact ⟨ha, _, rfl, fun u hu => (Finset.mem_filter.1 hu).2.2⟩

lemma zs_cover (T : WeightedTree V) (I : Input V) {r : ℕ} (hr : r ∈ I.requests)
    (h0 : kappa T I {r} = 0) :
    ∃ s ∈ zeroServices T I, s.1 = I.arrival r ∧ I.location r ∈ s.2 := by
  have hmem : I.arrival r ∈ epochs I := by
    unfold epochs; exact (Finset.mem_sort _).2 (Finset.mem_image_of_mem _ hr)
  unfold zeroServices
  exact ⟨_, List.mem_map.2 ⟨I.arrival r, hmem, rfl⟩, rfl,
    loc_mem_fp T I (Finset.mem_filter.2 ⟨hr, rfl, h0⟩)⟩

lemma zs_nodup (T : WeightedTree V) (I : Input V) : (zeroServices T I).Nodup := by
  unfold zeroServices
  exact List.Nodup.map (fun a b h => congrArg Prod.fst h) (Finset.sort_nodup _ _)

theorem aux (T : WeightedTree V) (I : Input V) (θ : ℝ) (hθ : 0 ≤ θ)
    (Zl : Schedule V) (le : Service V → Service V → Bool)
    (hle : ∀ s t, le s t = true ↔ s.1 ≤ t.1)
    (hZl : ∀ s, s ∈ Zl ↔ s ∈ zeroServices T I ∧
      ∃ r ∈ I.requests, I.arrival r = s.1 ∧ kappa T I {r} = 0)
    (hZsub : Zl <+ zeroServices T I) :
    Feasible T I ((Zl ++ timerServices T (positiveInput T I) θ).mergeSort le) ∧
    cost T I ((Zl ++ timerServices T (positiveInput T I) θ).mergeSort le) = ENNReal.ofReal
      (((greedyPartition T (positiveInput T I) θ).map (fun b =>
        intervalD T (positiveInput T I) b.1 b.2 +
          θ * intervalC T (positiveInput T I) b.1 b.2)).sum) := by
  have H := rc_busy_block_cost_ge T I θ hθ
  dsimp only at H
  obtain ⟨hF, hk, hP, hWG, hSC⟩ := H
  set J := positiveInput T I with hJdef
  have hXeq : timerServices T J θ = (greedyPartition T J θ).map (fun b =>
      (epochTime J b.1 + intervalH T J θ b.1 b.2, footprint T J (intervalRequests J b.1 b.2))) := by
    unfold timerServices; rw [hP, List.map_map]; rfl
  have hPI := hWG.1
  -- epoch time below block time
  have hge : ∀ b ∈ greedyPartition T J θ,
      epochTime J b.1 ≤ epochTime J b.1 + intervalH T J θ b.1 b.2 := by
    intro b hb
    obtain ⟨k, hkg, rfl⟩ := List.mem_iff_getElem.1 hb
    have hk' : k < (timerBlocks T J θ).length := by rw [hP, List.length_map]; exact hkg
    obtain ⟨b', hb', hlast, -⟩ := hk k hk'
    rw [hP, List.getElem?_map, List.getElem?_eq_getElem hkg] at hb'
    simp only [Option.map_some, Option.some.injEq] at hb'
    subst hb'
    obtain ⟨-, h2, h3⟩ := PI_mem _ _ _ hPI _ hb
    obtain ⟨r, hr, hra⟩ := epoch_req J h2 (by omega)
    have := le_lastArrival J hr
    simp only at hlast
    linarith
  have pw := strict_times T J θ _ 0 hPI hSC hge
  have hXnd : (timerServices T J θ).Nodup := by
    rw [hXeq]
    exact List.pairwise_map.2 (pw.imp (fun h e => by
      have := congrArg Prod.fst e; simp only at this; linarith))
  have hX : ∀ s ∈ timerServices T J θ, 0 < spatialWeight T s.2 := by
    intro s hs
    rw [hXeq] at hs
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hs
    obtain ⟨-, h2, h3⟩ := PI_mem _ _ _ hPI _ hb
    obtain ⟨r, hr, -⟩ := epoch_req J h2 (by omega)
    have hrJ : r ∈ J.requests := by
      unfold intervalRequests at hr; exact (Finset.mem_filter.1 hr).1
    have hpos := ((mem_pos T I r).1 hrJ).2
    have hfp : footprint T J (intervalRequests J b.1 b.2) =
        footprint T I (intervalRequests J b.1 b.2) := rfl
    simp only
    rw [hfp]
    have := sw_mono T (fp_sub T I (loc_mem_fp T I hr))
    unfold kappa at hpos
    linarith
  have hZ : ∀ s ∈ Zl, spatialWeight T s.2 = 0 ∧
      ∀ r, 0 < kappa T I {r} → I.location r ∉ s.2 := by
    intro s hs
    obtain ⟨-, A, hA, hA0⟩ := zs_props T I ((hZl s).1 hs).1
    rw [hA]
    exact ⟨sw_zero_fp T I A hA0, fun r hr => pos_not_mem_fp T I A hA0 hr⟩
  have hcover : ∀ r ∈ I.requests, ¬ 0 < kappa T I {r} →
      ∃ z ∈ Zl, z.1 = I.arrival r ∧ I.location r ∈ z.2 := by
    intro r hr hk0
    have h0 : kappa T I {r} = 0 := le_antisymm (not_lt.1 hk0) (sw_nonneg T _)
    obtain ⟨s, hs, hs1, hsl⟩ := zs_cover T I hr h0
    exact ⟨s, (hZl s).2 ⟨hs, r, hr, hs1.symm, h0⟩, hs1, hsl⟩
  obtain ⟨msort, msum, mrem⟩ := merge_main T I Zl (timerServices T J θ) le hle
    (hZsub.nodup (zs_nodup T I)) hXnd hF.1 hZ hX hcover J.requests (mem_pos T I)
  have hfeas : Feasible T I ((Zl ++ timerServices T J θ).mergeSort le) := by
    refine ⟨msort, fun s hs => ?_, ?_⟩
    · rcases List.mem_append.1 (List.mem_mergeSort.1 hs) with h | h
      · obtain ⟨h1, A, hA, -⟩ := zs_props T I ((hZl s).1 h).1
        obtain ⟨r, hr, hra⟩ := epochs_mem I h1
        refine ⟨?_, ?_⟩
        · rw [← hra]; exact I.nonneg r hr
        · rw [hA]; exact fp_rooted T I A
      · exact hF.2.1 s h
    · rw [mrem, ← remainingAfter_pos T I]; exact hF.2.2
  refine ⟨hfeas, ?_⟩
  unfold cost
  rw [if_pos hfeas]
  congr 1
  have hchg : (trace T J (timerServices T J θ)).map (fun e => e.2.2) =
      (greedyPartition T J θ).map (fun b =>
        intervalD T J b.1 b.2 + θ * intervalC T J b.1 b.2) := by
    apply List.ext_getElem
    · simp only [trace, List.length_map, traceFrom_length, hXeq]
    · intro k h1 h2
      have hkg : k < (greedyPartition T J θ).length := by simpa using h2
      have hk' : k < (timerBlocks T J θ).length := by rw [hP, List.length_map]; exact hkg
      obtain ⟨b', hb', -, e, he, -, he2⟩ := hk k hk'
      rw [hP, List.getElem?_map, List.getElem?_eq_getElem hkg] at hb'
      simp only [Option.map_some, Option.some.injEq] at hb'
      subst hb'
      have h1' : k < (trace T J (timerServices T J θ)).length := by simpa using h1
      rw [List.getElem?_eq_getElem h1', Option.some.injEq] at he
      rw [List.getElem_map, List.getElem_map, he, he2]
      rfl
  unfold rawCost
  rw [msum, ← hchg, ← traceFrom_pos T I]
  rfl

end RC_MG

open RC_MG in
theorem solution {V : Type} [Fintype V] [DecidableEq V]
    (T : WeightedTree V) (I : Input V) (θ : ℝ) (hθ : 0 ≤ θ) :
    Feasible T I (optTimer T I θ) ∧
    cost T I (optTimer T I θ) = ENNReal.ofReal
      (((greedyPartition T (positiveInput T I) θ).map (fun b =>
        intervalD T (positiveInput T I) b.1 b.2 +
          θ * intervalC T (positiveInput T I) b.1 b.2)).sum) := by
  unfold optTimer
  exact RC_MG.aux T I θ hθ _ _ (fun s t => by simp) (fun s => by simp [List.mem_filter])
    (List.filter_sublist)
