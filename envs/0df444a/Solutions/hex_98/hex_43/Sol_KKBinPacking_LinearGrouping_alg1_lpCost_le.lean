-- Prove2me | solution 1 for KKBinPacking.LinearGrouping.alg1_lpCost_le
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:42:11.934609+00:00
-- url     : https://prove2.me/submissions/095d4ac4-b006-4381-89c3-50370b6c07f5

import Definitions.hex_f4.hex_24.Def_KKBinPacking_LinearGrouping_Algorithm1
open KKBinPacking.LinearGrouping KKBinPacking.Shared

namespace KKAux

/-! ### `toChunks` recursion -/

theorem toChunks_go_eq {α : Type*} (k : ℕ) (xs : List α) (a : Array α) (b : Array (List α))
    (ha0 : 0 < a.size) (hak : a.size ≤ k) :
    List.toChunks.go k xs a b =
      b.toList ++ (a.toList ++ xs.take (k - a.size)) :: List.toChunks k (xs.drop (k - a.size)) := by
  induction xs generalizing a b with
  | nil => simp [List.toChunks.go, List.toChunks]
  | cons x xs ih =>
    rw [List.toChunks.go]
    split
    · rename_i hh
      have hae : a.size = k := by simpa using hh
      have h1 := ih ((Array.mkEmpty k).push x) (b.push a.toList) (by simp) (by
        simp; omega)
      rw [h1]
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have h2 := ih #[x] #[] (by simp) (by simp)
      simp only [hae, Nat.sub_self, List.take_zero, List.drop_zero, List.append_nil]
      have h3 : List.toChunks (k' + 1) (x :: xs) = List.toChunks.go (k' + 1) xs #[x] #[] := by
        simp [List.toChunks]
      rw [h3, h2]
      simp
    · rename_i hh
      have hlt : a.size < k := by
        have : a.size ≠ k := by simpa using hh
        omega
      have h1 := ih (a.push x) b (by simp) (by simp; omega)
      rw [h1]
      have e1 : k - (a.push x).size = k - a.size - 1 := by simp; omega
      rw [e1]
      obtain ⟨j, hj⟩ : ∃ j, k - a.size = j + 1 := ⟨k - a.size - 1, by omega⟩
      rw [hj]
      simp

theorem toChunks_cons {α : Type*} (k : ℕ) (hk : 0 < k) (x : α) (xs : List α) :
    List.toChunks k (x :: xs) = ((x :: xs).take k) :: List.toChunks k ((x :: xs).drop k) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have h3 : List.toChunks (k' + 1) (x :: xs) = List.toChunks.go (k' + 1) xs #[x] #[] := by
    simp [List.toChunks]
  rw [h3, toChunks_go_eq _ _ _ _ (by simp) (by simp)]
  simp

theorem toChunks_of_ne_nil {α : Type*} (k : ℕ) (hk : 0 < k) (l : List α) (hl : l ≠ []) :
    List.toChunks k l = (l.take k) :: List.toChunks k (l.drop k) := by
  cases l with
  | nil => exact absurd rfl hl
  | cons x xs => exact toChunks_cons k hk x xs

theorem toChunks_nil {α : Type*} (k : ℕ) : List.toChunks k ([] : List α) = [] := by
  cases k <;> simp [List.toChunks]

theorem toChunks_of_length_le {α : Type*} (k : ℕ) (hk : 0 < k) (l : List α) (hl : l.length ≤ k) :
    List.toChunks k l = if l = [] then [] else [l] := by
  by_cases h : l = []
  · subst h; simp [toChunks_nil]
  · rw [toChunks_of_ne_nil k hk l h, List.take_of_length_le hl, List.drop_of_length_le hl, toChunks_nil]
    simp [h]

/-- The first group. -/
theorem linGroup_snd_eq (k : ℕ) (hk : 0 < k) (I : Multiset ℝ) :
    (linGroup k I).2 = (((I.sort (· ≥ ·)).take k : List ℝ) : Multiset ℝ) := by
  unfold linGroup linGroups
  by_cases h : I.sort (· ≥ ·) = []
  · rw [h]; simp [toChunks_nil]
  · rw [toChunks_of_ne_nil k hk _ h]; simp

theorem card_linGroup_snd_le (k : ℕ) (hk : 0 < k) (I : Multiset ℝ) :
    Multiset.card (linGroup k I).2 ≤ k := by
  rw [linGroup_snd_eq k hk]
  simp

theorem linGroup_snd_le (k : ℕ) (hk : 0 < k) (I : Multiset ℝ) : (linGroup k I).2 ≤ I := by
  rw [linGroup_snd_eq k hk]
  calc (((I.sort (· ≥ ·)).take k : List ℝ) : Multiset ℝ) ≤ ((I.sort (· ≥ ·) : List ℝ) : Multiset ℝ) :=
        Multiset.coe_le.mpr (List.take_sublist _ _).subperm
    _ = I := Multiset.sort_eq _ _

/-- The rest groups of a list, rounded. -/
noncomputable def restK (k : ℕ) (l : List ℝ) : Multiset ℝ :=
  (((List.toChunks k l).drop 1).map roundUpGroup).sum

theorem restK_eq (k : ℕ) (hk : 0 < k) (l : List ℝ) :
    restK k l = if l.drop k = [] then 0 else
      roundUpGroup ((l.drop k).take k) + restK k (l.drop k) := by
  unfold restK
  by_cases h : l = []
  · subst h; simp [toChunks_nil]
  rw [toChunks_of_ne_nil k hk l h]
  by_cases h2 : l.drop k = []
  · rw [h2]; simp [toChunks_nil]
  · rw [if_neg h2, toChunks_of_ne_nil k hk _ h2]
    simp

theorem restK_instLE (k : ℕ) (hk : 0 < k) :
    ∀ (l : List ℝ), l.Pairwise (· ≥ ·) →
      ∃ J₀ : Multiset ℝ, J₀ ≤ (l : Multiset ℝ) ∧ Multiset.Rel (· ≤ ·) (restK k l) J₀ := by
  intro l
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
  intro hs
  rw [restK_eq k hk]
  by_cases h2 : l.drop k = []
  · rw [if_pos h2]; exact ⟨0, Multiset.zero_le _, Multiset.Rel.zero⟩
  rw [if_neg h2]
  have hlen : (l.drop k).length < l.length := by
    have : l ≠ [] := by intro h; subst h; simp at h2
    simp only [List.length_drop]
    have : 0 < l.length := List.length_pos_iff.mpr this
    omega
  have hs2 : (l.drop k).Pairwise (· ≥ ·) := hs.sublist (List.drop_sublist _ _)
  obtain ⟨J₁, hJ₁, hR₁⟩ := ih _ (hn ▸ hlen) (l.drop k) rfl hs2
  set G := (l.drop k).take k with hG
  have hGlen : G.length ≤ k := by simp [hG]
  -- match the replicate with the first G.length elements of l
  have hklen : k ≤ l.length := by
    by_contra hc
    exact h2 (List.drop_eq_nil_of_le (by omega))
  refine ⟨(((l.take G.length) : List ℝ) : Multiset ℝ) + J₁, ?_, ?_⟩
  · have hle1 : (((l.take G.length) : List ℝ) : Multiset ℝ) ≤ ((l.take k : List ℝ) : Multiset ℝ) :=
      Multiset.coe_le.mpr (List.take_sublist_take_left hGlen).subperm
    calc (((l.take G.length) : List ℝ) : Multiset ℝ) + J₁
        ≤ ((l.take k : List ℝ) : Multiset ℝ) + ((l.drop k : List ℝ) : Multiset ℝ) := add_le_add hle1 hJ₁
      _ = (l : Multiset ℝ) := by rw [Multiset.coe_add, List.take_append_drop]
  · refine Multiset.Rel.add ?_ hR₁
    unfold roundUpGroup
    rw [Multiset.rel_replicate_left]
    refine ⟨by simp; omega, ?_⟩
    intro y hy
    have hy' : y ∈ l.take k := List.take_sublist_take_left hGlen |>.subset (by simpa using hy)
    have hhead : G.headD 0 ∈ l.drop k := by
      obtain ⟨z, zs, hz⟩ : ∃ z zs, l.drop k = z :: zs := List.exists_cons_of_ne_nil h2
      obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rw [hG, hz, hk']
      simp
    have hp := hs
    rw [← List.take_append_drop k l, List.pairwise_append] at hp
    exact hp.2.2 y hy' _ hhead

/-! ### OPT monotonicity -/

theorem packing_exists' (I : Multiset ℝ) (hI : ∀ x ∈ I, x ≤ 1) : ∃ P, IsPacking I P := by
  refine ⟨I.map (fun a => ({a} : Multiset ℝ)), ?_, ?_⟩
  · induction I using Multiset.induction_on with
    | empty => simp
    | cons a I ih =>
      simpa [Multiset.map_cons, Multiset.join_cons] using
        congrArg (fun J => a ::ₘ J) (ih (fun b hb => hI b (by simp [hb])))
  · intro b hb
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hb
    simpa using hI a ha

theorem opt_attained' (I : Multiset ℝ) (hI : ∀ x ∈ I, x ≤ 1) :
    ∃ P, IsPacking I P ∧ Multiset.card P = OPT I := by
  obtain ⟨P, hP⟩ := packing_exists' I hI
  have hn : Set.Nonempty {B : ℕ | ∃ P : Multiset (Multiset ℝ), IsPacking I P ∧ Multiset.card P = B} :=
    ⟨Multiset.card P, P, hP, rfl⟩
  exact Nat.sInf_mem hn

theorem opt_attained (I : Multiset ℝ) (hI : IsInstance I) :
    ∃ P, IsPacking I P ∧ Multiset.card P = OPT I := by
  obtain ⟨P, hP⟩ := packing_exists' I (fun x hx => (hI x hx).2.le)
  have hn : Set.Nonempty {B : ℕ | ∃ P : Multiset (Multiset ℝ), IsPacking I P ∧ Multiset.card P = B} :=
    ⟨Multiset.card P, P, hP, rfl⟩
  exact Nat.sInf_mem hn

theorem opt_le_card (I : Multiset ℝ) (P : Multiset (Multiset ℝ)) (hP : IsPacking I P) :
    OPT I ≤ Multiset.card P :=
  Nat.sInf_le ⟨P, hP, rfl⟩

theorem exists_restrict (P : Multiset (Multiset ℝ)) :
    ∀ J₀ : Multiset ℝ, J₀ ≤ P.join → ∃ P' : Multiset (Multiset ℝ),
      Multiset.Rel (· ≤ ·) P' P ∧ P'.join = J₀ := by
  induction P using Multiset.induction_on with
  | empty =>
    intro J₀ h
    refine ⟨0, Multiset.Rel.zero, ?_⟩
    simp at h; simp [h]
  | cons b P ih =>
    intro J₀ h
    rw [Multiset.join_cons] at h
    obtain ⟨P₁, hR, hj⟩ := ih (J₀ - b) (Multiset.sub_le_iff_le_add'.mpr h)
    refine ⟨(J₀ ∩ b) ::ₘ P₁, Multiset.Rel.cons (Multiset.inter_le_right) hR, ?_⟩
    rw [Multiset.join_cons, hj, add_comm, Multiset.sub_add_inter]

theorem exists_shrink (P' : Multiset (Multiset ℝ)) :
    ∀ A : Multiset ℝ, Multiset.Rel (· ≤ ·) A P'.join → ∃ P'' : Multiset (Multiset ℝ),
      Multiset.Rel (fun b b' => Multiset.Rel (· ≤ ·) b b') P'' P' ∧ P''.join = A := by
  induction P' using Multiset.induction_on with
  | empty =>
    intro A h
    simp only [Multiset.join_zero, Multiset.rel_zero_right] at h
    exact ⟨0, Multiset.Rel.zero, by simp [h]⟩
  | cons b P ih =>
    intro A h
    rw [Multiset.join_cons, Multiset.rel_add_right] at h
    obtain ⟨a₀, a₁, h0, h1, rfl⟩ := h
    obtain ⟨P₁, hR, hj⟩ := ih a₁ h1
    exact ⟨a₀ ::ₘ P₁, Multiset.Rel.cons h0 hR, by rw [Multiset.join_cons, hj]⟩

theorem sum_le_of_rel {b b' : Multiset ℝ} (h : Multiset.Rel (· ≤ ·) b b') : b.sum ≤ b'.sum := by
  induction h with
  | zero => simp
  | cons hab _ ih => simp only [Multiset.sum_cons]; linarith

theorem sum_le_of_le {b b' : Multiset ℝ} (h : b ≤ b') (hnn : ∀ x ∈ b', 0 ≤ x) : b.sum ≤ b'.sum := by
  obtain ⟨c, rfl⟩ := Multiset.le_iff_exists_add.mp h
  rw [Multiset.sum_add]
  have : 0 ≤ c.sum := Multiset.sum_nonneg (fun x hx => hnn x (by simp [hx]))
  linarith

theorem opt_mono (I J : Multiset ℝ) (hJ : IsInstance J) (h : InstLE I J) : OPT I ≤ OPT J := by
  obtain ⟨J₀, hJ₀, hR⟩ := h
  obtain ⟨P, hP, hc⟩ := opt_attained J hJ
  obtain ⟨P', hP', hj'⟩ := exists_restrict P J₀ (hP.1 ▸ hJ₀)
  obtain ⟨P'', hP'', hj''⟩ := exists_shrink P' I (hj' ▸ hR)
  have hpack : IsPacking I P'' := by
    refine ⟨hj'', fun b hb => ?_⟩
    obtain ⟨b', hb', hbb'⟩ := Multiset.exists_mem_of_rel_of_mem hP'' hb
    obtain ⟨b'', hb'', hb'b''⟩ := Multiset.exists_mem_of_rel_of_mem hP' hb'
    have hnn : ∀ x ∈ b'', 0 ≤ x := fun x hx =>
      (hJ x (by rw [← hP.1]; exact Multiset.mem_join.mpr ⟨b'', hb'', hx⟩)).1.le
    calc b.sum ≤ b'.sum := sum_le_of_rel hbb'
      _ ≤ b''.sum := sum_le_of_le hb'b'' hnn
      _ ≤ 1 := hP.2 b'' hb''
  have h1 := opt_le_card I P'' hpack
  rw [Multiset.card_eq_card_of_rel hP'', Multiset.card_eq_card_of_rel hP', hc] at h1
  exact h1

theorem instLE_filter (I : Multiset ℝ) (p : ℝ → Prop) [DecidablePred p] : InstLE (I.filter p) I :=
  ⟨I.filter p, Multiset.filter_le _ _, Multiset.rel_refl_of_refl_on (fun x _ => le_refl x)⟩

/-! ### LIN ≤ OPT -/

theorem count_join (t : ℝ) (P : Multiset (Multiset ℝ)) :
    P.join.count t = (P.map (Multiset.count t)).sum := by
  induction P using Multiset.induction_on with
  | empty => simp
  | cons b P ih => simp [Multiset.join_cons, ih]

theorem lpCost_nonneg_of_feasible (I : Multiset ℝ) (x : Multiset ℝ →₀ ℝ) (hx : IsLPFeasible I x) :
    0 ≤ lpCost x := Finset.sum_nonneg (fun c _ => hx.2.1 c)

theorem lin_le_lpCost (I : Multiset ℝ) (x : Multiset ℝ →₀ ℝ) (hx : IsLPFeasible I x) :
    LIN I ≤ lpCost x :=
  csInf_le ⟨0, fun _ ⟨y, hy, hz⟩ => hz ▸ lpCost_nonneg_of_feasible I y hy⟩ ⟨x, hx, rfl⟩

theorem lin_le_card (I : Multiset ℝ) (P : Multiset (Multiset ℝ)) (hP : IsPacking I P) :
    LIN I ≤ (Multiset.card P : ℝ) := by
  classical
  set P' := P.filter (· ≠ 0) with hP'
  set x : Multiset ℝ →₀ ℝ := Finsupp.mapRange (fun n : ℕ => (n : ℝ)) (by simp)
    (Multiset.toFinsupp P') with hx
  have hxa : ∀ c, x c = (P'.count c : ℝ) := fun c => by simp [hx]
  have hsupp : x.support = P'.toFinset := by
    rw [hx, Finsupp.support_mapRange_of_injective (by simp) _ Nat.cast_injective]
    rfl
  have hjoin : P'.join = P.join := by
    rw [hP']
    conv_rhs => rw [← Multiset.filter_add_not (· ≠ 0) P]
    rw [Multiset.join_add]
    have : (P.filter (fun b => ¬ b ≠ 0)).join = 0 := by
      rw [Multiset.join, Multiset.sum_eq_zero]
      intro b hb
      simpa using (Multiset.mem_filter.mp hb).2
    rw [this, add_zero]
  have hfeas : IsLPFeasible I x := by
    refine ⟨?_, ?_, ?_⟩
    · intro c hc
      rw [hsupp, Multiset.mem_toFinset, hP', Multiset.mem_filter] at hc
      refine ⟨hc.2, fun t ht => ?_, hP.2 c hc.1⟩
      rw [← hP.1]; exact Multiset.mem_join.mpr ⟨c, hc.1, ht⟩
    · intro c; rw [hxa]; positivity
    · intro t _
      apply le_of_eq
      rw [hsupp]
      simp_rw [hxa]
      have := Finset.sum_multiset_map_count P' (fun c => (c.count t : ℝ))
      simp only [nsmul_eq_mul] at this
      rw [← this, ← hP.1, ← hjoin, count_join]
      simp
  have hcost : lpCost x = (Multiset.card P' : ℝ) := by
    unfold lpCost
    rw [hsupp]; simp_rw [hxa]
    exact_mod_cast Multiset.toFinset_sum_count_eq P'
  calc LIN I ≤ lpCost x := lin_le_lpCost I x hfeas
    _ = (Multiset.card P' : ℝ) := hcost
    _ ≤ (Multiset.card P : ℝ) := by exact_mod_cast Multiset.card_le_card (Multiset.filter_le _ _)

theorem lin_le_opt (I : Multiset ℝ) (hI : ∀ x ∈ I, x ≤ 1) : LIN I ≤ (OPT I : ℝ) := by
  obtain ⟨P, hP, hc⟩ := opt_attained' I hI
  rw [← hc]; exact lin_le_card I P hP

/-! ### ALGORITHM 1: step (vii) -/

theorem alg1J_instance (ε : ℝ) (I : Multiset ℝ) (hI : IsInstance I) : IsInstance (alg1J ε I) :=
  fun x hx => hI x (Multiset.mem_of_mem_filter hx)

theorem alg1K_eq (ε : ℝ) (I : Multiset ℝ) :
    alg1K ε I = restK (alg1k ε I) ((alg1J ε I).sort (· ≥ ·)) := rfl

theorem alg1J_eq_zero_of_k_eq_zero (ε : ℝ) (hε : 0 < ε) (I : Multiset ℝ) (hk : alg1k ε I = 0) :
    alg1J ε I = 0 := by
  unfold alg1k at hk
  rw [Nat.ceil_eq_zero] at hk
  have h1 : ((numPieces (alg1J ε I) : ℕ) : ℝ) ≤ 0 := by
    by_contra hc
    push Not at hc
    have : 0 < (numPieces (alg1J ε I) : ℝ) * ε ^ 2 := by positivity
    linarith
  have h2 : numPieces (alg1J ε I) = 0 := by exact_mod_cast le_antisymm h1 (Nat.cast_nonneg _)
  exact Multiset.card_eq_zero.mp h2

theorem alg1K_instLE (ε : ℝ) (hε : 0 < ε) (I : Multiset ℝ) : InstLE (alg1K ε I) (alg1J ε I) := by
  by_cases hk : alg1k ε I = 0
  · have hJ := alg1J_eq_zero_of_k_eq_zero ε hε I hk
    have hK : alg1K ε I = 0 := by
      rw [alg1K_eq, hJ]; simp [restK, toChunks_nil]
    rw [hK, hJ]; exact ⟨0, le_refl _, Multiset.Rel.zero⟩
  · obtain ⟨J₀, hJ₀, hR⟩ := restK_instLE (alg1k ε I) (Nat.pos_of_ne_zero hk)
      ((alg1J ε I).sort (· ≥ ·)) (Multiset.pairwise_sort _ _)
    rw [Multiset.sort_eq] at hJ₀
    exact ⟨J₀, hJ₀, hR⟩

theorem alg1K_le_one (ε : ℝ) (hε : 0 < ε) (I : Multiset ℝ) (hI : IsInstance I) :
    ∀ x ∈ alg1K ε I, x ≤ 1 := by
  intro x hx
  obtain ⟨J₀, hJ₀, hR⟩ := alg1K_instLE ε hε I
  obtain ⟨y, hy, hxy⟩ := Multiset.exists_mem_of_rel_of_mem hR hx
  exact hxy.trans (alg1J_instance ε I hI y (Multiset.mem_of_le hJ₀ hy)).2.le

theorem opt_K_le (ε : ℝ) (hε : 0 < ε) (I : Multiset ℝ) (hI : IsInstance I) :
    OPT (alg1K ε I) ≤ OPT I :=
  (opt_mono _ _ (alg1J_instance ε I hI) (alg1K_instLE ε hε I)).trans
    (opt_mono _ _ hI (instLE_filter _ _))

theorem alg1_lpCost_le (ε : ℝ) (hε : 0 < ε) (I : Multiset ℝ) (hI : IsInstance I)
    (tr : Alg1Trace ε I) :
    lpCost tr.x ≤ (OPT I : ℝ) + 1 := by
  have h1 := tr.x_cost
  have h2 := lin_le_opt _ (alg1K_le_one ε hε I hI)
  have h3 : (OPT (alg1K ε I) : ℝ) ≤ OPT I := by exact_mod_cast opt_K_le ε hε I hI
  linarith

end KKAux

theorem solution (ε : ℝ) (hε : 0 < ε) (I : Multiset ℝ) (hI : IsInstance I)
    (tr : Alg1Trace ε I) :
    lpCost tr.x ≤ (OPT I : ℝ) + 1 :=
  KKAux.alg1_lpCost_le ε hε I hI tr
