-- Prove2me | solution 1 for IdentifyControl.SCY.ident_approx_to_setCoverY
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T08:39:52.933774+00:00
-- url     : https://prove2.me/submissions/4bdd1a84-8dc2-4390-bf6e-fd0139c263b7

import Mathlib
import Definitions.hex_c0.hex_49.Def_IdentifyControl_Controlling
import Definitions.hex_37.hex_40.Def_IdentifyControl_SetCoverY
import Definitions.hex_7e.hex_be.Def_SetCoverThreshold_SetCover_SCT_Defs
import Theorems.hex_a3.hex_6e.Thm_SetCoverThreshold_SetCover_SCT_mealy_polyTime
import Theorems.hex_02.hex_8c.Thm_CookPvsNP_polyTimeComputable_comp
import Theorems.hex_80.hex_c3.Thm_CookPvsNP_polyTimeComputable_tagged_pair
import Theorems.hex_89.hex_64.Thm_IdentifyControl_SCY_encoderY
import Theorems.hex_9f.hex_3e.Thm_IdentifyControl_SCY_decoderY

set_option autoImplicit false

-- ===== Solutions/IC6Y.lean =====
section

set_option autoImplicit false

namespace IdentifyControl.SCY

open IdentifyControl.SCX SetCoverThreshold.SetCover

lemma y_bits_differ (k h h' : ℕ) (hh : h < 2 ^ k) (hh' : h' < 2 ^ k) (hne : h ≠ h') :
    ∃ j < k, h.testBit j ≠ h'.testBit j := by
  by_contra hc
  push Not at hc
  apply hne
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < k
  · exact hc j hj
  · have a : h < 2 ^ j := lt_of_lt_of_le hh (Nat.pow_le_pow_right (by norm_num) (by omega))
    have b : h' < 2 ^ j := lt_of_lt_of_le hh' (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [Nat.testBit_eq_false_of_lt a, Nat.testBit_eq_false_of_lt b]

lemma y_code_eq_of {k a b : ℕ} (ha : a < 2 ^ k) (hb : b < 2 ^ k)
    (h : ∀ j : Fin k, ((if a.testBit j.val then 1 else 0 : ℝ)) = (if b.testBit j.val then 1 else 0)) :
    a = b := by
  by_contra hne
  obtain ⟨j, hj, hd⟩ := y_bits_differ k a b ha hb hne
  have := h ⟨j, hj⟩
  simp only at this
  cases ha' : a.testBit j <;> cases hb' : b.testBit j <;> simp_all

lemma lt_pow_of_lt {n u : ℕ} (hu : u < n) : u < 2 ^ kk n :=
  lt_of_lt_of_le hu (Nat.le_pow_clog (by norm_num) n)

lemma codes_lt {n h : ℕ} (hh : h ∈ codes n) : h < 2 ^ kk n := by
  simp only [codes, List.mem_append, List.mem_range, List.mem_map] at hh
  rcases hh with hh | ⟨j, hj, rfl⟩
  · exact lt_pow_of_lt hh
  · exact Nat.pow_lt_pow_right (by norm_num) hj

lemma lY_pos (n : ℕ) : 0 < lY n := by unfold lY; positivity

lemma mem_codes_of_lt {n u : ℕ} (hu : u < n) : u ∈ codes n := by
  simp [codes, hu]

lemma pow_mem_codes {n j : ℕ} (hj : j < kk n) : 2 ^ j ∈ codes n := by
  simp only [codes, List.mem_append, List.mem_range, List.mem_map]
  exact Or.inr ⟨j, hj, rfl⟩

lemma zero_mem_codes {n : ℕ} (hk : 0 < kk n) : 0 ∈ codes n := by
  apply mem_codes_of_lt
  rcases Nat.lt_or_ge n 1 with h | h
  · interval_cases n; simp [kk] at hk
  · omega

/-- **Claim 6.3 for `Y`**: `S` is identifying iff it contains every `e'_j` and, in every copy `i`,
the sets `T` with `e_{T,i} ∈ S` cover `U`. -/
theorem claimY {n r : ℕ} (fam : Fin r → Finset (Fin n)) (hcov : ∀ u : Fin n, ∃ T, u ∈ fam T)
    (S : Finset (ArcY n r)) :
    IsIdentifying (Ysc fam) S ↔
      (∀ j : Fin (kk n), Sum.inr j ∈ S) ∧
      ∀ i : Fin (lY n), ∀ u : Fin n, ∃ T, u ∈ fam T ∧ Sum.inl (T, i) ∈ S := by
  constructor
  · intro hS
    refine ⟨fun j => ?_, fun i u => ?_⟩
    · have h0 : ybar n r 0 ∈ Ysc fam := Or.inr ⟨0, zero_mem_codes (by have := j.2; omega), rfl⟩
      have h1 : ybar n r (2 ^ j.val) ∈ Ysc fam := Or.inr ⟨2 ^ j.val, pow_mem_codes j.2, rfl⟩
      have hne : ybar n r 0 ≠ ybar n r (2 ^ j.val) := by
        intro h
        have := congrFun h (Sum.inr j)
        simp [ybar, Nat.testBit_two_pow_self] at this
      obtain ⟨e, he, hd⟩ := hS _ h0 _ h1 hne
      rcases e with ⟨T, i⟩ | j'
      · simp [ybar] at hd
      · have : j' = j := by
          by_contra hjj
          apply hd
          simp only [ybar, Nat.zero_testBit, Bool.false_eq_true, if_false]
          rw [Nat.testBit_two_pow_of_ne (fun h => hjj (Fin.ext h.symm))]
          simp
        subst this; exact he
    · obtain ⟨T, hT⟩ := hcov u
      have h0 : yui fam u i ∈ Ysc fam := Or.inl ⟨u, i, rfl⟩
      have h1 : ybar n r u.val ∈ Ysc fam := Or.inr ⟨u.val, mem_codes_of_lt u.2, rfl⟩
      have hne : yui fam u i ≠ ybar n r u.val := by
        intro h
        have := congrFun h (Sum.inl (T, i))
        simp [yui, ybar, hT] at this
      obtain ⟨e, he, hd⟩ := hS _ h0 _ h1 hne
      rcases e with ⟨T', i'⟩ | j'
      · simp only [yui, ybar] at hd
        by_cases hc : i' = i ∧ u ∈ fam T'
        · obtain ⟨rfl, hu⟩ := hc; exact ⟨T', hu, he⟩
        · simp [hc] at hd
      · simp [yui, ybar] at hd
  · rintro ⟨hj, hc⟩ x hx x' hx' hne
    by_cases hcode : ∃ j : Fin (kk n), x (Sum.inr j) ≠ x' (Sum.inr j)
    · obtain ⟨j, hj'⟩ := hcode
      exact ⟨_, hj j, hj'⟩
    push Not at hcode
    rcases hx with ⟨u, i, rfl⟩ | ⟨h, hh, rfl⟩ <;> rcases hx' with ⟨u', i', rfl⟩ | ⟨h', hh', rfl⟩
    · have huu : u.val = u'.val :=
        y_code_eq_of (lt_pow_of_lt u.2) (lt_pow_of_lt u'.2) (fun j => hcode j)
      have hu : u = u' := Fin.ext huu
      subst hu
      have hii : i ≠ i' := fun h => hne (by rw [h])
      obtain ⟨T, hT, hS⟩ := hc i u
      refine ⟨_, hS, ?_⟩
      simp [yui, hT, hii]
    · obtain ⟨T, hT, hS⟩ := hc i u
      refine ⟨_, hS, ?_⟩
      simp [yui, ybar, hT]
    · obtain ⟨T, hT, hS⟩ := hc i' u'
      refine ⟨_, hS, ?_⟩
      simp [yui, ybar, hT]
    · have : h = h' := y_code_eq_of (codes_lt hh) (codes_lt hh') (fun j => hcode j)
      subst this; exact absurd rfl hne

theorem buildY {n r : ℕ} (fam : Fin r → Finset (Fin n)) (hcov : ∀ u : Fin n, ∃ T, u ∈ fam T)
    (C : Finset (Fin r)) (hC : ∀ u : Fin n, ∃ T ∈ C, u ∈ fam T) :
    ∃ S : Finset (ArcY n r), IsIdentifying (Ysc fam) S ∧ S.card = kk n + lY n * C.card := by
  classical
  let A : Finset (ArcY n r) := (Finset.univ : Finset (Fin (kk n))).map ⟨Sum.inr, Sum.inr_injective⟩
  let B : Finset (ArcY n r) := (C ×ˢ (Finset.univ : Finset (Fin (lY n)))).map ⟨Sum.inl, Sum.inl_injective⟩
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    simp only [A, B, Finset.mem_map, Function.Embedding.coeFn_mk] at hxA hxB
    obtain ⟨_, _, rfl⟩ := hxA
    obtain ⟨_, _, h⟩ := hxB
    exact Sum.inl_ne_inr h
  refine ⟨A.disjUnion B hdisj, ?_, ?_⟩
  · rw [claimY fam hcov]
    refine ⟨fun j => ?_, fun i u => ?_⟩
    · apply Finset.mem_disjUnion.2; left
      simp [A]
    · obtain ⟨T, hT, hu⟩ := hC u
      refine ⟨T, hu, ?_⟩
      apply Finset.mem_disjUnion.2; right
      simp only [B, Finset.mem_map, Function.Embedding.coeFn_mk]
      exact ⟨(T, i), by simp [hT], rfl⟩
  · rw [Finset.card_disjUnion]
    simp [A, B, Finset.card_product, mul_comm]

theorem extractY {n r : ℕ} (fam : Fin r → Finset (Fin n)) (hcov : ∀ u : Fin n, ∃ T, u ∈ fam T)
    (S : Finset (ArcY n r)) (hS : IsIdentifying (Ysc fam) S) :
    ∃ C : Finset (Fin r), (∀ u : Fin n, ∃ T ∈ C, u ∈ fam T) ∧ lY n * C.card + kk n ≤ S.card := by
  classical
  obtain ⟨hj, hc⟩ := (claimY fam hcov S).1 hS
  let Ci : Fin (lY n) → Finset (Fin r) := fun i => Finset.univ.filter (fun T => Sum.inl (T, i) ∈ S)
  have hcover : ∀ i u, ∃ T ∈ Ci i, u ∈ fam T := fun i u => by
    obtain ⟨T, hu, hT⟩ := hc i u
    exact ⟨T, by simp [Ci, hT], hu⟩
  have hne : (Finset.univ : Finset (Fin (lY n))).Nonempty := ⟨⟨0, lY_pos n⟩, Finset.mem_univ _⟩
  obtain ⟨i0, -, hmin⟩ := Finset.exists_min_image Finset.univ (fun i => (Ci i).card) hne
  refine ⟨Ci i0, hcover i0, ?_⟩
  let L : Finset (Fin r × Fin (lY n)) := Finset.univ.filter (fun p => Sum.inl p ∈ S)
  have hL : L.card = ∑ i, (Ci i).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro p hp
      simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      obtain ⟨h1, h2⟩ := hp
      simp only [Ci, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← h2]; exact h1
    · intro p hp q hq h
      simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
      exact Prod.ext h (hp.2.trans hq.2.symm)
    · intro T hT
      simp only [Ci, Finset.mem_filter, Finset.mem_univ, true_and] at hT
      exact ⟨(T, i), by simp [L, hT], rfl⟩
  have hsum : lY n * (Ci i0).card ≤ ∑ i, (Ci i).card := by
    have := Finset.card_nsmul_le_sum Finset.univ (fun i => (Ci i).card) (Ci i0).card
      (fun i _ => hmin i (Finset.mem_univ _))
    simpa using this
  have hdisj : Disjoint (L.map ⟨Sum.inl, Sum.inl_injective⟩)
      ((Finset.univ : Finset (Fin (kk n))).map ⟨Sum.inr, Sum.inr_injective⟩) := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hxA hxB
    obtain ⟨_, _, rfl⟩ := hxA
    obtain ⟨_, _, h⟩ := hxB
    exact Sum.inl_ne_inr h.symm
  have hsub : (L.map ⟨Sum.inl, Sum.inl_injective⟩).disjUnion
      ((Finset.univ : Finset (Fin (kk n))).map ⟨Sum.inr, Sum.inr_injective⟩) hdisj ⊆ S := by
    intro x hx
    rw [Finset.mem_disjUnion] at hx
    rcases hx with hx | hx
    · simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hx
      obtain ⟨p, hp, rfl⟩ := hx
      simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact hp
    · simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hx
      obtain ⟨j, _, rfl⟩ := hx
      exact hj j
  have := Finset.card_le_card hsub
  rw [Finset.card_disjUnion, Finset.card_map, Finset.card_map, Finset.card_univ, Fintype.card_fin] at this
  omega

/-- `|Y| ≤ ℓ n + n + k`, and `|Y| ≥ n` -/
theorem cardY {n r : ℕ} (fam : Fin r → Finset (Fin n)) :
    (Ysc fam).ncard ≤ lY n * n + n + kk n ∧ n ≤ (Ysc fam).ncard := by
  classical
  have hY : Ysc fam = Set.range (fun p : Fin n × Fin (lY n) => yui fam p.1 p.2) ∪
      (fun h => ybar n r h) '' {h | h ∈ codes n} := by
    ext x
    simp only [Ysc, Set.mem_setOf_eq, Set.mem_union, Set.mem_range, Set.mem_image, Prod.exists]
    constructor
    · rintro (⟨u, i, rfl⟩ | ⟨h, hh, rfl⟩)
      · exact Or.inl ⟨u, i, rfl⟩
      · exact Or.inr ⟨h, hh, rfl⟩
    · rintro (⟨u, i, rfl⟩ | ⟨h, hh, rfl⟩)
      · exact Or.inl ⟨u, i, rfl⟩
      · exact Or.inr ⟨h, hh, rfl⟩
  have hfin1 : (Set.range (fun p : Fin n × Fin (lY n) => yui fam p.1 p.2)).Finite := Set.finite_range _
  have hfin2 : ((fun h => ybar n r h) '' {h | h ∈ codes n}).Finite :=
    (List.finite_toSet (codes n)).image _
  constructor
  · rw [hY]
    calc (Set.range (fun p : Fin n × Fin (lY n) => yui fam p.1 p.2) ∪
          (fun h => ybar n r h) '' {h | h ∈ codes n}).ncard
        ≤ (Set.range (fun p : Fin n × Fin (lY n) => yui fam p.1 p.2)).ncard +
          ((fun h => ybar n r h) '' {h | h ∈ codes n}).ncard := Set.ncard_union_le _ _
      _ ≤ lY n * n + (n + kk n) := by
          gcongr
          · calc _ ≤ (Set.univ : Set (Fin n × Fin (lY n))).ncard := by
                  rw [← Set.image_univ]; exact Set.ncard_image_le Set.finite_univ
              _ = lY n * n := by rw [Set.ncard_univ]; simp [mul_comm]
          · calc _ ≤ ({h | h ∈ codes n} : Set ℕ).ncard := Set.ncard_image_le (List.finite_toSet _)
              _ ≤ (codes n).length := by
                  rw [show ({h | h ∈ codes n} : Set ℕ) = ((codes n).toFinset : Set ℕ) by ext; simp,
                    Set.ncard_coe_finset]
                  exact List.toFinset_card_le _
              _ = n + kk n := by simp [codes]
      _ = lY n * n + n + kk n := by ring
  · have hinj : Function.Injective (fun u : Fin n => yui fam u ⟨0, lY_pos n⟩) := by
      intro u u' h
      apply Fin.ext
      apply y_code_eq_of (lt_pow_of_lt u.2) (lt_pow_of_lt u'.2)
      intro j
      have := congrFun h (Sum.inr j)
      simpa [yui] using this
    have hsub : Set.range (fun u : Fin n => yui fam u ⟨0, lY_pos n⟩) ⊆ Ysc fam := by
      rintro _ ⟨u, rfl⟩; exact Or.inl ⟨u, _, rfl⟩
    have hfin : (Ysc fam).Finite := by rw [hY]; exact hfin1.union hfin2
    calc n = Nat.card (Fin n) := by simp
      _ = (Set.range (fun u : Fin n => yui fam u ⟨0, lY_pos n⟩)).ncard :=
          (Set.ncard_range_of_injective hinj).symm
      _ ≤ (Ysc fam).ncard := Set.ncard_le_ncard hsub hfin

end IdentifyControl.SCY

end

-- ===== Solutions/IC6YS.lean =====
section

set_option autoImplicit false

namespace IdentifyControl.SCY

open IdentifyControl.SCX SetCoverThreshold.SetCover

lemma getD_flatMap_unif {α β : Type} (l : List α) (f : α → List β) (L : ℕ)
    (hL : ∀ a, (f a).length = L) (d : β) :
    ∀ (t : ℕ) (ht : t < l.length) (i : ℕ), i < L →
      (l.flatMap f).getD (i + L * t) d = (f l[t]).getD i d := by
  induction l with
  | nil => intro t ht; simp at ht
  | cons a l ih =>
    intro t ht i hi
    rw [List.flatMap_cons]
    cases t with
    | zero =>
      rw [List.getD_append _ _ _ _ (by rw [hL]; simpa using hi)]
      simp
    | succ t =>
      rw [List.getD_append_right _ _ _ _ (by rw [hL]; nlinarith)]
      have : i + L * (t + 1) - (f a).length = i + L * t := by rw [hL]; ring_nf; omega
      rw [this, ih t (by simpa using ht) i hi]
      simp

lemma length_flatMap_unif {α β : Type} (l : List α) (f : α → List β) (L : ℕ)
    (hL : ∀ a, (f a).length = L) : (l.flatMap f).length = l.length * L := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.flatMap_cons, List.length_append, ih, hL]; simp; ring

variable (I : SCInstance)

/-- the numbering of the arcs -/
def eA : ArcY I.n I.sets.length ≃ Fin (gadgetY I).m :=
  (Equiv.sumCongr finProdFinEquiv (Equiv.refl _)).trans finSumFinEquiv

lemma eA_inl (T : Fin I.sets.length) (i : Fin (lY I.n)) :
    (eA I (Sum.inl (T, i))).val = i.val + lY I.n * T.val := by
  rfl

lemma eA_inr (j : Fin (kk I.n)) :
    (eA I (Sum.inr j)).val = I.sets.length * lY I.n + j.val := by
  rfl

/-- a 0/1 vector as a real vector -/
def realify {m : ℕ} (x : Fin m → Bool) : Fin m → ℝ := fun p => if x p then 1 else 0

lemma realify_inj {m : ℕ} : Function.Injective (realify (m := m)) := by
  intro x y h
  funext p
  have := congrFun h p
  unfold realify at this
  cases hx : x p <;> cases hy : y p <;> simp_all

lemma blk_len (u : Fin I.n) (i : ℕ) (T : Finset (Fin I.n)) :
    ((List.range (lY I.n)).map (fun i' => decide (i' = i ∧ u ∈ T))).length = lY I.n := by simp

lemma xrow_inl (u : Fin I.n) (i : ℕ) (T : Fin I.sets.length) (i' : Fin (lY I.n)) :
    (yrowList I u i).getD (eA I (Sum.inl (T, i'))).val false = decide (i'.val = i ∧ u ∈ I.sets[T]) := by
  rw [eA_inl, yrowList, List.getD_append]
  · rw [getD_flatMap_unif _ _ (lY I.n) (blk_len I u i) false T.val T.isLt i'.val i'.isLt]
    simp
  · rw [length_flatMap_unif _ _ (lY I.n) (blk_len I u i)]
    have := T.isLt; have := i'.isLt; nlinarith

lemma xrow_inr (u : Fin I.n) (i : ℕ) (j : Fin (kk I.n)) :
    (yrowList I u i).getD (eA I (Sum.inr j)).val false = u.val.testBit j.val := by
  rw [eA_inr, yrowList, List.getD_append_right]
  · rw [length_flatMap_unif _ _ (lY I.n) (blk_len I u i)]
    simp
  · rw [length_flatMap_unif _ _ (lY I.n) (blk_len I u i)]; omega

lemma brow_inl (h : ℕ) (T : Fin I.sets.length) (i' : Fin (lY I.n)) :
    (ybrowList I h).getD (eA I (Sum.inl (T, i'))).val false = false := by
  rw [eA_inl, ybrowList, List.getD_append]
  · simp
  · simp; have := T.isLt; have := i'.isLt; nlinarith

lemma brow_inr (h : ℕ) (j : Fin (kk I.n)) :
    (ybrowList I h).getD (eA I (Sum.inr j)).val false = h.testBit j.val := by
  rw [eA_inr, ybrowList, List.getD_append_right]
  · simp
  · simp

lemma row_eq (u : Fin I.n) (i : Fin (lY I.n)) :
    realify (fun p : Fin (gadgetY I).m => (yrowList I u i).getD p.val false) =
      yui I.sets.get u i ∘ (eA I).symm := by
  funext p
  obtain ⟨a, rfl⟩ := (eA I).surjective p
  simp only [Function.comp_apply, Equiv.symm_apply_apply, realify]
  rcases a with ⟨T, i'⟩ | j
  · simp only [xrow_inl]
    simp [yui, Fin.ext_iff]
  · simp only [xrow_inr]
    simp [yui]

lemma brow_eq (h : ℕ) :
    realify (fun p : Fin (gadgetY I).m => (ybrowList I h).getD p.val false) =
      ybar I.n I.sets.length h ∘ (eA I).symm := by
  funext p
  obtain ⟨a, rfl⟩ := (eA I).surjective p
  simp only [Function.comp_apply, Equiv.symm_apply_apply, realify]
  rcases a with ⟨T, i'⟩ | j
  · simp only [brow_inl]; simp [ybar]
  · simp only [brow_inr]; simp [ybar]

lemma mem_gX (x : Fin (gadgetY I).m → Bool) : x ∈ (gadgetY I).X ↔
    (∃ (u : Fin I.n) (i : ℕ), i < lY I.n ∧
      (fun p : Fin (gadgetY I).m => (yrowList I u i).getD p.val false) = x) ∨
    ∃ h : ℕ, h ∈ codes I.n ∧ (fun p : Fin (gadgetY I).m => (ybrowList I h).getD p.val false) = x := by
  have hX : (gadgetY I).X = (List.finRange I.n).flatMap (fun u => (List.range (lY I.n)).map
      (fun i (p : Fin (gadgetY I).m) => (yrowList I u i).getD p.val false)) ++
      (codes I.n).map (fun h (p : Fin (gadgetY I).m) => (ybrowList I h).getD p.val false) :=
    rfl
  rw [hX]
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range, List.mem_finRange,
    true_and]

lemma toSet_eq : (gadgetY I).toSet =
    (fun v => v ∘ (eA I).symm) '' Ysc I.sets.get := by
  ext y
  simp only [ExplicitInst.toSet, Set.mem_image, Ysc]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hy : (fun e => if x e then (1 : ℝ) else 0) = realify x := rfl
    rw [hy]
    rw [mem_gX] at hx
    rcases hx with ⟨u, i, hi, rfl⟩ | ⟨h, hh, rfl⟩
    · exact ⟨_, Or.inl ⟨u, ⟨i, hi⟩, rfl⟩, (row_eq I u ⟨i, hi⟩).symm⟩
    · exact ⟨_, Or.inr ⟨h, hh, rfl⟩, (brow_eq I h).symm⟩
  · rintro ⟨v, hv, rfl⟩
    rcases hv with ⟨u, i, rfl⟩ | ⟨h, hh, rfl⟩
    · refine ⟨fun p => (yrowList I u i).getD p.val false, ?_, (row_eq I u i).symm⟩
      rw [mem_gX]
      exact Or.inl ⟨u, i.val, i.isLt, rfl⟩
    · refine ⟨fun p => (ybrowList I h).getD p.val false, ?_, (brow_eq I h).symm⟩
      rw [mem_gX]
      exact Or.inr ⟨h, hh, rfl⟩

lemma ident_transport {α β : Type} (e : α ≃ β) (X : Set (α → ℝ)) (S : Finset α) :
    IsIdentifying X S ↔ IsIdentifying ((fun v => v ∘ e.symm) '' X) (S.map e.toEmbedding) := by
  constructor
  · rintro h _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩ hne
    have hne' : x ≠ x' := by rintro rfl; exact hne rfl
    obtain ⟨a, ha, hxa⟩ := h x hx x' hx' hne'
    exact ⟨e a, Finset.mem_map_of_mem _ ha, by simpa using hxa⟩
  · intro h x hx x' hx' hne
    have hne' : x ∘ e.symm ≠ x' ∘ e.symm := by
      intro heq; apply hne; funext a
      simpa using congrFun heq (e a)
    obtain ⟨b, hb, hxb⟩ := h _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩ hne'
    rw [Finset.mem_map] at hb
    obtain ⟨a, ha, rfl⟩ := hb
    exact ⟨a, ha, by simpa using hxb⟩

theorem gadgetY_spec_main (hcov : I.Coverable) :
    I.n ≤ (gadgetY I).card ∧ (gadgetY I).card ≤ lY I.n * I.n + I.n + kk I.n ∧
    ∃ e : ArcY I.n I.sets.length ≃ Fin (gadgetY I).m, ∀ S : Finset (ArcY I.n I.sets.length),
      IsIdentifying (Ysc I.sets.get) S ↔ IsIdentifying (gadgetY I).toSet (S.map e.toEmbedding) := by
  have h1 : (gadgetY I).toSet = realify '' ((gadgetY I).X.toFinset : Set _) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, List.mem_toFinset.mpr hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, List.mem_toFinset.mp hx, rfl⟩
  have h2 : (gadgetY I).toSet.ncard = (gadgetY I).card := by
    rw [h1, Set.ncard_image_of_injective _ realify_inj, Set.ncard_coe_finset]; rfl
  have h3 : (gadgetY I).toSet.ncard = (Ysc I.sets.get).ncard := by
    rw [toSet_eq, Set.ncard_image_of_injective]
    intro v w hvw
    funext a
    simpa using congrFun hvw (eA I a)
  obtain ⟨c1, c2⟩ := cardY I.sets.get
  rw [← h2, h3]
  exact ⟨c2, c1, eA I, fun S => by rw [toSet_eq]; exact ident_transport _ _ _⟩

end IdentifyControl.SCY

end

-- ===== Solutions/IC6YE.lean =====
section

set_option autoImplicit false

namespace IdentifyControl.SCY

open IdentifyControl.SCX

lemma kk_le_self (n : ℕ) : kk n ≤ n := by
  unfold kk
  rw [Nat.clog_le_iff_le_pow (by norm_num)]
  exact (Nat.lt_two_pow_self).le

lemma log_le_of_ge (η : ℝ) (hη : 0 < η) : ∃ K : ℕ, 4 ≤ K ∧ ∀ k : ℕ, K ≤ k →
    Real.log ((k : ℝ) ^ 2 + 3) ≤ η * ((k : ℝ) - 1) * Real.log 2 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ho := Real.isLittleO_log_id_atTop
  have hε : 0 < η * Real.log 2 / 4 := by positivity
  have hev := ho.def hε
  rw [Filter.eventually_atTop] at hev
  obtain ⟨X0, hX0⟩ := hev
  obtain ⟨K0, hK0⟩ := exists_nat_ge X0
  refine ⟨max 4 K0, le_max_left _ _, fun k hk => ?_⟩
  have hk4 : (4 : ℝ) ≤ k := by exact_mod_cast le_trans (le_max_left _ _) hk
  have hkX : X0 ≤ (k : ℝ) + 2 := by
    have : (K0 : ℝ) ≤ k := by exact_mod_cast le_trans (le_max_right _ _) hk
    linarith
  have h1 := hX0 _ hkX
  simp only [Real.norm_eq_abs, id] at h1
  have hpos : (0 : ℝ) < (k : ℝ) + 2 := by linarith
  rw [abs_of_pos hpos, abs_of_nonneg (Real.log_nonneg (by linarith))] at h1
  have h2 : Real.log ((k : ℝ) ^ 2 + 3) ≤ 2 * Real.log ((k : ℝ) + 2) := by
    rw [← Real.log_rpow hpos]
    apply Real.log_le_log (by positivity)
    have : ((k : ℝ) + 2) ^ (2 : ℝ) = ((k : ℝ) + 2) ^ 2 := by norm_cast
    rw [this]; nlinarith
  nlinarith

lemma two_pow_lt_of_clog {n : ℕ} (hn : 2 ≤ n) : (2 : ℝ) ^ (kk n - 1) < n := by
  have := Nat.pow_pred_clog_lt_self (by norm_num : 1 < 2) (by omega : 1 < n)
  unfold kk
  have h : 2 ^ (Nat.clog 2 n - 1) < n := by
    rwa [Nat.pred_eq_sub_one] at this
  exact_mod_cast h

lemma log_n_ge {n : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ kk n) :
    ((kk n : ℝ) - 1) * Real.log 2 ≤ Real.log n := by
  have h := two_pow_lt_of_clog hn
  have hpos : (0 : ℝ) < 2 ^ (kk n - 1) := by positivity
  have := Real.log_le_log hpos h.le
  rw [Real.log_pow] at this
  have hc : ((kk n - 1 : ℕ) : ℝ) = (kk n : ℝ) - 1 := by push_cast [Nat.cast_sub hk]; ring
  rw [hc] at this
  linarith

/-- The estimate for `Y`: for `c < 1`, eventually
`c ln(ℓn + n + k) (k/ℓ + m) ≤ ((1 + c)/2) ln n · m`. -/
theorem estimateY (c : ℝ) (hc : 0 < c) (hc1 : c < 1) :
    ∃ N : ℕ, ∀ n m : ℕ, N ≤ n → 1 ≤ m →
      c * Real.log ((lY n : ℝ) * n + n + kk n) * ((kk n : ℝ) / lY n + m) ≤
        (1 + c) / 2 * Real.log n * m := by
  set η : ℝ := min 1 ((1 - c) / (6 * c)) with hηdef
  have hη : 0 < η := lt_min one_pos (div_pos (by linarith) (by linarith))
  have hη1 : η ≤ 1 := min_le_left _ _
  have hη2 : η ≤ (1 - c) / (6 * c) := min_le_right _ _
  obtain ⟨K1, hK14, hK1⟩ := log_le_of_ge η hη
  obtain ⟨K2, hK2⟩ := exists_nat_gt (1 / η)
  set K := max K1 K2 with hK
  refine ⟨2 ^ K + 1, fun n m hn hm => ?_⟩
  have hn2 : 2 ≤ n := by have := Nat.one_le_two_pow (n := K); omega
  have hkK : K ≤ kk n := by
    unfold kk
    by_contra h
    push Not at h
    have : n ≤ 2 ^ K := by
      have h1 := Nat.le_pow_clog (by norm_num : 1 < 2) n
      exact le_trans h1 (Nat.pow_le_pow_right (by norm_num) h.le)
    omega
  set k := kk n with hkdef
  have hk1 : K1 ≤ k := le_trans (le_max_left _ _) hkK
  have hk2 : K2 ≤ k := le_trans (le_max_right _ _) hkK
  have hk4 : (4 : ℝ) ≤ k := by exact_mod_cast le_trans hK14 hk1
  have hkpos : (0 : ℝ) < k := by linarith
  have hinvk : 1 / (k : ℝ) ≤ η := by
    have : 1 / η < k := lt_of_lt_of_le hK2 (by exact_mod_cast hk2)
    rw [div_lt_iff₀ hη] at this
    rw [div_le_iff₀ hkpos]; linarith
  have hlogk := hK1 k hk1
  have hlogn := log_n_ge hn2 (by omega)
  have hlnpos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hlY : (lY n : ℝ) = (k : ℝ) ^ 2 + 1 := by simp [lY, hkdef]
  -- the size bound
  have hkn : (k : ℝ) ≤ n := by exact_mod_cast kk_le_self n
  have hsize : (lY n : ℝ) * n + n + k ≤ ((k : ℝ) ^ 2 + 3) * n := by rw [hlY]; nlinarith
  have hlog1 : Real.log ((lY n : ℝ) * n + n + k) ≤ Real.log n + Real.log ((k : ℝ) ^ 2 + 3) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    apply Real.log_le_log (by rw [hlY]; positivity)
    linarith
  have hlog2 : Real.log n + Real.log ((k : ℝ) ^ 2 + 3) ≤ (1 + η) * Real.log n := by
    have : Real.log ((k : ℝ) ^ 2 + 3) ≤ η * Real.log n := by
      calc _ ≤ η * ((k : ℝ) - 1) * Real.log 2 := hlogk
        _ = η * (((k : ℝ) - 1) * Real.log 2) := by ring
        _ ≤ η * Real.log n := mul_le_mul_of_nonneg_left hlogn hη.le
    linarith
  have hfrac : (k : ℝ) / lY n + m ≤ (1 + η) * m := by
    rw [hlY]
    have h1 : (k : ℝ) / ((k : ℝ) ^ 2 + 1) ≤ 1 / k := by
      rw [div_le_div_iff₀ (by positivity) hkpos]; nlinarith
    nlinarith
  have hlogX : 0 ≤ Real.log ((lY n : ℝ) * n + n + k) := by
    apply Real.log_nonneg; rw [hlY]; nlinarith
  have hfr0 : 0 ≤ (k : ℝ) / lY n + m := by positivity
  calc c * Real.log ((lY n : ℝ) * n + n + k) * ((k : ℝ) / lY n + m)
      ≤ c * ((1 + η) * Real.log n) * ((1 + η) * m) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left (le_trans hlog1 hlog2) hc.le) hfrac hfr0
        positivity
    _ = c * (1 + η) ^ 2 * (Real.log n * m) := by ring
    _ ≤ (1 + c) / 2 * (Real.log n * m) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have : c * (1 + η) ^ 2 ≤ c * (1 + 3 * η) := by
          apply mul_le_mul_of_nonneg_left _ hc.le; nlinarith
        have h6 : c * (3 * η) ≤ (1 - c) / 2 := by
          have := mul_le_mul_of_nonneg_left hη2 (by linarith : (0 : ℝ) ≤ 3 * c)
          rw [show 3 * c * ((1 - c) / (6 * c)) = (1 - c) / 2 by field_simp; ring] at this
          linarith
        nlinarith
    _ = (1 + c) / 2 * Real.log n * m := by ring

end IdentifyControl.SCY

end

-- ===== Solutions/IC6YR.lean =====
section

set_option autoImplicit false

namespace IdentifyControl.SCY

open IdentifyControl.SCX SetCoverThreshold.SetCover

lemma y_count_ofFn {m : ℕ} (S : Finset (Fin m)) :
    (List.ofFn fun i : Fin m => decide (i ∈ S)).count true = S.card := by
  rw [List.ofFn_eq_map, List.count_eq_countP, List.countP_map]
  have : S = Finset.univ.filter (· ∈ S) := by ext; simp
  conv_rhs => rw [this]
  rw [Fin.univ_def]
  simp [Finset.filter, List.countP_eq_length_filter, Function.comp_def]

lemma y_id : CookPvsNP.PolyTimeComputable (fun x : List (Option Bool) => x) := by
  have h : (fun x : List (Option Bool) => x) = SCT.mealy (fun (_ : Unit) (a : Option Bool) => ((), [a])) () := by
    funext x
    induction x with
    | nil => rfl
    | cons a x ih => simp only [SCT.mealy]; rw [← ih]; rfl
  rw [h]
  exact SCT.mealy_polyTime _ _

theorem identY_main (c : ℝ) (hc : 0 < c) (hc1 : c < 1) (n₀ : ℕ)
    (A : List Sym → List Sym) (hA : CookPvsNP.PolyTimeComputable A)
    (hspec : ∀ I : ExplicitInst, ∃ S : Finset (Fin I.m), A I.enc = encSet S ∧
      IsIdentifying I.toSet S ∧
      (n₀ ≤ I.card → ∀ S' : Finset (Fin I.m), IsIdentifying I.toSet S' →
        (S.card : ℝ) ≤ c * Real.log I.card * S'.card)) :
    SetCoverThreshold.SetCover.ApproximableWithin (fun n => (1 + c) / 2 * Real.log n) := by
  obtain ⟨G, hG, hGe⟩ := encoderY
  obtain ⟨D, hD, hDe⟩ := decoderY
  obtain ⟨N, hN⟩ := estimateY c hc hc1
  have hAG : CookPvsNP.PolyTimeComputable (A ∘ G) := CookPvsNP.polyTimeComputable_comp G A hG hA
  have hT := CookPvsNP.polyTimeComputable_tagged_pair _ _ y_id hAG
  refine ⟨_, CookPvsNP.polyTimeComputable_comp _ D hT hD, max N (max n₀ 2), ?_⟩
  intro I hn hcovI
  have hN1 : N ≤ I.n := le_trans (le_max_left _ _) hn
  have hn0 : n₀ ≤ I.n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn1 : 2 ≤ I.n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hcov : ∀ u : Fin I.n, ∃ T, u ∈ I.sets.get T := by
    intro u
    obtain ⟨T, hT, hu⟩ := hcovI u
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hT
    exact ⟨i, hu⟩
  obtain ⟨hcard0, hcard1, e, he⟩ := gadgetY_spec_main I hcovI
  obtain ⟨S, hAS, hSid, hSr⟩ := hspec (gadgetY I)
  have hll : 0 < lY I.n := lY_pos _
  have hout : ((D ∘ fun x => x.map (some ∘ Sum.inl) ++ none :: ((A ∘ G) x).map (some ∘ Sum.inr))
      I.encode).length = S.card / lY I.n := by
    simp only [Function.comp_apply, hGe, hAS, encSet]
    rw [hDe, List.length_replicate, y_count_ofFn]
  rw [hout]
  set S₀ : Finset (ArcY I.n I.sets.length) := S.map e.symm.toEmbedding with hS₀
  have hS₀e : S₀.map e.toEmbedding = S := by
    rw [hS₀, Finset.map_map]
    convert Finset.map_refl
    ext x; simp
  have hS₀id : IsIdentifying (Ysc I.sets.get) S₀ := by
    rw [he, hS₀e]; exact hSid
  have hS₀card : S₀.card = S.card := by rw [hS₀, Finset.card_map]
  constructor
  · obtain ⟨C, hC, hCle⟩ := extractY I.sets.get hcov S₀ hS₀id
    refine ⟨C, hC, ?_⟩
    rw [Nat.le_div_iff_mul_le hll]
    rw [hS₀card] at hCle
    nlinarith
  · intro C₀ hC₀
    obtain ⟨S', hS'id, hS'card⟩ := buildY I.sets.get hcov C₀ hC₀
    have hS'J : IsIdentifying (gadgetY I).toSet (S'.map e.toEmbedding) := (he S').mp hS'id
    have hr := hSr (le_trans hn0 hcard0) _ hS'J
    rw [Finset.card_map, hS'card] at hr
    have hC₀pos : 1 ≤ C₀.card := by
      obtain ⟨T, hT, _⟩ := hC₀ ⟨0, by omega⟩
      exact Finset.card_pos.mpr ⟨T, hT⟩
    have hest := hN I.n C₀.card hN1 hC₀pos
    have hllR : (0 : ℝ) < lY I.n := by exact_mod_cast hll
    have hdiv : ((S.card / lY I.n : ℕ) : ℝ) ≤ (S.card : ℝ) / lY I.n := Nat.cast_div_le
    -- `ln |J| ≤ ln (ℓ n + n + k)`
    have hJpos : (0 : ℝ) < (gadgetY I).card := by
      have : (2 : ℝ) ≤ (gadgetY I).card := by exact_mod_cast le_trans hn1 hcard0
      linarith
    have hlogJ : Real.log (gadgetY I).card ≤ Real.log ((lY I.n : ℝ) * I.n + I.n + kk I.n) := by
      apply Real.log_le_log hJpos
      exact_mod_cast hcard1
    have hlogJ0 : 0 ≤ Real.log (gadgetY I).card := by
      apply Real.log_nonneg
      have : (2 : ℝ) ≤ (gadgetY I).card := by exact_mod_cast le_trans hn1 hcard0
      linarith
    have hr' : (S.card : ℝ) ≤ c * Real.log ((lY I.n : ℝ) * I.n + I.n + kk I.n) *
        ((kk I.n : ℝ) + lY I.n * C₀.card) := by
      have h1 : (S.card : ℝ) ≤ c * Real.log (gadgetY I).card * ((kk I.n : ℝ) + lY I.n * C₀.card) := by
        have := hr; push_cast at this; exact this
      have h2 : c * Real.log (gadgetY I).card * ((kk I.n : ℝ) + lY I.n * C₀.card) ≤
          c * Real.log ((lY I.n : ℝ) * I.n + I.n + kk I.n) * ((kk I.n : ℝ) + lY I.n * C₀.card) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left hlogJ hc.le
      linarith
    have key : (S.card : ℝ) / lY I.n ≤
        c * Real.log ((lY I.n : ℝ) * I.n + I.n + kk I.n) * ((kk I.n : ℝ) / lY I.n + C₀.card) := by
      rw [div_le_iff₀ hllR]
      have h1 : ((kk I.n : ℝ) / lY I.n + C₀.card) * lY I.n = (kk I.n : ℝ) + lY I.n * C₀.card := by
        field_simp
      have h2 : c * Real.log ((lY I.n : ℝ) * I.n + I.n + kk I.n) * ((kk I.n : ℝ) / lY I.n + C₀.card) *
          lY I.n = c * Real.log ((lY I.n : ℝ) * I.n + I.n + kk I.n) * ((kk I.n : ℝ) + lY I.n * C₀.card) := by
        rw [← h1]; ring
      linarith
    linarith

end IdentifyControl.SCY

end


open IdentifyControl in
theorem solution (c : ℝ) (hc : 0 < c) (hc1 : c < 1) (n₀ : ℕ)
    (A : List Sym → List Sym) (hA : CookPvsNP.PolyTimeComputable A)
    (hspec : ∀ I : ExplicitInst, ∃ S : Finset (Fin I.m), A I.enc = encSet S ∧
      IsIdentifying I.toSet S ∧
      (n₀ ≤ I.card → ∀ S' : Finset (Fin I.m), IsIdentifying I.toSet S' →
        (S.card : ℝ) ≤ c * Real.log I.card * S'.card)) :
    SetCoverThreshold.SetCover.ApproximableWithin (fun n => (1 + c) / 2 * Real.log n) :=
  IdentifyControl.SCY.identY_main c hc hc1 n₀ A hA hspec
