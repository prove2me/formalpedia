-- Prove2me | solution 1 for AgnosticTNS.Aux.R614.lemma_6_13
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:50:16.694313+00:00
-- url     : https://prove2.me/submissions/3f48d31a-0176-46d3-a318-828041e5f1f3

import Mathlib
import Definitions.hex_4c.hex_9b.Def_AgnosticTNS_Supplement_tcw
import Definitions.hex_45.hex_df.Def_AgnosticTNS_Supplement_IsEmptyBagRemoval

namespace AgnosticTNS.R614
open SimpleGraph

variable {N : ℕ} {T : SimpleGraph (Fin N)}

lemma adj_dist (hT : T.IsTree) {a b : Fin N} (h : T.Adj a b) (s : Fin N) :
    T.dist s a = T.dist s b + 1 ∨ T.dist s b = T.dist s a + 1 :=
  hT.dist_eq_dist_add_one_of_adj s h

lemma dist_comm' (a b : Fin N) : T.dist a b = T.dist b a := SimpleGraph.dist_comm

lemma dist_zero_iff (hT : T.IsTree) {a b : Fin N} : T.dist a b = 0 ↔ a = b := by
  rw [SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable]
  constructor
  · rintro (h | h)
    · exact h
    · exact absurd (hT.connected a b) h
  · intro h; exact Or.inl h

lemma dist_one {a b : Fin N} (h : T.Adj a b) : T.dist a b = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr h

lemma tri (hT : T.IsTree) (u v w : Fin N) : T.dist u w ≤ T.dist u v + T.dist v w :=
  hT.connected.dist_triangle

lemma exists_adj_pred (hT : T.IsTree) {u v : Fin N} (huv : u ≠ v) :
    ∃ u', T.Adj u u' ∧ T.dist u' v + 1 = T.dist u v := by
  obtain ⟨p, _, hl⟩ := hT.connected.exists_path_of_dist u v
  cases p with
  | nil => exact absurd rfl huv
  | @cons _ w _ h q =>
    refine ⟨w, h, ?_⟩
    have h1 := SimpleGraph.dist_le q
    have h2 := tri hT u w v
    rw [dist_one h] at h2
    simp only [Walk.length_cons] at hl
    omega

lemma cross_edge (hT : T.IsTree) {p c a b : Fin N} (hpc : T.Adj p c)
    (ha : T.dist a p = T.dist a c + 1) (hb : T.dist b c = T.dist b p + 1) (hab : T.Adj a b) :
    a = c ∧ b = p := by
  classical
  have e1 := adj_dist hT hab c
  have e2 := adj_dist hT hab p
  rw [dist_comm' a p, dist_comm' a c] at ha
  rw [dist_comm' b c, dist_comm' b p] at hb
  have hB1 : T.dist c b = T.dist c a + 1 := by omega
  have hB2 : T.dist p b = T.dist c a := by omega
  obtain ⟨P, hP, hPl⟩ := hT.connected.exists_path_of_dist c a
  have hbP : b ∉ P.support := by
    intro hm
    have := SimpleGraph.dist_le (P.takeUntil b hm)
    have := P.length_takeUntil_le_length hm
    omega
  obtain ⟨R, hR, hRl⟩ := hT.connected.exists_path_of_dist p b
  have hcR : c ∉ R.support := by
    intro hm
    have := SimpleGraph.dist_le (R.dropUntil c hm)
    have := R.length_dropUntil_le_length hm
    omega
  have hX : (P.concat hab).IsPath := hP.concat hbP hab
  have hQ : (Walk.cons hpc.symm R).IsPath := hR.cons hcR
  have hXQ := (hT.existsUnique_path c b).unique hX hQ
  have hpQ : p ∈ (Walk.cons hpc.symm R).support := by
    simp [Walk.support_cons, R.start_mem_support]
  rw [← hXQ, Walk.support_concat] at hpQ
  rw [List.mem_append, List.mem_singleton] at hpQ
  rcases hpQ with hm | hm
  · have := SimpleGraph.dist_le (P.dropUntil p hm)
    have := P.length_dropUntil_le_length hm
    omega
  · subst hm
    have h0 : T.dist c a = 0 := by rw [← hB2]; exact (dist_zero_iff hT).2 rfl
    exact ⟨((dist_zero_iff hT).1 h0).symm, rfl⟩

lemma sep_dist (hT : T.IsTree) {p c : Fin N} (hpc : T.Adj p c) :
    ∀ (k : ℕ) (x y : Fin N), T.dist x y = k → T.dist x p = T.dist x c + 1 →
      T.dist y c = T.dist y p + 1 → T.dist x y = T.dist x c + 1 + T.dist p y := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k IH =>
  intro x y hk hx hy
  -- upper bound
  have up : T.dist x y ≤ T.dist x c + 1 + T.dist p y := by
    have := tri hT x c y
    rw [dist_comm' c y] at this
    rw [dist_comm' p y]; omega
  have hxy : x ≠ y := by
    rintro rfl; omega
  obtain ⟨x', hxx', hd⟩ := exists_adj_pred hT hxy
  have lo : T.dist x c + 1 + T.dist p y ≤ T.dist x y := by
    rcases adj_dist hT hpc x' with h1 | h1
    · -- x' on p-side relative... h1 : dist x' p = dist x' c + 1  (c-side)
      have := IH (T.dist x' y) (by omega) x' y rfl h1 hy
      have := tri hT x x' c
      rw [dist_one hxx'] at this
      omega
    · obtain ⟨rfl, rfl⟩ := cross_edge hT hpc hx h1 hxx'
      have h0 : T.dist x x = 0 := (dist_zero_iff hT).2 rfl
      rw [dist_comm' x' y] at *
      omega
  omega

lemma side_unique (hT : T.IsTree) {t t1 t2 s : Fin N} (h1 : T.Adj t t1) (h2 : T.Adj t t2)
    (hs1 : T.dist s t = T.dist s t1 + 1) (hs2 : T.dist s t = T.dist s t2 + 1) : t1 = t2 := by
  by_contra hne
  have e := adj_dist hT h1 t2
  rw [dist_comm' t2 t, dist_one h2] at e
  rcases e with e | e
  · exact hne ((dist_zero_iff hT).1 (by rw [dist_comm']; omega))
  · have := sep_dist hT h1 _ s t2 rfl hs1 (by rw [dist_comm' t2 t, dist_one h2]; omega)
    rw [dist_comm' t t2, dist_one h2.symm] at this
    omega

lemma side_exists (hT : T.IsTree) {t s : Fin N} (hs : s ≠ t) :
    ∃ t', T.Adj t t' ∧ T.dist s t = T.dist s t' + 1 := by
  obtain ⟨t', h, hd⟩ := exists_adj_pred hT hs.symm
  exact ⟨t', h, by rw [dist_comm' s t, dist_comm' s t']; omega⟩

lemma subtree_char (hT : T.IsTree) {p c r : Fin N} (hpc : T.Adj p c)
    (hr : T.dist r c = T.dist r p + 1) (u : Fin N) :
    T.dist u p = T.dist u c + 1 ↔ T.dist r u = T.dist r c + T.dist c u := by
  constructor
  · intro hu
    have := sep_dist hT hpc _ u r rfl hu hr
    rw [dist_comm' u r, dist_comm' p r] at this
    rw [dist_comm' c u]; omega
  · intro h
    rcases adj_dist hT hpc u with h1 | h1
    · exact h1
    · exfalso
      have := tri hT r p u
      rw [dist_comm' p u, dist_comm' c u] at *
      omega

end AgnosticTNS.R614

namespace AgnosticTNS.R614
open SimpleGraph AgnosticTNS.Supplement


section enc
variable {n : ℕ} (d : ℕ)

def encS (S : Finset (Fin n)) (a : Fin n → ℕ) : ℕ :=
  ∑ v ∈ S, a v * d ^ (S.filter (· < v)).card

lemma encS_insert (M : Fin n) (S : Finset (Fin n)) (hM : ∀ x ∈ S, x < M) (a : Fin n → ℕ) :
    encS d (insert M S) a = encS d S a + a M * d ^ S.card := by
  have hMS : M ∉ S := fun h => lt_irrefl _ (hM M h)
  unfold encS
  rw [Finset.sum_insert hMS, add_comm]
  congr 1
  · apply Finset.sum_congr rfl
    intro v hv
    rw [Finset.filter_insert, if_neg (not_lt.2 (le_of_lt (hM v hv)))]
  · rw [Finset.filter_insert, if_neg (lt_irrefl M)]
    rw [Finset.filter_true_of_mem (fun x hx => hM x hx)]

lemma encS_lt (S : Finset (Fin n)) (a : Fin n → ℕ) (ha : ∀ v ∈ S, a v < d) :
    encS d S a < d ^ S.card := by
  induction S using Finset.induction_on_max with
  | empty => simp [encS]
  | insert M S hM IH =>
    have hMS : M ∉ S := fun h => lt_irrefl _ (hM M h)
    rw [encS_insert d M S hM, Finset.card_insert_of_notMem hMS, pow_succ]
    have h1 := IH (fun v hv => ha v (Finset.mem_insert_of_mem hv))
    have h2 := ha M (Finset.mem_insert_self M S)
    have h3 : (a M + 1) * d ^ S.card ≤ d ^ S.card * d := by
      rw [mul_comm (d ^ S.card)]; exact Nat.mul_le_mul_right _ h2
    nlinarith

lemma encS_inj (S : Finset (Fin n)) (a b : Fin n → ℕ) (ha : ∀ v ∈ S, a v < d)
    (hb : ∀ v ∈ S, b v < d) (h : encS d S a = encS d S b) : ∀ v ∈ S, a v = b v := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert M S hM IH =>
    rw [encS_insert d M S hM, encS_insert d M S hM] at h
    have ha' := fun v hv => ha v (Finset.mem_insert_of_mem hv)
    have hb' := fun v hv => hb v (Finset.mem_insert_of_mem hv)
    have l1 := encS_lt d S a ha'
    have l2 := encS_lt d S b hb'
    have hD : 0 < d ^ S.card := by omega
    have e1 : (encS d S a + a M * d ^ S.card) / d ^ S.card = a M := by
      rw [Nat.add_mul_div_right _ _ hD, Nat.div_eq_of_lt l1, zero_add]
    have e2 : (encS d S b + b M * d ^ S.card) / d ^ S.card = b M := by
      rw [Nat.add_mul_div_right _ _ hD, Nat.div_eq_of_lt l2, zero_add]
    have hM' : a M = b M := by rw [← e1, ← e2, h]
    have hS : encS d S a = encS d S b := by rw [hM'] at h; omega
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact hM'
    · exact IH ha' hb' hS v hv
end enc


section tor
variable {α : Type*} [DecidableEq α] (core : α → Prop)

lemma suppress_fst {A B : Finset α × (α → α → ℕ)} (h : SuppressStep core A B) :
    ∃ z ∈ A.1, ¬ core z ∧ B.1 = A.1.erase z := by
  obtain ⟨z, hz, hc, h⟩ := h
  refine ⟨z, hz, hc, ?_⟩
  rcases h with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, a, _, b, _, _, _, _, rfl⟩ <;> rfl

lemma suppress_terminal : ∀ (k : ℕ) (A : Finset α × (α → α → ℕ)), A.1.card = k →
    ∃ B, Relation.ReflTransGen (SuppressStep core) A B ∧ ¬ ∃ B', SuppressStep core B B' := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k IH =>
  intro A hA
  by_cases h : ∃ B', SuppressStep core A B'
  · obtain ⟨B', hB'⟩ := h
    obtain ⟨z, hz, _, h1⟩ := suppress_fst core hB'
    have hlt : B'.1.card < k := by
      rw [h1, Finset.card_erase_of_mem hz]; have := Finset.card_pos.2 ⟨z, hz⟩; omega
    obtain ⟨B, hB, ht⟩ := IH _ hlt B' rfl
    exact ⟨B, Relation.ReflTransGen.head hB' hB, ht⟩
  · exact ⟨A, Relation.ReflTransGen.refl, h⟩

lemma suppress_keep_core {A B : Finset α × (α → α → ℕ)}
    (h : Relation.ReflTransGen (SuppressStep core) A B) :
    ∀ x ∈ A.1, core x → x ∈ B.1 := by
  induction h with
  | refl => exact fun x hx _ => hx
  | tail _ hstep IH =>
    intro x hx hcx
    obtain ⟨z, _, hcz, h1⟩ := suppress_fst core hstep
    rw [h1]
    exact Finset.mem_erase.2 ⟨fun hxz => hcz (hxz ▸ hcx), IH x hx hcx⟩
end tor

lemma card_bag_le_tor {n : ℕ} (G : SimpleGraph (Fin n)) (D : TreeCutDecomp n) (t : Fin D.N) :
    (D.X t).card ≤ tor G D t := by
  classical
  unfold tor
  obtain ⟨B, hB, ht⟩ := suppress_terminal (fun a : Fin n ⊕ Fin D.N => a.isLeft = true) _
    ((D.X t).disjSum (Finset.univ.filter fun u => D.T.Adj t u), torsoMult G D t) rfl
  have hne : {c | ∃ B : Finset (Fin n ⊕ Fin D.N) × (Fin n ⊕ Fin D.N → Fin n ⊕ Fin D.N → ℕ),
      Relation.ReflTransGen (SuppressStep fun a => a.isLeft = true)
        ((D.X t).disjSum (Finset.univ.filter fun u => D.T.Adj t u), torsoMult G D t) B ∧
      (¬ ∃ B', SuppressStep (fun a => a.isLeft = true) B B') ∧ B.1.card = c}.Nonempty :=
    ⟨_, B, hB, ht, rfl⟩
  obtain ⟨B0, hB0, -, hc⟩ := Nat.sInf_mem hne
  rw [← hc]
  have hsub : (D.X t).map Function.Embedding.inl ⊆ B0.1 := by
    intro x hx
    rw [Finset.mem_map] at hx
    obtain ⟨v, hv, rfl⟩ := hx
    exact suppress_keep_core _ hB0 _ (Finset.inl_mem_disjSum.2 hv) rfl
  have := Finset.card_le_card hsub
  rwa [Finset.card_map] at this

lemma card_bag_le_width {n : ℕ} (G : SimpleGraph (Fin n)) (D : TreeCutDecomp n) (t : Fin D.N) :
    (D.X t).card ≤ tcWidth G D := by
  refine (card_bag_le_tor G D t).trans ?_
  unfold tcWidth
  exact le_trans (le_max_right _ _) (Finset.le_sup (f := fun t => max (adh G D t) (tor G D t))
    (Finset.mem_univ t))


lemma mem_treeSide {N : ℕ} (T : SimpleGraph (Fin N)) (t t' s : Fin N) :
    s ∈ treeSide T t t' ↔ T.dist s t = T.dist s t' + 1 := by
  classical
  unfold treeSide
  rw [Finset.mem_filter, dist_comm' s t, dist_comm' s t']
  simp

lemma cut_compl {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    cut G (Finset.univ \ S) = cut G S := by
  classical
  ext e
  unfold cut
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, not_not]
  constructor
  · rintro ⟨u, hu, v, hv, he⟩
    exact ⟨v, hv, u, hu, by rw [he, Sym2.eq_swap]⟩
  · rintro ⟨u, hu, v, hv, he⟩
    exact ⟨v, hv, u, hu, by rw [he, Sym2.eq_swap]⟩

lemma biUnion_compl {n N : ℕ} (X : Fin N → Finset (Fin n))
    (hdisj : ∀ s t, s ≠ t → Disjoint (X s) (X t)) (hcov : ∀ v, ∃ t, v ∈ X t) (A : Finset (Fin N)) :
    (Finset.univ \ A).biUnion X = Finset.univ \ A.biUnion X := by
  classical
  ext v
  simp only [Finset.mem_biUnion, Finset.mem_sdiff, Finset.mem_univ, true_and, not_exists, not_and]
  constructor
  · rintro ⟨t, htA, hv⟩ s hs hvs
    have : s = t := by
      by_contra hne
      exact Finset.disjoint_left.1 (hdisj s t hne) hvs hv
    exact htA (this ▸ hs)
  · intro h
    obtain ⟨t, ht⟩ := hcov v
    exact ⟨t, fun htA => h t htA ht, ht⟩

lemma cut_side_le_width {n : ℕ} (G : SimpleGraph (Fin n)) (D : TreeCutDecomp n) {s s' : Fin D.N}
    (h : D.T.Adj s s') :
    (cut G ((treeSide D.T s s').biUnion D.X)).card ≤ tcWidth G D := by
  classical
  have hT := D.isTree
  set r := D.root
  have wid : ∀ c, adh G D c ≤ tcWidth G D := fun c => by
    unfold tcWidth
    exact le_trans (le_max_left _ _) (Finset.le_sup (f := fun t => max (adh G D t) (tor G D t))
      (Finset.mem_univ c))
  -- side of `c` across edge `{p,c}` with root on `p`-side equals adh-subtree of `c`
  have key : ∀ p c, D.T.Adj p c → D.T.dist r c = D.T.dist r p + 1 →
      (cut G ((treeSide D.T p c).biUnion D.X)).card ≤ tcWidth G D := by
    intro p c hpc hr
    have hcr : c ≠ r := by
      intro hc
      rw [hc] at hr
      have := (dist_zero_iff hT).2 (rfl : r = r)
      omega
    have hset : treeSide D.T p c = Finset.univ.filter fun u =>
        D.T.dist D.root u = D.T.dist D.root c + D.T.dist c u := by
      ext u
      rw [mem_treeSide, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and]
      exact subtree_char hT hpc hr u
    have := wid c
    unfold adh at this
    rw [if_neg hcr] at this
    rw [hset]
    convert this using 4
  rcases adj_dist hT h r with h1 | h1
  · -- `s` is farther from the root
    have hc := key s' s h.symm h1
    have hside : treeSide D.T s s' = Finset.univ \ treeSide D.T s' s := by
      ext u
      rw [Finset.mem_sdiff, mem_treeSide, mem_treeSide]
      simp only [Finset.mem_univ, true_and]
      rcases adj_dist hT h u with h2 | h2 <;> omega
    rw [hside, biUnion_compl D.X D.bags_disjoint D.bags_cover, cut_compl]
    exact hc
  · exact key s s' h h1

end AgnosticTNS.R614

namespace AgnosticTNS.R613
open SimpleGraph AgnosticTNS.Supplement AgnosticTNS.R614

section up
variable {n : ℕ} (D : TreeCutDecomp n) (r : Fin D.N)

noncomputable def tp (u : Fin D.N) : Fin D.N :=
  if h : u = r then r else Classical.choose (exists_adj_pred D.isTree h)

lemma tp_adj {u : Fin D.N} (h : u ≠ r) : D.T.Adj u (tp D r u) := by
  unfold tp; rw [dif_neg h]; exact (Classical.choose_spec (exists_adj_pred D.isTree h)).1

lemma tp_dist {u : Fin D.N} (h : u ≠ r) : D.T.dist (tp D r u) r + 1 = D.T.dist u r := by
  unfold tp; rw [dif_neg h]; exact (Classical.choose_spec (exists_adj_pred D.isTree h)).2

noncomputable def up (u : Fin D.N) : Fin D.N :=
  if h : (D.X u).Nonempty ∨ u = r then u else up (tp D r u)
termination_by D.T.dist u r
decreasing_by
  have := tp_dist D r (not_or.1 h).2
  omega

lemma up_stop {u : Fin D.N} (h : (D.X u).Nonempty ∨ u = r) : up D r u = u := by
  rw [up, dif_pos h]

lemma up_step {u : Fin D.N} (h : ¬ ((D.X u).Nonempty ∨ u = r)) : up D r u = up D r (tp D r u) := by
  rw [up, dif_neg h]

lemma up_ind (P : Fin D.N → Prop)
    (H : ∀ u, (¬ ((D.X u).Nonempty ∨ u = r) → P (tp D r u)) → P u) : ∀ u, P u := by
  have : ∀ k u, D.T.dist u r = k → P u := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k IH =>
    intro u hk
    apply H
    intro hs
    have := tp_dist D r (not_or.1 hs).2
    exact IH _ (by omega) _ rfl
  exact fun u => this _ u rfl

lemma up_nonempty (hr : (D.X r).Nonempty) : ∀ u, (D.X (up D r u)).Nonempty := by
  apply up_ind D r
  intro u IH
  by_cases hs : (D.X u).Nonempty ∨ u = r
  · rw [up_stop D r hs]
    rcases hs with h | h
    · exact h
    · rw [h]; exact hr
  · rw [up_step D r hs]; exact IH hs

lemma up_dist : ∀ u, D.T.dist (up D r u) r ≤ D.T.dist u r := by
  apply up_ind D r
  intro u IH
  by_cases hs : (D.X u).Nonempty ∨ u = r
  · rw [up_stop D r hs]
  · rw [up_step D r hs]
    have := tp_dist D r (not_or.1 hs).2
    have := IH hs
    omega

def tau (C u : Fin D.N) : Prop := D.T.dist u (tp D r C) = D.T.dist u C + 1

lemma cross {C : Fin D.N} (hC : C ≠ r) {a b : Fin D.N} (hab : D.T.Adj a b) (ha : tau D r C a)
    (hb : ¬ tau D r C b) : a = C ∧ b = tp D r C := by
  have hpc := (tp_adj D r hC).symm
  refine cross_edge D.isTree hpc ha ?_ hab
  rcases adj_dist D.isTree hpc b with h | h
  · exact absurd h hb
  · exact h

lemma no_flip {C u : Fin D.N} (hC : C ≠ r) (hu : u ≠ r) : ¬ (tp D r u = C ∧ u = tp D r C) := by
  rintro ⟨h1, h2⟩
  have a := tp_dist D r hu
  have b := tp_dist D r hC
  rw [h1] at a
  rw [h2] at a
  omega

lemma up_tau {C : Fin D.N} (hCne : (D.X C).Nonempty) (hC : C ≠ r) :
    ∀ u, tau D r C u → tau D r C (up D r u) := by
  apply up_ind D r
  intro u IH hτ
  by_cases hs : (D.X u).Nonempty ∨ u = r
  · rw [up_stop D r hs]; exact hτ
  · rw [up_step D r hs]
    have hu : u ≠ r := (not_or.1 hs).2
    have huC : u ≠ C := fun h => hs (Or.inl (h ▸ hCne))
    apply IH hs
    by_contra hn
    exact huC (cross D r hC (tp_adj D r hu) hτ hn).1

lemma up_ntau {C : Fin D.N} (hC : C ≠ r) :
    ∀ u, ¬ tau D r C u → ¬ tau D r C (up D r u) := by
  apply up_ind D r
  intro u IH hτ
  by_cases hs : (D.X u).Nonempty ∨ u = r
  · rw [up_stop D r hs]; exact hτ
  · rw [up_step D r hs]
    have hu : u ≠ r := (not_or.1 hs).2
    apply IH hs
    intro ht
    exact no_flip D r hC hu (cross D r hC (tp_adj D r hu).symm ht hτ)

noncomputable def par (u : Fin D.N) : Fin D.N := up D r (tp D r u)

lemma par_dist {u : Fin D.N} (hu : u ≠ r) : D.T.dist (par D r u) r < D.T.dist u r := by
  have := up_dist D r (tp D r u)
  have := tp_dist D r hu
  unfold par; omega

lemma par_tau {C x : Fin D.N} (hCne : (D.X C).Nonempty) (hC : C ≠ r) (hx : x ≠ r) (hxC : x ≠ C) :
    tau D r C x ↔ tau D r C (par D r x) := by
  constructor
  · intro h
    apply up_tau D r hCne hC
    by_contra hn
    exact hxC (cross D r hC (tp_adj D r hx) h hn).1
  · intro h
    by_contra hn
    exact up_ntau D r hC (tp D r x)
      (fun ht => no_flip D r hC hx (cross D r hC (tp_adj D r hx).symm ht hn)) h

lemma par_ntau {C : Fin D.N} (hC : C ≠ r) : ¬ tau D r C (par D r C) := by
  apply up_ntau D r hC
  intro h
  unfold tau at h
  rw [(dist_zero_iff D.isTree).2 rfl, dist_one (tp_adj D r hC).symm] at h
  omega

end up

lemma mem_side_union' {n m : ℕ} {That : SimpleGraph (Fin m)} (Xhat : Fin m → Finset (Fin n))
    (b : Fin n → Fin m) (hb : ∀ v t, v ∈ Xhat t ↔ b v = t) (p q : Fin m) (u : Fin n) :
    u ∈ (treeSide That p q).biUnion Xhat ↔ That.dist (b u) p = That.dist (b u) q + 1 := by
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨t, ht, hu⟩
    rw [(hb u t).1 hu]
    exact (mem_treeSide That p q t).1 ht
  · intro h
    exact ⟨b u, (mem_treeSide That p q (b u)).2 h, (hb u _).2 rfl⟩

lemma const_of_adj {m : ℕ} {H : SimpleGraph (Fin m)} (P : Fin m → Prop)
    (hP : ∀ x y, H.Adj x y → (P x ↔ P y)) {x y : Fin m} (p : H.Walk x y) : P x ↔ P y := by
  induction p with
  | nil => exact Iff.rfl
  | cons h _ IH => exact (hP _ _ h).trans IH

theorem main (n k : ℕ) (G : SimpleGraph (Fin n)) (D : TreeCutDecomp n) (hn : 1 ≤ n)
    (hw : tcWidth G D ≤ k) :
    ∃ (m : ℕ) (That : SimpleGraph (Fin m)) (Xhat : Fin m → Finset (Fin n)),
      IsEmptyBagRemoval D That Xhat ∧ (∀ t, (Xhat t).card ≤ k) ∧
      ∀ t t', That.Adj t t' → (cut G ((treeSide That t t').biUnion Xhat)).card ≤ k := by
  classical
  have hT := D.isTree
  -- D-bag of a vertex
  choose bD hbD using D.bags_cover
  have hbDi : ∀ v u, v ∈ D.X u ↔ bD v = u := by
    intro v u
    constructor
    · intro h; by_contra hne; exact Finset.disjoint_left.1 (D.bags_disjoint _ _ hne) (hbD v) h
    · rintro rfl; exact hbD v
  set r : Fin D.N := bD ⟨0, hn⟩ with hrdef
  have hr : (D.X r).Nonempty := ⟨_, hbD _⟩
  set S : Finset (Fin D.N) := Finset.univ.filter fun u => (D.X u).Nonempty with hS
  have memS : ∀ u, u ∈ S ↔ (D.X u).Nonempty := by intro u; simp [hS]
  set m := S.card with hm
  let e : Fin m ≃ S := S.equivFin.symm
  let ι : Fin m → Fin D.N := fun t => (e t).1
  have hιS : ∀ t, ι t ∈ S := fun t => (e t).2
  have hιinj : Function.Injective ι := fun a b h => e.injective (Subtype.ext h)
  have hιsurj : ∀ u ∈ S, ∃ t, ι t = u := fun u hu => ⟨e.symm ⟨u, hu⟩, by simp [ι]⟩
  obtain ⟨ρ, hρ⟩ := hιsurj r ((memS r).2 hr)
  have hparS : ∀ u, par D r u ∈ S := fun u => (memS _).2 (up_nonempty D r hr _)
  let P : Fin m → Fin m := fun t => e.symm ⟨par D r (ι t), hparS _⟩
  have hιP : ∀ t, ι (P t) = par D r (ι t) := by intro t; simp [P, ι]
  have hne_ρ : ∀ t, t ≠ ρ ↔ ι t ≠ r := by
    intro t; constructor
    · intro h h'; exact h (hιinj (h'.trans hρ.symm))
    · rintro h rfl; exact h hρ
  have hPd : ∀ t, t ≠ ρ → D.T.dist (ι (P t)) r < D.T.dist (ι t) r := by
    intro t ht; rw [hιP]; exact par_dist D r ((hne_ρ t).1 ht)
  let That : SimpleGraph (Fin m) := SimpleGraph.fromRel fun t t' => t ≠ ρ ∧ P t = t'
  have hadj : ∀ t t', That.Adj t t' ↔ (t ≠ ρ ∧ P t = t') ∨ (t' ≠ ρ ∧ P t' = t) := by
    intro t t'
    simp only [That, SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨_, h⟩; exact h
    · intro h
      refine ⟨?_, h⟩
      rintro rfl
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have := hPd t h1; rw [h2] at this; omega
      · have := hPd t h1; rw [h2] at this; omega
  have hadjP : ∀ t, t ≠ ρ → That.Adj t (P t) := fun t ht => (hadj _ _).2 (Or.inl ⟨ht, rfl⟩)
  -- connectedness
  have hreach : ∀ t, That.Reachable ρ t := by
    have : ∀ j t, D.T.dist (ι t) r = j → That.Reachable ρ t := by
      intro j
      induction j using Nat.strong_induction_on with
      | _ j IH =>
      intro t hj
      by_cases ht : t = ρ
      · exact ht ▸ SimpleGraph.Reachable.refl _
      · exact (IH _ (by rw [← hj]; exact hPd t ht) (P t) rfl).trans (hadjP t ht).reachable.symm
    exact fun t => this _ t rfl
  have hconn : That.Connected :=
    (SimpleGraph.connected_iff_exists_forall_reachable That).2 ⟨ρ, hreach⟩
  -- edge count
  have hcard : Nat.card That.edgeSet + 1 = Nat.card (Fin m) := by
    let F : {t : Fin m // t ≠ ρ} → That.edgeSet := fun t =>
      ⟨s(t.1, P t.1), (SimpleGraph.mem_edgeSet _).2 (hadjP t.1 t.2)⟩
    have hF : Function.Bijective F := by
      constructor
      · rintro ⟨a, ha⟩ ⟨b, hb⟩ h
        have h' : s(a, P a) = s(b, P b) := congrArg Subtype.val h
        rcases Sym2.eq_iff.1 h' with ⟨h1, _⟩ | ⟨h1, h2⟩
        · exact Subtype.ext h1
        · exfalso
          have x1 := hPd a ha
          have x2 := hPd b hb
          rw [h2] at x1; rw [← h1] at x2; omega
      · rintro ⟨z, hz⟩
        induction z using Sym2.ind with
        | _ x y =>
        rcases (hadj x y).1 ((SimpleGraph.mem_edgeSet _).1 hz) with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨⟨x, h1⟩, Subtype.ext (by simp only [F]; rw [h2])⟩
        · exact ⟨⟨y, h1⟩, Subtype.ext (by simp only [F]; rw [h2, Sym2.eq_swap])⟩
    rw [← Nat.card_congr (Equiv.ofBijective F hF), Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_subtype, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ]
    have : 0 < Fintype.card (Fin m) := Fintype.card_pos_iff.2 ⟨ρ⟩
    omega
  have hTree : That.IsTree := SimpleGraph.isTree_iff_connected_and_card.2 ⟨hconn, hcard⟩
  -- bags
  let Xhat : Fin m → Finset (Fin n) := fun t => D.X (ι t)
  have hXne : ∀ t, (Xhat t).Nonempty := fun t => (memS _).1 (hιS t)
  let b : Fin n → Fin m := fun v => e.symm ⟨bD v, (memS _).2 ⟨v, hbD v⟩⟩
  have hιb : ∀ v, ι (b v) = bD v := by intro v; simp [b, ι]
  have hb : ∀ v t, v ∈ Xhat t ↔ b v = t := by
    intro v t
    simp only [Xhat]
    rw [hbDi]
    constructor
    · intro h; apply hιinj; rw [hιb, h]
    · intro h; rw [← h, hιb]
  have hcov : ∀ v, ∃ t, v ∈ Xhat t := fun v => ⟨b v, (hb v _).2 rfl⟩
  have hdisj : ∀ s t, s ≠ t → Disjoint (Xhat s) (Xhat t) :=
    fun s t h => D.bags_disjoint _ _ (fun h' => h (hιinj h'))
  -- sides
  have side : ∀ c, c ≠ ρ → ∀ s : Fin m,
      (That.dist s (P c) = That.dist s c + 1 ↔ tau D r (ι c) (ι s)) := by
    intro c hc s
    have hC : ι c ≠ r := (hne_ρ c).1 hc
    have hCne : (D.X (ι c)).Nonempty := hXne c
    let Q : Fin m → Prop := fun s => (That.dist s (P c) = That.dist s c + 1 ↔ tau D r (ι c) (ι s))
    have hQc : Q c := by
      show _ ↔ _
      constructor
      · intro _
        unfold tau
        rw [(dist_zero_iff D.isTree).2 rfl, dist_one (tp_adj D r hC)]
      · intro _
        rw [(dist_zero_iff hTree).2 rfl, dist_one (hadjP c hc)]
    have hcP : P c ≠ c := fun h => by have := hPd c hc; rw [h] at this; omega
    have hσc : That.dist c (P c) = That.dist c c + 1 := by
      rw [(dist_zero_iff hTree).2 rfl, dist_one (hadjP c hc)]
    have hσP : ¬ That.dist (P c) (P c) = That.dist (P c) c + 1 := by
      rw [(dist_zero_iff hTree).2 rfl, dist_one (hadjP c hc).symm]; omega
    -- σ is invariant across edges other than {c, P c}
    have σinv : ∀ x y, That.Adj x y → ¬ (x = c ∧ y = P c) → ¬ (x = P c ∧ y = c) →
        (That.dist x (P c) = That.dist x c + 1 ↔ That.dist y (P c) = That.dist y c + 1) := by
      intro x y hxy h1 h2
      have hpc : That.Adj (P c) c := (hadjP c hc).symm
      constructor
      · intro hx
        by_contra hy
        have hy' : That.dist y c = That.dist y (P c) + 1 := by
          rcases adj_dist hTree hpc y with h | h
          · exact absurd h hy
          · exact h
        exact h1 (cross_edge hTree hpc hx hy' hxy)
      · intro hy
        by_contra hx
        have hx' : That.dist x c = That.dist x (P c) + 1 := by
          rcases adj_dist hTree hpc x with h | h
          · exact absurd h hx
          · exact h
        exact h2 ((cross_edge hTree hpc hy hx' hxy.symm).symm)
    have hQ : ∀ x y, That.Adj x y → (Q x ↔ Q y) := by
      -- reduce to the case `P x = y`
      have key : ∀ x, x ≠ ρ → (Q x ↔ Q (P x)) := by
        intro x hx
        by_cases hxc : x = c
        · rw [hxc]
          refine iff_of_true hQc ?_
          show _ ↔ _
          refine iff_of_false hσP ?_
          rw [hιP]; exact par_ntau D r hC
        · have hxC : ι x ≠ ι c := fun h => hxc (hιinj h)
          have hτ := par_tau D r hCne hC ((hne_ρ x).1 hx) hxC
          rw [← hιP] at hτ
          have hσ : That.dist x (P c) = That.dist x c + 1 ↔
              That.dist (P x) (P c) = That.dist (P x) c + 1 := by
            refine σinv x (P x) (hadjP x hx) (fun h => hxc h.1) ?_
            rintro ⟨h1, h2⟩
            have a1 := hPd x hx
            have a2 := hPd c hc
            rw [h2] at a1; rw [← h1] at a2; omega
          show (_ ↔ _) ↔ (_ ↔ _)
          rw [hσ, hτ]
      intro x y hxy
      rcases (hadj x y).1 hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← h2]; exact key x h1
      · rw [← h2]; exact (key y h1).symm
    obtain ⟨p⟩ := hconn.preconnected c s
    exact (const_of_adj Q hQ p).1 hQc
  -- clause 6
  have cl6 : ∀ t t', That.Adj t t' → ∃ s s', D.T.Adj s s' ∧
      (treeSide That t t').biUnion Xhat = (treeSide D.T s s').biUnion D.X := by
    intro t t' htt
    rcases (hadj t t').1 htt with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · -- t = c, t' = P c : the `P c`-side
      have hC : ι t ≠ r := (hne_ρ t).1 h1
      refine ⟨ι t, tp D r (ι t), tp_adj D r hC, ?_⟩
      ext v
      rw [mem_side_union' Xhat b hb, mem_side_union' D.X bD hbDi, ← h2, ← hιb]
      have hs := side t h1 (b v)
      unfold tau at hs
      have e1 := adj_dist hTree (hadjP t h1) (b v)
      have e2 := adj_dist D.isTree (tp_adj D r hC) (ι (b v))
      constructor
      · intro h; rcases e2 with e2 | e2
        · exact e2
        · exfalso; have := hs.2 e2; omega
      · intro h; rcases e1 with e1 | e1
        · exact e1
        · exfalso; have := hs.1 e1; omega
    · -- t = P c, t' = c : the `c`-side
      have hC : ι t' ≠ r := (hne_ρ t').1 h1
      refine ⟨tp D r (ι t'), ι t', (tp_adj D r hC).symm, ?_⟩
      ext v
      rw [mem_side_union' Xhat b hb, mem_side_union' D.X bD hbDi, ← h2, ← hιb]
      exact side t' h1 (b v)
  have hR : IsEmptyBagRemoval D That Xhat :=
    ⟨hTree, hXne, hdisj, hcov, fun t => ⟨ι t, rfl⟩, cl6⟩
  refine ⟨m, That, Xhat, hR, fun t => (card_bag_le_width G D (ι t)).trans hw, ?_⟩
  intro t t' htt
  obtain ⟨s, s', hss, heq⟩ := cl6 t t' htt
  rw [heq]
  exact (cut_side_le_width G D hss).trans hw

end AgnosticTNS.R613

open AgnosticTNS AgnosticTNS.Supplement

theorem solution (n k : ℕ) (G : SimpleGraph (Fin n)) (D : TreeCutDecomp n) (hn : 1 ≤ n)
    (hw : tcWidth G D ≤ k) :
    ∃ (m : ℕ) (That : SimpleGraph (Fin m)) (Xhat : Fin m → Finset (Fin n)),
      IsEmptyBagRemoval D That Xhat ∧ (∀ t, (Xhat t).card ≤ k) ∧
      ∀ t t', That.Adj t t' → (cut G ((treeSide That t t').biUnion Xhat)).card ≤ k :=
  AgnosticTNS.R613.main n k G D hn hw
