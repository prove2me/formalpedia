-- Prove2me | solution 1 for AgnosticTNS.Supplement.theorem_6_14
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:35:14.390797+00:00
-- url     : https://prove2.me/submissions/f5bdbbc9-d3f1-420c-98b3-cd351f938bf8

import Mathlib
import Definitions.hex_4c.hex_9b.Def_AgnosticTNS_Supplement_tcw
import Definitions.hex_45.hex_df.Def_AgnosticTNS_Supplement_IsEmptyBagRemoval
import Definitions.hex_92.hex_85.Def_AgnosticTNS_Supplement_wTree
import Definitions.hex_a1.hex_50.Def_AgnosticTNS_Supplement_groupState
import Definitions.hex_97.hex_de.Def_AgnosticTNS_TNSchi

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

/-- Crossing edge between the two sides of a tree edge `{p, c}` is the edge itself. -/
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

/-- Distance across a tree edge `{p, c}`: `x` on the `c`-side, `y` on the `p`-side. -/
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

/-- Neighbour sides at a node are disjoint. -/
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

/-- The `c`-side of the edge `{p, c}` is the subtree below `c` when the root is on the `p`-side. -/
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

namespace AgnosticTNS.R614
open SimpleGraph AgnosticTNS.Supplement


noncomputable def Cf {n m : ℕ} (G : SimpleGraph (Fin n)) {That : SimpleGraph (Fin m)}
    (Xhat : Fin m → Finset (Fin n)) (f : That.edgeSet) : Finset G.edgeSet :=
  cut G ((treeSide That f.1.out.1 f.1.out.2).biUnion Xhat)

noncomputable def decT {n m : ℕ} (G : SimpleGraph (Fin n)) (w : G.edgeSet → ℕ)
    {That : SimpleGraph (Fin m)} (Xhat : Fin m → Finset (Fin n)) (f : That.edgeSet) :
    Fin (wTree G w That Xhat f) ≃ ((e : ↥(Cf G Xhat f)) → Fin (w e.1)) :=
  (Fintype.equivFinOfCardEq (by
    simp only [Fintype.card_pi, Fintype.card_fin]
    exact Finset.prod_coe_sort (Cf G Xhat f) w)).symm

noncomputable def rd {n m : ℕ} (G : SimpleGraph (Fin n)) (w : G.edgeSet → ℕ)
    {That : SimpleGraph (Fin m)} (Xhat : Fin m → Finset (Fin n)) (j0 : (e : G.edgeSet) → Fin (w e))
    (f : That.edgeSet) (a : Fin (wTree G w That Xhat f)) (e : G.edgeSet) : Fin (w e) :=
  if h : e ∈ Cf G Xhat f then decT G w Xhat f a ⟨e, h⟩ else j0 e

lemma rd_symm {n m : ℕ} (G : SimpleGraph (Fin n)) (w : G.edgeSet → ℕ)
    {That : SimpleGraph (Fin m)} (Xhat : Fin m → Finset (Fin n)) (j0 : (e : G.edgeSet) → Fin (w e))
    (f : That.edgeSet) (j : (e : G.edgeSet) → Fin (w e)) (e : G.edgeSet) (h : e ∈ Cf G Xhat f) :
    rd G w Xhat j0 f ((decT G w Xhat f).symm (fun e' => j e'.1)) e = j e := by
  unfold rd
  rw [dif_pos h, Equiv.apply_symm_apply]

lemma eq_symm_of_rd {n m : ℕ} (G : SimpleGraph (Fin n)) (w : G.edgeSet → ℕ)
    {That : SimpleGraph (Fin m)} (Xhat : Fin m → Finset (Fin n)) (j0 : (e : G.edgeSet) → Fin (w e))
    (f : That.edgeSet) (a : Fin (wTree G w That Xhat f)) (j : (e : G.edgeSet) → Fin (w e))
    (H : ∀ e ∈ Cf G Xhat f, rd G w Xhat j0 f a e = j e) :
    a = (decT G w Xhat f).symm (fun e => j e.1) := by
  apply (decT G w Xhat f).injective
  rw [Equiv.apply_symm_apply]
  funext ⟨e, h⟩
  have := H e h
  unfold rd at this
  rwa [dif_pos h] at this

def Cr {n m : ℕ} {G : SimpleGraph (Fin n)} (That : SimpleGraph (Fin m)) (b : Fin n → Fin m)
    (p q : Fin m) (e : G.edgeSet) : Prop :=
  ∃ u v, e.1 = s(u, v) ∧ That.dist (b u) p = That.dist (b u) q + 1 ∧
    That.dist (b v) q = That.dist (b v) p + 1

lemma Cr_swap {n m : ℕ} {G : SimpleGraph (Fin n)} (That : SimpleGraph (Fin m)) (b : Fin n → Fin m)
    (p q : Fin m) (e : G.edgeSet) : Cr That b p q e ↔ Cr That b q p e := by
  constructor
  · rintro ⟨u, v, he, hu, hv⟩; exact ⟨v, u, by rw [he, Sym2.eq_swap], hv, hu⟩
  · rintro ⟨u, v, he, hu, hv⟩; exact ⟨v, u, by rw [he, Sym2.eq_swap], hv, hu⟩

lemma out_eq' {α : Type*} (z : Sym2 α) : s(z.out.1, z.out.2) = z := Quot.out_eq z

lemma out_adj {m : ℕ} {That : SimpleGraph (Fin m)} (f : That.edgeSet) :
    That.Adj f.1.out.1 f.1.out.2 := by
  have h := f.2
  rw [← out_eq' f.1] at h
  exact (SimpleGraph.mem_edgeSet _).1 h

lemma mem_side_union {n m : ℕ} {That : SimpleGraph (Fin m)} (Xhat : Fin m → Finset (Fin n))
    (b : Fin n → Fin m) (hb : ∀ v t, v ∈ Xhat t ↔ b v = t) (p q : Fin m) (u : Fin n) :
    u ∈ (treeSide That p q).biUnion Xhat ↔ That.dist (b u) p = That.dist (b u) q + 1 := by
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨t, ht, hu⟩
    rw [(hb u t).1 hu]
    exact (mem_treeSide That p q t).1 ht
  · intro h
    exact ⟨b u, (mem_treeSide That p q (b u)).2 h, (hb u _).2 rfl⟩

lemma mem_cut_iff {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (e : G.edgeSet) :
    e ∈ cut G S ↔ ∃ u v, e.1 = s(u, v) ∧ u ∈ S ∧ v ∉ S := by
  classical
  unfold cut
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨u, hu, v, hv, he⟩; exact ⟨u, v, he, hu, hv⟩
  · rintro ⟨u, v, he, hu, hv⟩; exact ⟨u, hu, v, hv, he⟩

lemma mem_cut_side {n m : ℕ} {G : SimpleGraph (Fin n)} {That : SimpleGraph (Fin m)}
    (Xhat : Fin m → Finset (Fin n)) (hT : That.IsTree) (b : Fin n → Fin m)
    (hb : ∀ v t, v ∈ Xhat t ↔ b v = t) {p q : Fin m} (hpq : That.Adj p q) (e : G.edgeSet) :
    e ∈ cut G ((treeSide That p q).biUnion Xhat) ↔ Cr That b p q e := by
  rw [mem_cut_iff]
  unfold Cr
  simp only [mem_side_union Xhat b hb]
  constructor
  · rintro ⟨u, v, he, hu, hv⟩
    refine ⟨u, v, he, hu, ?_⟩
    rcases adj_dist hT hpq (b v) with h | h
    · exact absurd h hv
    · exact h
  · rintro ⟨u, v, he, hu, hv⟩
    exact ⟨u, v, he, hu, by omega⟩

lemma memCf {n m : ℕ} {G : SimpleGraph (Fin n)} {That : SimpleGraph (Fin m)}
    (Xhat : Fin m → Finset (Fin n)) (hT : That.IsTree) (b : Fin n → Fin m)
    (hb : ∀ v t, v ∈ Xhat t ↔ b v = t) (f : That.edgeSet) {p q : Fin m} (hf : f.1 = s(p, q))
    (e : G.edgeSet) : e ∈ Cf G Xhat f ↔ Cr That b p q e := by
  unfold Cf
  rw [mem_cut_side Xhat hT b hb (out_adj f)]
  have h := (out_eq' f.1).trans hf
  rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, Cr_swap]

def incG {n m : ℕ} {G : SimpleGraph (Fin n)} (Xhat : Fin m → Finset (Fin n)) (t : Fin m)
    (e : G.edgeSet) : Prop :=
  ∃ v ∈ Xhat t, v ∈ e.1


theorem gc {n m : ℕ} (G : SimpleGraph (Fin n)) (w : G.edgeSet → ℕ) {That : SimpleGraph (Fin m)}
    (Xhat : Fin m → Finset (Fin n)) (hT : That.IsTree) (b : Fin n → Fin m)
    (hb : ∀ v t, v ∈ Xhat t ↔ b v = t) (j0 : (e : G.edgeSet) → Fin (w e))
    (J : (f : That.edgeSet) → Fin (wTree G w That Xhat f)) (Q2 : Fin m → (e : G.edgeSet) → Fin (w e))
    (hcons : ∀ t (f g : That.edgeSet), t ∈ f.1 → t ∈ g.1 → ∀ e, e ∈ Cf G Xhat f → e ∈ Cf G Xhat g →
      rd G w Xhat j0 f (J f) e = rd G w Xhat j0 g (J g) e)
    (hread : ∀ t (f : That.edgeSet), t ∈ f.1 → ∀ e, e ∈ Cf G Xhat f → incG Xhat t e →
      Q2 t e = rd G w Xhat j0 f (J f) e) :
    ∀ f e u, e ∈ Cf G Xhat f → u ∈ e.1 → rd G w Xhat j0 f (J f) e = Q2 (b u) e := by
  have main : ∀ k t (f : That.edgeSet), t ∈ f.1 → ∀ e u, e ∈ Cf G Xhat f → u ∈ e.1 →
      That.dist (b u) t = k → rd G w Xhat j0 f (J f) e = Q2 (b u) e := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k IH =>
    intro t f htf e u he hu hk
    by_cases htu : t = b u
    · subst htu
      exact (hread _ f htf e he ⟨u, (hb u _).2 rfl, hu⟩).symm
    · obtain ⟨t', htt', hd⟩ := side_exists hT (Ne.symm htu)
      have hlt : That.dist (b u) t' < k := by omega
      let g : That.edgeSet := ⟨s(t, t'), (SimpleGraph.mem_edgeSet _).2 htt'⟩
      by_cases hfg : f.1 = s(t, t')
      · exact IH _ hlt t' f (by rw [hfg]; exact Sym2.mem_mk_right t t') e u he hu rfl
      · have hf2 : f.1 = s(t, Sym2.Mem.other htf) := (Sym2.other_spec htf).symm
        have hadj : That.Adj t (Sym2.Mem.other htf) := by
          have h := f.2
          rw [hf2] at h
          exact (SimpleGraph.mem_edgeSet _).1 h
        have hne : Sym2.Mem.other htf ≠ t' := by
          intro h; apply hfg; rw [hf2, h]
        have heg : e ∈ Cf G Xhat g := by
          have he' := (memCf Xhat hT b hb f hf2 e).1 he
          obtain ⟨a, c, hac, ha, _⟩ := he'
          rw [memCf Xhat hT b hb g rfl, Cr_swap]
          have hua : u ≠ a := by
            rintro rfl; exact hne (side_unique hT hadj htt' ha hd)
          have huc : u = c := by
            rw [hac] at hu
            rcases Sym2.mem_iff.1 hu with h | h
            · exact absurd h hua
            · exact h
          refine ⟨a, c, hac, ?_, by rw [← huc]; exact hd⟩
          rcases adj_dist hT htt' (b a) with h | h
          · exact absurd (side_unique hT hadj htt' ha h) hne
          · exact h
        rw [hcons t f g htf (Sym2.mem_mk_left t t') e he heg]
        exact IH _ hlt t' g (Sym2.mem_mk_right t t') e u heg hu rfl
  intro f e u he hu
  exact main _ f.1.out.1 f (Sym2.out_fst_mem _) e u he hu rfl


def Ind {n m d : ℕ} (G : SimpleGraph (Fin n)) (w : G.edgeSet → ℕ) {That : SimpleGraph (Fin m)}
    (Xhat : Fin m → Finset (Fin n)) (k : ℕ) (x0 : Fin n → Fin d) (j0 : (e : G.edgeSet) → Fin (w e))
    (t : Fin m) (yt : Fin (d ^ k))
    (Jt : (f : That.incidenceSet t) → Fin (wTree G w That Xhat ⟨f.1, That.incidenceSet_subset t f.2⟩))
    (q : (Fin n → Fin d) × ((e : G.edgeSet) → Fin (w e))) : Prop :=
  ((yt : ℕ) = ∑ v ∈ Xhat t, (q.1 v : ℕ) * d ^ ((Xhat t).filter (· < v)).card) ∧
  (∀ v, v ∉ Xhat t → q.1 v = x0 v) ∧
  (∀ e, ¬ incG Xhat t e → q.2 e = j0 e) ∧
  (∀ (f1 f2 : That.incidenceSet t) (e : G.edgeSet),
    e ∈ Cf G Xhat ⟨f1.1, That.incidenceSet_subset t f1.2⟩ →
    e ∈ Cf G Xhat ⟨f2.1, That.incidenceSet_subset t f2.2⟩ →
    rd G w Xhat j0 _ (Jt f1) e = rd G w Xhat j0 _ (Jt f2) e) ∧
  (∀ (f1 : That.incidenceSet t) (e : G.edgeSet),
    e ∈ Cf G Xhat ⟨f1.1, That.incidenceSet_subset t f1.2⟩ → incG Xhat t e →
    q.2 e = rd G w Xhat j0 _ (Jt f1) e)

noncomputable def phi' {n m d : ℕ} (G : SimpleGraph (Fin n)) (w : G.edgeSet → ℕ)
    {That : SimpleGraph (Fin m)} (Xhat : Fin m → Finset (Fin n)) (k : ℕ) (x0 : Fin n → Fin d)
    (j0 : (e : G.edgeSet) → Fin (w e))
    (φ : (v : Fin n) → Fin d → ((e : G.incidenceSet v) →
      Fin (w ⟨e.1, G.incidenceSet_subset v e.2⟩)) → ℂ) :
    (t : Fin m) → Fin (d ^ k) →
      ((f : That.incidenceSet t) → Fin (wTree G w That Xhat ⟨f.1, That.incidenceSet_subset t f.2⟩)) → ℂ := by
  classical
  exact fun t yt Jt => ∑ q : (Fin n → Fin d) × ((e : G.edgeSet) → Fin (w e)),
    if Ind G w Xhat k x0 j0 t yt Jt q then
      ∏ v ∈ Xhat t, φ v (q.1 v) (fun e => q.2 ⟨e.1, G.incidenceSet_subset v e.2⟩) else 0

end AgnosticTNS.R614

namespace AgnosticTNS.R614
open SimpleGraph AgnosticTNS.Supplement

theorem regroup {n m d : ℕ} (G : SimpleGraph (Fin n)) (w : G.edgeSet → ℕ)
    {That : SimpleGraph (Fin m)} (Xhat : Fin m → Finset (Fin n)) (k : ℕ) (hT : That.IsTree)
    (b : Fin n → Fin m) (hb : ∀ v t, v ∈ Xhat t ↔ b v = t) (x0 : Fin n → Fin d)
    (j0 : (e : G.edgeSet) → Fin (w e))
    (φ : (v : Fin n) → Fin d → ((e : G.incidenceSet v) →
      Fin (w ⟨e.1, G.incidenceSet_subset v e.2⟩)) → ℂ) (y : Fin m → Fin (d ^ k)) :
    groupState d k Xhat (tnState G w φ) y =
      tnState That (wTree G w That Xhat) (phi' G w Xhat k x0 j0 φ) y := by
  classical
  have L : groupState d k Xhat (tnState G w φ) y =
      ∑ p ∈ Finset.univ.filter (fun p : (Fin n → Fin d) × ((e : G.edgeSet) → Fin (w e)) =>
        ∀ t, (y t : ℕ) = ∑ v ∈ Xhat t, (p.1 v : ℕ) * d ^ ((Xhat t).filter (· < v)).card),
        ∏ v, φ v (p.1 v) (fun e => p.2 ⟨e.1, G.incidenceSet_subset v e.2⟩) := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    unfold groupState tnState
    refine Finset.sum_congr rfl (fun x _ => ?_)
    by_cases hx : ∀ t, (y t : ℕ) = ∑ v ∈ Xhat t, (x v : ℕ) * d ^ ((Xhat t).filter (· < v)).card
    · rw [if_pos hx]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [if_pos hx]
    · rw [if_neg hx]
      symm
      apply Finset.sum_eq_zero
      intro j _
      rw [if_neg hx]
  have R : tnState That (wTree G w That Xhat) (phi' G w Xhat k x0 j0 φ) y =
      ∑ P ∈ Finset.univ.filter (fun P : ((f : That.edgeSet) → Fin (wTree G w That Xhat f)) ×
          (Fin m → (Fin n → Fin d) × ((e : G.edgeSet) → Fin (w e))) =>
        ∀ t, Ind G w Xhat k x0 j0 t (y t) (fun f => P.1 ⟨f.1, That.incidenceSet_subset t f.2⟩) (P.2 t)),
        ∏ t, ∏ v ∈ Xhat t, φ v ((P.2 t).1 v) (fun e => (P.2 t).2 ⟨e.1, G.incidenceSet_subset v e.2⟩) := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    unfold tnState phi'
    refine Finset.sum_congr rfl (fun J _ => ?_)
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl (fun Q _ => ?_)
    rw [Fintype.prod_ite_zero]
    by_cases hQ : ∀ t, Ind G w Xhat k x0 j0 t (y t)
        (fun f => J ⟨f.1, That.incidenceSet_subset t f.2⟩) (Q t)
    · rw [if_pos hQ, if_pos hQ]
    · rw [if_neg hQ, if_neg hQ]
  rw [L, R]
  refine Finset.sum_nbij'
    (fun p => ((fun f => (decT G w Xhat f).symm (fun e => p.2 e.1)),
      fun t => ((fun v => if v ∈ Xhat t then p.1 v else x0 v),
        fun e => if incG Xhat t e then p.2 e else j0 e)))
    (fun P => ((fun v => (P.2 (b v)).1 v), fun e => (P.2 (b e.1.out.1)).2 e))
    ?hi ?hj ?li ?ri ?h
  · intro p hp
    have hp' := (Finset.mem_filter.1 hp).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun t => ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · dsimp only
      rw [hp' t]
      refine Finset.sum_congr rfl (fun v hv => ?_)
      rw [if_pos hv]
    · intro v hv
      dsimp only
      rw [if_neg hv]
    · intro e he
      dsimp only
      rw [if_neg he]
    · intro f1 f2 e h1 h2
      dsimp only
      rw [rd_symm G w Xhat j0 _ p.2 e h1, rd_symm G w Xhat j0 _ p.2 e h2]
    · intro f1 e h1 hinc
      dsimp only
      rw [if_pos hinc, rd_symm G w Xhat j0 _ p.2 e h1]
  · intro P hP
    have hI := (Finset.mem_filter.1 hP).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun t => ?_⟩
    have h1 := (hI t).1
    dsimp only
    rw [h1]
    refine Finset.sum_congr rfl (fun v hv => ?_)
    rw [(hb v t).1 hv]
  · intro p _
    refine Prod.ext ?_ ?_
    · funext v
      dsimp only
      rw [if_pos ((hb v _).2 rfl)]
    · funext e
      dsimp only
      rw [if_pos ⟨e.1.out.1, (hb _ _).2 rfl, Sym2.out_fst_mem _⟩]
  · intro P hP
    have hI := (Finset.mem_filter.1 hP).2
    have hcons : ∀ t (f g : That.edgeSet), t ∈ f.1 → t ∈ g.1 → ∀ e, e ∈ Cf G Xhat f →
        e ∈ Cf G Xhat g → rd G w Xhat j0 f (P.1 f) e = rd G w Xhat j0 g (P.1 g) e :=
      fun t f g hf hg e h1 h2 => (hI t).2.2.2.1 ⟨f.1, f.2, hf⟩ ⟨g.1, g.2, hg⟩ e h1 h2
    have hread : ∀ t (f : That.edgeSet), t ∈ f.1 → ∀ e, e ∈ Cf G Xhat f → incG Xhat t e →
        (P.2 t).2 e = rd G w Xhat j0 f (P.1 f) e :=
      fun t f hf e h1 h2 => (hI t).2.2.2.2 ⟨f.1, f.2, hf⟩ e h1 h2
    have hgc := gc G w Xhat hT b hb j0 P.1 (fun t => (P.2 t).2) hcons hread
    refine Prod.ext ?_ ?_
    · funext f
      exact (eq_symm_of_rd G w Xhat j0 f (P.1 f) (fun e => (P.2 (b e.1.out.1)).2 e)
        (fun e he => hgc f e _ he (Sym2.out_fst_mem _))).symm
    · funext t
      refine Prod.ext ?_ ?_
      · funext v
        dsimp only
        split_ifs with hv
        · rw [(hb v t).1 hv]
        · exact ((hI t).2.1 v hv).symm
      · funext e
        dsimp only
        split_ifs with he
        · obtain ⟨v, hvX, hve⟩ := he
          by_cases hbt : b e.1.out.1 = t
          · rw [hbt]
          · obtain ⟨t', htt', hd⟩ := side_exists hT hbt
            let f : That.edgeSet := ⟨s(t, t'), (SimpleGraph.mem_edgeSet _).2 htt'⟩
            have hvo : v = e.1.out.2 := by
              have h2 : e.1 = s(e.1.out.1, e.1.out.2) := (out_eq' e.1).symm
              rw [h2] at hve
              rcases Sym2.mem_iff.1 hve with h | h
              · exfalso; apply hbt; rw [← h]; exact (hb v t).1 hvX
              · exact h
            have hef : e ∈ Cf G Xhat f := by
              rw [memCf Xhat hT b hb f rfl]
              refine ⟨e.1.out.1, e.1.out.2, (out_eq' e.1).symm, hd, ?_⟩
              rw [← hvo, (hb v t).1 hvX, dist_one htt', (dist_zero_iff hT).2 rfl]
            rw [← hgc f e _ hef (Sym2.out_fst_mem _),
              hread t f (Sym2.mem_mk_left t t') e hef ⟨v, hvX, hve⟩]
        · exact ((hI t).2.2.1 e he).symm
  · intro p _
    dsimp only
    rw [← Finset.prod_fiberwise Finset.univ b]
    refine Finset.prod_congr rfl (fun t _ => ?_)
    refine Finset.prod_congr (by ext v; simp [hb]) (fun v hv => ?_)
    simp only [if_pos hv]
    congr 1
    funext e
    exact (if_pos ⟨v, hv, e.2.2⟩).symm

end AgnosticTNS.R614

namespace AgnosticTNS.R614
open SimpleGraph AgnosticTNS.Supplement

theorem norm_group {n m d : ℕ} (Xhat : Fin m → Finset (Fin n)) (k : ℕ) (b : Fin n → Fin m)
    (hb : ∀ v t, v ∈ Xhat t ↔ b v = t) (hne : ∀ t, (Xhat t).Nonempty)
    (hk : ∀ t, (Xhat t).card ≤ k) (ψ : (Fin n → Fin d) → ℂ) :
    ∑ y, ‖groupState d k Xhat ψ y‖ ^ 2 = ∑ x, ‖ψ x‖ ^ 2 := by
  classical
  have hlt : ∀ (x : Fin n → Fin d) t, encS d (Xhat t) (fun v => (x v : ℕ)) < d ^ k := by
    intro x t
    obtain ⟨v, _⟩ := hne t
    have hd : 1 ≤ d := by have := (x v).pos; omega
    calc _ < d ^ (Xhat t).card := encS_lt d _ _ (fun v _ => (x v).2)
      _ ≤ d ^ k := Nat.pow_le_pow_right hd (hk t)
  let enc : (Fin n → Fin d) → (Fin m → Fin (d ^ k)) :=
    fun x t => ⟨encS d (Xhat t) (fun v => (x v : ℕ)), hlt x t⟩
  have hcond : ∀ y x, (∀ t, (y t : ℕ) = ∑ v ∈ Xhat t, (x v : ℕ) * d ^ ((Xhat t).filter (· < v)).card)
      ↔ enc x = y := by
    intro y x
    constructor
    · intro h; funext t; apply Fin.ext; exact (h t).symm
    · intro h t; rw [← h]; rfl
  have hinj : Function.Injective enc := by
    intro x x' h
    funext v
    have h1 : encS d (Xhat (b v)) (fun v => (x v : ℕ)) = encS d (Xhat (b v)) (fun v => (x' v : ℕ)) :=
      congrArg Fin.val (congrFun h (b v))
    exact Fin.ext (encS_inj d _ _ _ (fun u _ => (x u).2) (fun u _ => (x' u).2) h1 v ((hb v _).2 rfl))
  have hG : ∀ y, groupState d k Xhat ψ y = ∑ x ∈ Finset.univ.filter (fun x => enc x = y), ψ x := by
    intro y
    unfold groupState
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    by_cases h : enc x = y
    · rw [if_pos h, if_pos ((hcond y x).2 h)]
    · rw [if_neg h, if_neg (fun h' => h ((hcond y x).1 h'))]
  have hsub : ∀ y, ‖∑ x ∈ Finset.univ.filter (fun x => enc x = y), ψ x‖ ^ 2 =
      ∑ x ∈ Finset.univ.filter (fun x => enc x = y), ‖ψ x‖ ^ 2 := by
    intro y
    rcases (Finset.univ.filter (fun x => enc x = y)).eq_empty_or_nonempty with h | ⟨x, hx⟩
    · rw [h]; simp
    · have : Finset.univ.filter (fun x => enc x = y) = {x} := by
        apply Finset.eq_singleton_iff_unique_mem.2
        refine ⟨hx, fun x' hx' => hinj ?_⟩
        rw [Finset.mem_filter] at hx hx'
        rw [hx.2, hx'.2]
      rw [this]; simp
  simp_rw [hG, hsub]
  exact Finset.sum_fiberwise Finset.univ enc (fun x => ‖ψ x‖ ^ 2)

theorem core (n d k m : ℕ) (G : SimpleGraph (Fin n)) (D : TreeCutDecomp n)
    (That : SimpleGraph (Fin m)) (Xhat : Fin m → Finset (Fin n))
    (hw : tcWidth G D ≤ k) (hR : IsEmptyBagRemoval D That Xhat) :
    (∀ (w : G.edgeSet → ℕ) (ψ : (Fin n → Fin d) → ℂ), ψ ∈ TNS d G w →
        groupState d k Xhat ψ ∈ TNS (d ^ k) That (wTree G w That Xhat)) ∧
      (∀ (w : G.edgeSet → ℕ) (χ : ℕ), 1 ≤ χ → (∀ e, w e ≤ χ) →
        ∀ f, wTree G w That Xhat f ≤ χ ^ k) ∧
      (∀ χ : ℕ, 1 ≤ χ → ∀ ψ ∈ TNSchi d G χ, groupState d k Xhat ψ ∈ TNSchi (d ^ k) That (χ ^ k)) ∧
      ⌈(n : ℝ) / (k : ℕ)⌉₊ ≤ m ∧ m ≤ n := by
  classical
  have hcardX : ∀ t, (Xhat t).card ≤ k := by
    intro t
    obtain ⟨s, hs⟩ := hR.2.2.2.2.1 t
    rw [hs]
    exact (card_bag_le_width G D s).trans hw
  have hcardC : ∀ f : That.edgeSet, (Cf G Xhat f).card ≤ k := by
    intro f
    obtain ⟨s, s', hss, heq⟩ := hR.2.2.2.2.2 _ _ (out_adj f)
    unfold Cf
    rw [heq]
    exact (cut_side_le_width G D hss).trans hw
  obtain ⟨hT, hne, hdisj, hcov, -, -⟩ := hR
  choose b hbm using hcov
  have hb : ∀ v t, v ∈ Xhat t ↔ b v = t := by
    intro v t
    constructor
    · intro h
      by_contra hne'
      exact Finset.disjoint_left.1 (hdisj _ _ hne') (hbm v) h
    · rintro rfl; exact hbm v
  have hA : ∀ (w : G.edgeSet → ℕ) (ψ : (Fin n → Fin d) → ℂ), ψ ∈ TNS d G w →
      groupState d k Xhat ψ ∈ TNS (d ^ k) That (wTree G w That Xhat) := by
    intro w ψ hψ
    obtain ⟨⟨φ, rfl⟩, hnorm⟩ := hψ
    obtain ⟨x0, -, hx0⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ)
      (f := fun x => ‖tnState G w φ x‖ ^ 2) (by rw [hnorm]; exact one_ne_zero)
    have hψ0 : tnState G w φ x0 ≠ 0 := by
      intro h; apply hx0; simp only [h, norm_zero]; norm_num
    unfold tnState at hψ0
    obtain ⟨j0, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hψ0
    refine ⟨⟨phi' G w Xhat k x0 j0 φ, funext (regroup G w Xhat k hT b hb x0 j0 φ)⟩, ?_⟩
    rw [norm_group Xhat k b hb hne hcardX]
    exact hnorm
  have hBle : ∀ (w : G.edgeSet → ℕ) (χ : ℕ), 1 ≤ χ → (∀ e, w e ≤ χ) →
      ∀ f, wTree G w That Xhat f ≤ χ ^ k := by
    intro w χ hχ hwχ f
    show ∏ e ∈ Cf G Xhat f, w e ≤ χ ^ k
    calc ∏ e ∈ Cf G Xhat f, w e ≤ χ ^ (Cf G Xhat f).card :=
          Finset.prod_le_pow_card _ _ _ (fun e _ => hwχ e)
      _ ≤ χ ^ k := Nat.pow_le_pow_right hχ (hcardC f)
  refine ⟨hA, hBle, ?_, ?_⟩
  · intro χ hχ ψ hψ
    unfold TNSchi at hψ ⊢
    rw [Set.mem_iUnion₂] at hψ ⊢
    obtain ⟨w, hw1, hψ⟩ := hψ
    refine ⟨wTree G w That Xhat, fun f => ⟨?_, hBle w χ hχ (fun e => (hw1 e).2) f⟩, hA w ψ hψ⟩
    show 1 ≤ ∏ e ∈ Cf G Xhat f, w e
    exact Finset.prod_pos (fun e _ => Nat.lt_of_lt_of_le Nat.zero_lt_one (hw1 e).1)
  · have hsum : ∑ t, (Xhat t).card = n := by
      have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin n)))
        (t := (Finset.univ : Finset (Fin m))) (f := b) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
      rw [Finset.card_univ, Fintype.card_fin] at h
      refine Eq.trans ?_ h.symm
      refine Finset.sum_congr rfl (fun t _ => ?_)
      congr 1
      ext v
      simp [hb]
    have hmn : m ≤ n := by
      calc m = ∑ _t : Fin m, 1 := by simp
        _ ≤ ∑ t, (Xhat t).card := Finset.sum_le_sum (fun t _ => (hne t).card_pos)
        _ = n := hsum
    have hnk : n ≤ m * k := by
      calc n = ∑ t, (Xhat t).card := hsum.symm
        _ ≤ ∑ _t : Fin m, k := Finset.sum_le_sum (fun t _ => hcardX t)
        _ = m * k := by simp
    refine ⟨?_, hmn⟩
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk; simp
    · apply Nat.ceil_le.2
      rw [div_le_iff₀ (by exact_mod_cast hk)]
      exact_mod_cast hnk

end AgnosticTNS.R614

open AgnosticTNS AgnosticTNS.Supplement

theorem solution :
    (∀ (n d k m : ℕ) (G : SimpleGraph (Fin n)) (D : TreeCutDecomp n) (That : SimpleGraph (Fin m))
      (Xhat : Fin m → Finset (Fin n)),
      1 ≤ k → tcWidth G D ≤ k → IsEmptyBagRemoval D That Xhat →
      (∀ (w : G.edgeSet → ℕ) (ψ : (Fin n → Fin d) → ℂ), ψ ∈ TNS d G w →
        groupState d k Xhat ψ ∈ TNS (d ^ k) That (wTree G w That Xhat)) ∧
      (∀ (w : G.edgeSet → ℕ) (χ : ℕ), 1 ≤ χ → (∀ e, w e ≤ χ) →
        ∀ f, wTree G w That Xhat f ≤ χ ^ k) ∧
      (∀ χ : ℕ, 1 ≤ χ → ∀ ψ ∈ TNSchi d G χ, groupState d k Xhat ψ ∈ TNSchi (d ^ k) That (χ ^ k)) ∧
      ⌈(n : ℝ) / (k : ℕ)⌉₊ ≤ m ∧ m ≤ n) ∧
    (∀ (n d m : ℕ) (G : SimpleGraph (Fin n)) (D : TreeCutDecomp n) (That : SimpleGraph (Fin m))
      (Xhat : Fin m → Finset (Fin n)),
      tcWidth G D = tcw G → IsEmptyBagRemoval D That Xhat →
      (∀ (w : G.edgeSet → ℕ) (ψ : (Fin n → Fin d) → ℂ), ψ ∈ TNS d G w →
        groupState d (tcw G) Xhat ψ ∈ TNS (d ^ (tcw G)) That (wTree G w That Xhat)) ∧
      (∀ (w : G.edgeSet → ℕ) (χ : ℕ), 1 ≤ χ → (∀ e, w e ≤ χ) →
        ∀ f, wTree G w That Xhat f ≤ χ ^ (tcw G)) ∧
      (∀ χ : ℕ, 1 ≤ χ → ∀ ψ ∈ TNSchi d G χ, groupState d (tcw G) Xhat ψ ∈ TNSchi (d ^ (tcw G)) That (χ ^ (tcw G))) ∧
      ⌈(n : ℝ) / ((tcw G) : ℕ)⌉₊ ≤ m ∧ m ≤ n) := by
  refine ⟨fun n d k m G D That Xhat _ hw hR => AgnosticTNS.R614.core n d k m G D That Xhat hw hR,
    fun n d m G D That Xhat hw hR => AgnosticTNS.R614.core n d (tcw G) m G D That Xhat hw.le hR⟩
