-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.path_pieces_log
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T10:56:13.615799+00:00
-- url     : https://prove2.me/submissions/bd63ef9a-34c5-4f67-bcbf-7986e641ce17

import Mathlib
import Definitions.hex_7b.hex_d0.Def_DirectedGlobalMincut_Sampling_Compression

namespace CS
open DirectedGlobalMincut.Sampling BasicPackArb.Main

section HL
variable {n m : ℕ} (G : Graph n m) (r : Fin n) (T : Finset (Fin m))

def st (x y : Fin n) : Prop := ∃ a ∈ T, G.tail a = x ∧ G.head a = y

structure TF : Prop where
  sub : T ⊆ G.arcs
  root : ∀ a ∈ T, G.head a ≠ r
  par : ∀ v, v ≠ r → ∃! a, a ∈ T ∧ G.head a = v
  reach : ∀ v, Relation.ReflTransGen (st G T) r v

theorem tf_of {G : Graph n m} {r : Fin n} {T : Finset (Fin m)} (hT : IsTree G r T) : TF G r T := by
  obtain ⟨A, hv, hr, ha⟩ := hT
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← ha]; exact A.arcs_subset
  · intro a h; rw [← ha] at h; rw [← hr]; exact A.root_inDeg a h
  · intro v hv'; rw [← ha]; exact A.inDeg_one v (by rw [hv]; exact Finset.mem_univ _) (by rw [hr]; exact hv')
  · intro v
    have := A.reach v (by rw [hv]; exact Finset.mem_univ _)
    rw [hr, ha] at this; exact this

variable {G r T}

theorem in_unique (h : TF G r T) {a b : Fin m} (ha : a ∈ T) (hb : b ∈ T)
    (hab : G.head a = G.head b) : a = b := by
  obtain ⟨c, _, hc⟩ := h.par (G.head a) (h.root a ha)
  exact (hc a ⟨ha, rfl⟩).trans (hc b ⟨hb, hab.symm⟩).symm

theorem st_in (h : TF G r T) {y y' u : Fin n} (h1 : st G T y u) (h2 : st G T y' u) : y = y' := by
  obtain ⟨a, ha, rfl, rfl⟩ := h1
  obtain ⟨b, hb, rfl, hab⟩ := h2
  rw [in_unique h ha hb hab.symm]

theorem acyc (h : TF G r T) (v : Fin n) : ¬ Relation.TransGen (st G T) v v := by
  have key : ∀ x, Relation.ReflTransGen (st G T) r x → ¬ Relation.TransGen (st G T) x x := by
    intro x hx
    induction hx with
    | refl =>
      intro hc
      obtain ⟨b, _, a, ha, _, hh⟩ := Relation.TransGen.tail'_iff.1 hc
      exact h.root a ha hh
    | tail _ hyx ih =>
      intro hc
      obtain ⟨b, hb1, hb2⟩ := Relation.TransGen.tail'_iff.1 hc
      have := st_in h hb2 hyx
      subst this
      exact ih (Relation.TransGen.head'_iff.2 ⟨_, hyx, hb1⟩)
  exact key v (h.reach v)

theorem rtg_antisymm (h : TF G r T) {a b : Fin n} (h1 : Relation.ReflTransGen (st G T) a b)
    (h2 : Relation.ReflTransGen (st G T) b a) : a = b := by
  rcases Relation.ReflTransGen.cases_head h1 with rfl | ⟨c, hac, hcb⟩
  · rfl
  · exact absurd (Relation.TransGen.head'_iff.2 ⟨c, hac, hcb.trans h2⟩) (acyc h a)

theorem comparable (h : TF G r T) {a u : Fin n} (h1 : Relation.ReflTransGen (st G T) a u) :
    ∀ b, Relation.ReflTransGen (st G T) b u →
      Relation.ReflTransGen (st G T) a b ∨ Relation.ReflTransGen (st G T) b a := by
  induction h1 with
  | refl => intro b hb; exact Or.inr hb
  | @tail y u hay hyu ih =>
    intro b hb
    rcases Relation.ReflTransGen.cases_tail hb with rfl | ⟨y', hby', hy'u⟩
    · exact Or.inl (hay.tail hyu)
    · have := st_in h hy'u hyu
      subst this
      exact ih b hby'

noncomputable def sub (v : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun u => Relation.ReflTransGen (st G T) v u)

theorem mem_sub {v u : Fin n} : u ∈ sub (G := G) (T := T) v ↔ Relation.ReflTransGen (st G T) v u := by
  unfold sub; simp

theorem size_eq (v : Fin n) : subtreeSize G T v = (sub (G := G) (T := T) v).card := by
  unfold subtreeSize sub
  congr 1

theorem sub_child (h : TF G r T) {e : Fin m} (he : e ∈ T) :
    sub (G := G) (T := T) (G.head e) ⊆ (sub (G := G) (T := T) (G.tail e)).erase (G.tail e) := by
  intro u hu
  rw [mem_sub] at hu
  rw [Finset.mem_erase, mem_sub]
  refine ⟨?_, Relation.ReflTransGen.head ⟨e, he, rfl, rfl⟩ hu⟩
  rintro rfl
  exact acyc h _ (Relation.TransGen.head'_iff.2 ⟨_, ⟨e, he, rfl, rfl⟩, hu⟩)

theorem card_child (h : TF G r T) {e : Fin m} (he : e ∈ T) :
    (sub (G := G) (T := T) (G.head e)).card + 1 ≤ (sub (G := G) (T := T) (G.tail e)).card := by
  have h1 := Finset.card_le_card (sub_child h he)
  have h2 : G.tail e ∈ sub (G := G) (T := T) (G.tail e) := mem_sub.2 Relation.ReflTransGen.refl
  rw [Finset.card_erase_of_mem h2] at h1
  have := Finset.card_pos.2 ⟨_, h2⟩
  omega

theorem mem_heavy {e : Fin m} : e ∈ heavyEdges G T ↔
    e ∈ T ∧ (sub (G := G) (T := T) (G.tail e)).card < 2 * (sub (G := G) (T := T) (G.head e)).card := by
  unfold heavyEdges
  rw [Finset.mem_filter, size_eq, size_eq]

theorem heavy_unique (h : TF G r T) {e1 e2 : Fin m} (h1 : e1 ∈ heavyEdges G T)
    (h2 : e2 ∈ heavyEdges G T) (ht : G.tail e1 = G.tail e2) : e1 = e2 := by
  by_contra hne
  rw [mem_heavy] at h1 h2
  have hc : G.head e1 ≠ G.head e2 := fun hh => hne (in_unique h h1.1 h2.1 hh)
  have hdisj : Disjoint (sub (G := G) (T := T) (G.head e1)) (sub (G := G) (T := T) (G.head e2)) := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    rw [mem_sub] at hu1 hu2
    have hback : ∀ {x y : Fin m}, x ∈ T → y ∈ T → G.tail x = G.tail y → G.head x ≠ G.head y →
        Relation.ReflTransGen (st G T) (G.head x) (G.head y) → False := by
      intro x y hx hy hxy hne' hr
      rcases Relation.ReflTransGen.cases_tail hr with heq | ⟨c, hc1, hc2⟩
      · exact hne' heq.symm
      · have := st_in h hc2 ⟨y, hy, rfl, rfl⟩
        subst this
        rw [← hxy] at hc1
        exact acyc h _ (Relation.TransGen.head'_iff.2 ⟨_, ⟨x, hx, rfl, rfl⟩, hc1⟩)
    rcases comparable h hu1 _ hu2 with hr | hr
    · exact hback h1.1 h2.1 ht hc hr
    · exact hback h2.1 h1.1 ht.symm (Ne.symm hc) hr
  have hu := Finset.card_union_of_disjoint hdisj
  have hsub : sub (G := G) (T := T) (G.head e1) ∪ sub (G := G) (T := T) (G.head e2) ⊆
      (sub (G := G) (T := T) (G.tail e1)).erase (G.tail e1) := by
    apply Finset.union_subset (sub_child h h1.1)
    rw [ht]; exact sub_child h h2.1
  have := Finset.card_le_card hsub
  have h3 : G.tail e1 ∈ sub (G := G) (T := T) (G.tail e1) := mem_sub.2 Relation.ReflTransGen.refl
  rw [Finset.card_erase_of_mem h3] at this
  rw [ht] at h1 this
  omega

def hs (x y : Fin n) : Prop := ∃ e ∈ heavyEdges G T, G.tail e = x ∧ G.head e = y

theorem hs_st {x y : Fin n} (hh : hs (G := G) (T := T) x y) : st G T x y := by
  obtain ⟨e, he, h1, h2⟩ := hh
  exact ⟨e, (Finset.mem_filter.1 he).1, h1, h2⟩

theorem hr_rt {x y : Fin n} (hh : Relation.ReflTransGen (hs (G := G) (T := T)) x y) :
    Relation.ReflTransGen (st G T) x y := Relation.ReflTransGen.mono (fun _ _ h => hs_st h) _ _ hh

theorem chain_sub : ∀ (fuel : ℕ) (v : Fin n) (e : Fin m), e ∈ heavyChain G T fuel v →
    e ∈ heavyEdges G T ∧ Relation.ReflTransGen (hs (G := G) (T := T)) v (G.tail e) := by
  intro fuel
  induction fuel with
  | zero => intro v e he; simp [heavyChain] at he
  | succ k ih =>
    intro v e he
    simp only [heavyChain] at he
    split at he
    · simp at he
    · rename_i e0 he0
      have hm : e0 ∈ (heavyEdges G T).filter (fun e => G.tail e = v) := by
        rw [← Finset.mem_sort (· ≤ ·)]; exact List.mem_of_mem_head? he0
      rw [Finset.mem_filter] at hm
      rcases List.mem_cons.1 he with rfl | he
      · exact ⟨hm.1, by rw [hm.2]⟩
      · obtain ⟨h1, h2⟩ := ih _ e he
        exact ⟨h1, Relation.ReflTransGen.head ⟨e0, hm.1, hm.2, rfl⟩ h2⟩

theorem chain_nodup (h : TF G r T) : ∀ (fuel : ℕ) (v : Fin n), (heavyChain G T fuel v).Nodup := by
  intro fuel
  induction fuel with
  | zero => intro v; simp [heavyChain]
  | succ k ih =>
    intro v
    simp only [heavyChain]
    split
    · simp
    · rename_i e0 he0
      have hm : e0 ∈ (heavyEdges G T).filter (fun e => G.tail e = v) := by
        rw [← Finset.mem_sort (· ≤ ·)]; exact List.mem_of_mem_head? he0
      rw [Finset.mem_filter] at hm
      refine List.nodup_cons.2 ⟨?_, ih _⟩
      intro hin
      obtain ⟨_, h2⟩ := chain_sub k _ e0 hin
      exact acyc h _ (Relation.TransGen.head'_iff.2 ⟨_, hs_st ⟨e0, hm.1, rfl, rfl⟩, hr_rt h2⟩)

theorem chain_complete (h : TF G r T) : ∀ (fuel : ℕ) (v : Fin n),
    (sub (G := G) (T := T) v).card ≤ fuel → ∀ e, e ∈ heavyEdges G T →
    Relation.ReflTransGen (hs (G := G) (T := T)) v (G.tail e) → e ∈ heavyChain G T fuel v := by
  intro fuel
  induction fuel with
  | zero =>
    intro v hv
    have : v ∈ sub (G := G) (T := T) v := mem_sub.2 Relation.ReflTransGen.refl
    have := Finset.card_pos.2 ⟨_, this⟩
    omega
  | succ k ih =>
    intro v hv e he hp
    simp only [heavyChain]
    split
    · rename_i hnone
      exfalso
      have hex : ∃ e' ∈ heavyEdges G T, G.tail e' = v := by
        rcases Relation.ReflTransGen.cases_head hp with heq | ⟨c, ⟨e', he', h1, _⟩, _⟩
        · exact ⟨e, he, heq.symm⟩
        · exact ⟨e', he', h1⟩
      obtain ⟨e', he', h1⟩ := hex
      have : e' ∈ ((heavyEdges G T).filter (fun e => G.tail e = v)).sort (· ≤ ·) := by
        rw [Finset.mem_sort, Finset.mem_filter]; exact ⟨he', h1⟩
      rw [List.head?_eq_none_iff] at hnone
      rw [hnone] at this; simp at this
    · rename_i e0 he0
      have hm : e0 ∈ (heavyEdges G T).filter (fun e => G.tail e = v) := by
        rw [← Finset.mem_sort (· ≤ ·)]; exact List.mem_of_mem_head? he0
      rw [Finset.mem_filter] at hm
      rcases Relation.ReflTransGen.cases_head hp with heq | ⟨c, ⟨e', he', h1, h2⟩, hc⟩
      · have : e = e0 := heavy_unique h he hm.1 (by rw [hm.2, heq])
        subst this; exact List.mem_cons_self
      · have : e' = e0 := heavy_unique h he' hm.1 (by rw [hm.2, h1])
        subst this
        apply List.mem_cons_of_mem
        have hc0 := card_child h (Finset.mem_filter.1 hm.1).1
        rw [hm.2] at hc0
        exact ih _ (by omega) e he (by rw [← h2] at hc; exact hc)

def Top (v : Fin n) : Prop := v = r ∨ ∃ e ∈ T \ heavyEdges G T, G.head e = v

theorem top_exists (h : TF G r T) (x : Fin n) :
    ∃ t, Top (G := G) (r := r) (T := T) t ∧ Relation.ReflTransGen (hs (G := G) (T := T)) t x := by
  induction h.reach x with
  | refl => exact ⟨r, Or.inl rfl, Relation.ReflTransGen.refl⟩
  | @tail y x _ hyx ih =>
    obtain ⟨a, ha, h1, h2⟩ := hyx
    by_cases hh : a ∈ heavyEdges G T
    · obtain ⟨t, ht, hp⟩ := ih
      exact ⟨t, ht, hp.tail ⟨a, hh, h1, h2⟩⟩
    · exact ⟨x, Or.inr ⟨a, Finset.mem_sdiff.2 ⟨ha, hh⟩, h2⟩, Relation.ReflTransGen.refl⟩

theorem pass (h : TF G r T) {a x : Fin n} (hp : Relation.ReflTransGen (hs (G := G) (T := T)) a x) :
    ∀ b, Relation.ReflTransGen (st G T) a b → Relation.ReflTransGen (st G T) b x →
      b = a ∨ ∃ e ∈ heavyEdges G T, G.head e = b := by
  induction hp with
  | refl => intro b h1 h2; exact Or.inl (rtg_antisymm h h1 h2).symm
  | @tail y x _ hyx ih =>
    intro b h1 h2
    obtain ⟨e, he, het, heh⟩ := hyx
    rcases Relation.ReflTransGen.cases_tail h2 with rfl | ⟨y', hby', hy'⟩
    · exact Or.inr ⟨e, he, heh⟩
    · have := st_in h hy' ⟨e, (Finset.mem_filter.1 he).1, het, heh⟩
      subst this
      exact ih b h1 hby'

theorem top_unique (h : TF G r T) {t1 t2 x : Fin n} (ht1 : Top (G := G) (r := r) (T := T) t1)
    (ht2 : Top (G := G) (r := r) (T := T) t2)
    (h1 : Relation.ReflTransGen (hs (G := G) (T := T)) t1 x)
    (h2 : Relation.ReflTransGen (hs (G := G) (T := T)) t2 x) : t1 = t2 := by
  have key : ∀ {s1 s2 : Fin n}, Top (G := G) (r := r) (T := T) s2 →
      Relation.ReflTransGen (hs (G := G) (T := T)) s1 x →
      Relation.ReflTransGen (st G T) s1 s2 → Relation.ReflTransGen (st G T) s2 x → s2 = s1 := by
    intro s1 s2 hs2 hp hr1 hr2
    rcases pass h hp s2 hr1 hr2 with heq | ⟨e, he, hh⟩
    · exact heq
    · exfalso
      have heT := (Finset.mem_filter.1 he).1
      rcases hs2 with rfl | ⟨l, hl, hlh⟩
      · exact h.root e heT hh
      · rw [Finset.mem_sdiff] at hl
        have := in_unique h heT hl.1 (by rw [hh, hlh])
        subst this; exact hl.2 he
  rcases comparable h (hr_rt h1) _ (hr_rt h2) with hr | hr
  · exact (key ht2 h1 hr (hr_rt h2)).symm
  · exact key ht1 h2 hr (hr_rt h1)

theorem pieceEdges_pos {v : Fin n} (ht : Top (G := G) (r := r) (T := T) v) :
    pieceEdges G r T (.inl v) = heavyChain G T n v := by
  unfold Top at ht; simp only [pieceEdges]; rw [if_pos ht]

theorem pieceEdges_neg {v : Fin n} (ht : ¬ Top (G := G) (r := r) (T := T) v) :
    pieceEdges G r T (.inl v) = [] := by
  unfold Top at ht; simp only [pieceEdges]; rw [if_neg ht]

theorem piece_sub (key : PieceKey n m) (f : Fin m) (hf : f ∈ pieceEdges G r T key) : f ∈ T := by
  cases key with
  | inl v =>
    by_cases ht : Top (G := G) (r := r) (T := T) v
    · rw [pieceEdges_pos ht] at hf
      exact (Finset.mem_filter.1 (chain_sub n v f hf).1).1
    · rw [pieceEdges_neg ht] at hf; simp at hf
  | inr e =>
    simp only [pieceEdges] at hf
    split_ifs at hf with hh
    · rw [List.mem_singleton] at hf; subst hf; exact (Finset.mem_sdiff.1 hh).1
    · simp at hf

theorem piece_nodup (h : TF G r T) (key : PieceKey n m) : (pieceEdges G r T key).Nodup := by
  cases key with
  | inl v =>
    by_cases ht : Top (G := G) (r := r) (T := T) v
    · rw [pieceEdges_pos ht]; exact chain_nodup h n v
    · rw [pieceEdges_neg ht]; simp
  | inr e =>
    simp only [pieceEdges]; split_ifs <;> simp

theorem piece_exists (h : TF G r T) (f : Fin m) (hf : f ∈ T) : ∃ key, f ∈ pieceEdges G r T key := by
  by_cases hh : f ∈ heavyEdges G T
  · obtain ⟨t, ht, hp⟩ := top_exists h (G.tail f)
    refine ⟨.inl t, ?_⟩
    rw [pieceEdges_pos ht]
    apply chain_complete h n t _ f hh hp
    calc (sub (G := G) (T := T) t).card ≤ (Finset.univ : Finset (Fin n)).card :=
          Finset.card_le_card (Finset.subset_univ _)
      _ = n := by simp
  · refine ⟨.inr f, ?_⟩
    simp only [pieceEdges]
    rw [if_pos (Finset.mem_sdiff.2 ⟨hf, hh⟩)]; simp

theorem piece_unique (h : TF G r T) (f : Fin m) (k1 k2 : PieceKey n m)
    (h1 : f ∈ pieceEdges G r T k1) (h2 : f ∈ pieceEdges G r T k2) : k1 = k2 := by
  cases k1 with
  | inl t1 =>
    by_cases ht1 : Top (G := G) (r := r) (T := T) t1
    swap; · rw [pieceEdges_neg ht1] at h1; simp at h1
    rw [pieceEdges_pos ht1] at h1
    obtain ⟨hh1, hp1⟩ := chain_sub n t1 f h1
    cases k2 with
    | inl t2 =>
      by_cases ht2 : Top (G := G) (r := r) (T := T) t2
      swap; · rw [pieceEdges_neg ht2] at h2; simp at h2
      rw [pieceEdges_pos ht2] at h2
      obtain ⟨_, hp2⟩ := chain_sub n t2 f h2
      rw [top_unique h ht1 ht2 hp1 hp2]
    | inr e2 =>
      simp only [pieceEdges] at h2
      split_ifs at h2 with he2
      · rw [List.mem_singleton] at h2; subst h2
        exact absurd hh1 (Finset.mem_sdiff.1 he2).2
      · simp at h2
  | inr e1 =>
    simp only [pieceEdges] at h1
    split_ifs at h1 with he1
    swap; · simp at h1
    rw [List.mem_singleton] at h1; subst h1
    cases k2 with
    | inl t2 =>
      by_cases ht2 : Top (G := G) (r := r) (T := T) t2
      · rw [pieceEdges_pos ht2] at h2
        exact absurd (chain_sub n t2 f h2).1 (Finset.mem_sdiff.1 he1).2
      · rw [pieceEdges_neg ht2] at h2; simp at h2
    | inr e2 =>
      simp only [pieceEdges] at h2
      split_ifs at h2 with he2
      · rw [List.mem_singleton] at h2; rw [h2]
      · simp at h2

end HL

section Path
variable {n m : ℕ} {G : Graph n m} {r : Fin n} {T : Finset (Fin m)}

theorem undir_symm' {T' : Finset (Fin m)} {u v : Fin n}
    (h : UndirectedReach G T' u v) : UndirectedReach G T' v u := by
  unfold UndirectedReach at *
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail y z _ hyz ih =>
    obtain ⟨e, he, h'⟩ := hyz
    exact Relation.ReflTransGen.head ⟨e, he, h'.symm⟩ ih

theorem ureach_sub (h : TF G r T) {f : Fin m} (hf : f ∈ T) {u v : Fin n}
    (huv : UndirectedReach G (T.erase f) u v) :
    (Relation.ReflTransGen (st G T) (G.head f) u ↔ Relation.ReflTransGen (st G T) (G.head f) v) := by
  have step : ∀ {e : Fin m}, e ∈ T → e ≠ f →
      (Relation.ReflTransGen (st G T) (G.head f) (G.tail e) ↔
        Relation.ReflTransGen (st G T) (G.head f) (G.head e)) := by
    intro e he hne
    constructor
    · intro hs; exact hs.tail ⟨e, he, rfl, rfl⟩
    · intro hs
      rcases Relation.ReflTransGen.cases_tail hs with h1 | ⟨z, hz, a, ha, haz, hae⟩
      · exact absurd (in_unique h he hf h1) hne
      · have : a = e := in_unique h ha he hae
        subst this
        rw [haz]; exact hz
  induction huv with
  | refl => exact Iff.rfl
  | @tail s t _ hst ih =>
    obtain ⟨e, he, hst⟩ := hst
    have hne : e ≠ f := Finset.ne_of_mem_erase he
    have heT : e ∈ T := Finset.mem_of_mem_erase he
    have := step heT hne
    rcases hst with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · subst h1; subst h2; exact ih.trans this
    · subst h1; subst h2; exact ih.trans this.symm

theorem st_ureach {T' : Finset (Fin m)} {x y : Fin n}
    (hxy : Relation.ReflTransGen (st G T') x y) : UndirectedReach G T' x y := by
  unfold UndirectedReach
  exact Relation.ReflTransGen.mono (fun a b ⟨e, he, h1, h2⟩ => ⟨e, he, Or.inl ⟨h1, h2⟩⟩) _ _ hxy

theorem avoid_out {f : Fin m} (hf : f ∈ T) : ∀ y, Relation.ReflTransGen (st G T) r y →
    ¬ Relation.ReflTransGen (st G T) (G.head f) y → Relation.ReflTransGen (st G (T.erase f)) r y := by
  intro y hy
  induction hy with
  | refl => intro _; exact Relation.ReflTransGen.refl
  | @tail z y _ hzy ih =>
    intro hn
    obtain ⟨a, ha, h1, h2⟩ := hzy
    have hz : ¬ Relation.ReflTransGen (st G T) (G.head f) z := fun hc => hn (hc.tail ⟨a, ha, h1, h2⟩)
    refine (ih hz).tail ⟨a, Finset.mem_erase.2 ⟨?_, ha⟩, h1, h2⟩
    rintro rfl; exact hn (by rw [h2])

theorem avoid_in (h : TF G r T) {f : Fin m} (hf : f ∈ T) : ∀ y, Relation.ReflTransGen (st G T) (G.head f) y →
    Relation.ReflTransGen (st G (T.erase f)) (G.head f) y := by
  intro y hy
  induction hy with
  | refl => exact Relation.ReflTransGen.refl
  | @tail z y hz hzy ih =>
    obtain ⟨a, ha, h1, h2⟩ := hzy
    refine ih.tail ⟨a, Finset.mem_erase.2 ⟨?_, ha⟩, h1, h2⟩
    rintro rfl
    rw [← h1] at hz
    exact acyc h _ (Relation.TransGen.head'_iff.2 ⟨_, ⟨a, ha, rfl, rfl⟩, hz⟩)

theorem path_iff (h : TF G r T) (e f : Fin m) :
    f ∈ pathEdges G T e ↔ f ∈ T ∧ ¬ (Relation.ReflTransGen (st G T) (G.head f) (G.tail e) ↔
      Relation.ReflTransGen (st G T) (G.head f) (G.head e)) := by
  classical
  unfold pathEdges
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨hf, hn⟩
    refine ⟨hf, fun hiff => hn ?_⟩
    by_cases hu : Relation.ReflTransGen (st G T) (G.head f) (G.tail e)
    · have hv := hiff.1 hu
      exact Relation.ReflTransGen.trans (undir_symm' (st_ureach (avoid_in h hf _ hu)))
        (st_ureach (avoid_in h hf _ hv))
    · have hv : ¬ _ := fun hc => hu (hiff.2 hc)
      exact Relation.ReflTransGen.trans
        (undir_symm' (st_ureach (avoid_out hf _ (h.reach _) hu)))
        (st_ureach (avoid_out hf _ (h.reach _) hv))
  · rintro ⟨hf, hn⟩
    exact ⟨hf, fun hr => hn (ureach_sub h hf hr)⟩

noncomputable def anc (x : Fin n) : Finset (Fin m) := by
  classical
  exact T.filter (fun f => Relation.ReflTransGen (st G T) (G.head f) x)

theorem mem_anc {x : Fin n} {f : Fin m} :
    f ∈ anc (G := G) (T := T) x ↔ f ∈ T ∧ Relation.ReflTransGen (st G T) (G.head f) x := by
  unfold anc; simp

noncomputable def lights (x : Fin n) : Finset (Fin m) := by
  classical
  exact (anc (G := G) (T := T) x).filter (fun f => f ∉ heavyEdges G T)

theorem mem_lights {x : Fin n} {f : Fin m} :
    f ∈ lights (G := G) (T := T) x ↔ f ∈ T ∧ Relation.ReflTransGen (st G T) (G.head f) x ∧
      f ∉ heavyEdges G T := by
  unfold lights; rw [Finset.mem_filter, mem_anc, and_assoc]

theorem anc_root (h : TF G r T) : anc (G := G) (T := T) r = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro f hf
  rw [mem_anc] at hf
  rcases Relation.ReflTransGen.cases_tail hf.2 with h1 | ⟨z, _, a, ha, _, har⟩
  · exact h.root f hf.1 h1.symm
  · exact h.root a ha har

theorem anc_step (h : TF G r T) {a : Fin m} (ha : a ∈ T) (f : Fin m) :
    f ∈ anc (G := G) (T := T) (G.head a) ↔ f = a ∨ f ∈ anc (G := G) (T := T) (G.tail a) := by
  rw [mem_anc, mem_anc]
  constructor
  · rintro ⟨hf, hr⟩
    rcases Relation.ReflTransGen.cases_tail hr with h1 | ⟨z, hz, hzs⟩
    · exact Or.inl (in_unique h hf ha h1.symm)
    · have := st_in h hzs ⟨a, ha, rfl, rfl⟩
      subst this
      exact Or.inr ⟨hf, hz⟩
  · rintro (rfl | ⟨hf, hr⟩)
    · exact ⟨ha, Relation.ReflTransGen.refl⟩
    · exact ⟨hf, hr.tail ⟨a, ha, rfl, rfl⟩⟩

theorem not_anc_self (h : TF G r T) {a : Fin m} (ha : a ∈ T) :
    a ∉ anc (G := G) (T := T) (G.tail a) := by
  rw [mem_anc]
  rintro ⟨_, hr⟩
  exact acyc h _ (Relation.TransGen.head'_iff.2 ⟨_, ⟨a, ha, rfl, rfl⟩, hr⟩)

theorem light_bound (h : TF G r T) (x : Fin n) :
    2 ^ (lights (G := G) (T := T) x).card * (sub (G := G) (T := T) x).card ≤ n := by
  classical
  induction h.reach x with
  | refl =>
    have : lights (G := G) (T := T) r = ∅ := by
      unfold lights; rw [anc_root h]; rfl
    rw [this]
    simpa using (Finset.card_le_univ (sub (G := G) (T := T) r)).trans (by simp)
  | @tail y x _ hyx ih =>
    obtain ⟨a, ha, h1, h2⟩ := hyx
    subst h1; subst h2
    have hcc := card_child h ha
    by_cases hh : a ∈ heavyEdges G T
    · have : lights (G := G) (T := T) (G.head a) = lights (G := G) (T := T) (G.tail a) := by
        ext f
        unfold lights
        rw [Finset.mem_filter, Finset.mem_filter, anc_step h ha]
        constructor
        · rintro ⟨rfl | hf, hn⟩
          · exact absurd hh hn
          · exact ⟨hf, hn⟩
        · rintro ⟨hf, hn⟩; exact ⟨Or.inr hf, hn⟩
      rw [this]
      calc _ ≤ 2 ^ (lights (G := G) (T := T) (G.tail a)).card * (sub (G := G) (T := T) (G.tail a)).card :=
            Nat.mul_le_mul_left _ (by omega)
        _ ≤ n := ih
    · have : lights (G := G) (T := T) (G.head a) = insert a (lights (G := G) (T := T) (G.tail a)) := by
        ext f
        unfold lights
        rw [Finset.mem_insert, Finset.mem_filter, Finset.mem_filter, anc_step h ha]
        constructor
        · rintro ⟨rfl | hf, hn⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hf, hn⟩
        · rintro (rfl | ⟨hf, hn⟩)
          · exact ⟨Or.inl rfl, hh⟩
          · exact ⟨Or.inr hf, hn⟩
      have hnot : a ∉ lights (G := G) (T := T) (G.tail a) := by
        unfold lights; rw [Finset.mem_filter]; exact fun hc => not_anc_self h ha hc.1
      rw [this, Finset.card_insert_of_notMem hnot, pow_succ]
      have hl : 2 * (sub (G := G) (T := T) (G.head a)).card ≤ (sub (G := G) (T := T) (G.tail a)).card := by
        rw [mem_heavy] at hh; push Not at hh; exact hh ha
      calc 2 ^ (lights (G := G) (T := T) (G.tail a)).card * 2 * (sub (G := G) (T := T) (G.head a)).card
          = 2 ^ (lights (G := G) (T := T) (G.tail a)).card * (2 * (sub (G := G) (T := T) (G.head a)).card) := by ring
        _ ≤ 2 ^ (lights (G := G) (T := T) (G.tail a)).card * (sub (G := G) (T := T) (G.tail a)).card :=
            Nat.mul_le_mul_left _ hl
        _ ≤ n := ih

theorem lights_log (h : TF G r T) (x : Fin n) :
    (lights (G := G) (T := T) x).card ≤ Nat.log 2 n := by
  apply Nat.le_log_of_pow_le (by norm_num)
  have h1 := light_bound h x
  have h2 : 1 ≤ (sub (G := G) (T := T) x).card :=
    Finset.card_pos.2 ⟨x, mem_sub.2 Relation.ReflTransGen.refl⟩
  calc 2 ^ _ = 2 ^ (lights (G := G) (T := T) x).card * 1 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ h2
    _ ≤ n := h1

theorem chain_cons (k : ℕ) (v : Fin n) : heavyChain G T (k + 1) v = [] ∨
    ∃ e0, e0 ∈ heavyEdges G T ∧ G.tail e0 = v ∧ heavyChain G T (k + 1) v = e0 :: heavyChain G T k (G.head e0) := by
  simp only [heavyChain]
  split
  · exact Or.inl rfl
  · rename_i e0 he0
    have hm : e0 ∈ (heavyEdges G T).filter (fun e => G.tail e = v) := by
      rw [← Finset.mem_sort (· ≤ ·)]; exact List.mem_of_mem_head? he0
    rw [Finset.mem_filter] at hm
    exact Or.inr ⟨e0, hm.1, hm.2, rfl⟩

theorem chain_order (h : TF G r T) : ∀ (fuel : ℕ) (v : Fin n) (i j : ℕ) (hi : i < (heavyChain G T fuel v).length)
    (hj : j < (heavyChain G T fuel v).length), i ≤ j →
    Relation.ReflTransGen (st G T) (G.head (heavyChain G T fuel v)[i]) (G.head (heavyChain G T fuel v)[j]) := by
  intro fuel
  induction fuel with
  | zero => intro v i j hi; simp [heavyChain] at hi
  | succ k ih =>
    intro v i j hi hj hij
    rcases chain_cons (G := G) (T := T) k v with hc | ⟨e0, hh0, ht0, hc⟩
    · simp only [hc, List.length_nil] at hi; omega
    · have hi' : i < (e0 :: heavyChain G T k (G.head e0)).length := by rw [← hc]; exact hi
      have hj' : j < (e0 :: heavyChain G T k (G.head e0)).length := by rw [← hc]; exact hj
      have key : Relation.ReflTransGen (st G T) (G.head (e0 :: heavyChain G T k (G.head e0))[i])
          (G.head (e0 :: heavyChain G T k (G.head e0))[j]) := by
        simp only [List.length_cons] at hi' hj'
        rcases Nat.eq_zero_or_pos i with rfl | hip
        · rcases Nat.eq_zero_or_pos j with rfl | hjp
          · exact Relation.ReflTransGen.refl
          · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
            simp only [List.getElem_cons_zero, List.getElem_cons_succ]
            have hmem := List.getElem_mem (l := heavyChain G T k (G.head e0)) (n := j') (by omega)
            obtain ⟨hh, hp⟩ := chain_sub k _ _ hmem
            exact (hr_rt hp).tail (hs_st ⟨_, hh, rfl, rfl⟩)
        · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
          obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
          simp only [List.getElem_cons_succ]
          exact ih _ i' j' (by omega) (by omega) (by omega)
      have e1 : (heavyChain G T (k + 1) v)[i] = (e0 :: heavyChain G T k (G.head e0))[i] := by
        simp only [hc]
      have e2 : (heavyChain G T (k + 1) v)[j] = (e0 :: heavyChain G T k (G.head e0))[j] := by
        simp only [hc]
      rw [e1, e2]; exact key

theorem piece_order (h : TF G r T) (key : PieceKey n m) (i j : ℕ) (hi : i < (pieceEdges G r T key).length)
    (hj : j < (pieceEdges G r T key).length) (hij : i ≤ j) :
    Relation.ReflTransGen (st G T) (G.head (pieceEdges G r T key)[i]) (G.head (pieceEdges G r T key)[j]) := by
  cases key with
  | inl v =>
    by_cases ht : Top (G := G) (r := r) (T := T) v
    · have e := pieceEdges_pos (G := G) (r := r) (T := T) ht
      have := chain_order h n v i j (by rw [← e]; exact hi) (by rw [← e]; exact hj) hij
      simp only [e]; exact this
    · have e := pieceEdges_neg (G := G) (r := r) (T := T) ht
      simp only [e, List.length_nil] at hi; omega
  | inr e =>
    have hl : (pieceEdges G r T (.inr e)).length ≤ 1 := by
      simp only [pieceEdges]; split_ifs <;> simp
    have : i = j := by omega
    subst this; exact Relation.ReflTransGen.refl

theorem key_meets (h : TF G r T) (x : Fin n) (key : PieceKey n m) (f : Fin m)
    (hf : f ∈ pieceEdges G r T key) (hfa : f ∈ anc (G := G) (T := T) x) :
    key = .inl r ∨ (∃ l ∈ lights (G := G) (T := T) x, key = .inr l) ∨
      (∃ l ∈ lights (G := G) (T := T) x, key = .inl (G.head l)) := by
  rw [mem_anc] at hfa
  cases key with
  | inl t =>
    by_cases ht : Top (G := G) (r := r) (T := T) t
    · rw [pieceEdges_pos ht] at hf
      obtain ⟨_, hp⟩ := chain_sub n t f hf
      have htx : Relation.ReflTransGen (st G T) t x :=
        ((hr_rt hp).tail ⟨f, hfa.1, rfl, rfl⟩).trans hfa.2
      rcases ht with rfl | ⟨l, hl, hlh⟩
      · exact Or.inl rfl
      · rw [Finset.mem_sdiff] at hl
        refine Or.inr (Or.inr ⟨l, mem_lights.2 ⟨hl.1, by rw [hlh]; exact htx, hl.2⟩, by rw [hlh]⟩)
    · rw [pieceEdges_neg ht] at hf; simp at hf
  | inr e =>
    simp only [pieceEdges] at hf
    split_ifs at hf with he
    · rw [List.mem_singleton] at hf; subst hf
      exact Or.inr (Or.inl ⟨f, mem_lights.2 ⟨hfa.1, hfa.2, (Finset.mem_sdiff.1 he).2⟩, rfl⟩)
    · simp at hf

end Path

section Keys
variable {n m : ℕ} {G : Graph n m} {r : Fin n} {T : Finset (Fin m)}

noncomputable def keysOf (x : Fin n) : Finset (PieceKey n m) := by
  classical
  exact {Sum.inl r} ∪ (lights (G := G) (T := T) x).image Sum.inr ∪
    (lights (G := G) (T := T) x).image (fun l => Sum.inl (G.head l))

theorem keysOf_card (h : TF G r T) (x : Fin n) :
    (keysOf (G := G) (r := r) (T := T) x).card ≤ 2 * Nat.log 2 n + 1 := by
  classical
  unfold keysOf
  refine (Finset.card_union_le _ _).trans ?_
  have h1 := Finset.card_union_le ({Sum.inl r} : Finset (PieceKey n m))
    ((lights (G := G) (T := T) x).image Sum.inr)
  have h2 := Finset.card_image_le (s := lights (G := G) (T := T) x) (f := (Sum.inr : Fin m → PieceKey n m))
  have h3 := Finset.card_image_le (s := lights (G := G) (T := T) x)
    (f := (fun l => (Sum.inl (G.head l) : PieceKey n m)))
  have h4 := lights_log h x
  simp only [Finset.card_singleton] at h1
  omega

theorem mem_keysOf (h : TF G r T) (x : Fin n) (key : PieceKey n m) (f : Fin m)
    (hf : f ∈ pieceEdges G r T key) (hfa : f ∈ anc (G := G) (T := T) x) :
    key ∈ keysOf (G := G) (r := r) (T := T) x := by
  classical
  unfold keysOf
  rcases key_meets h x key f hf hfa with rfl | ⟨l, hl, rfl⟩ | ⟨l, hl, rfl⟩
  · simp
  · simp only [Finset.mem_union, Finset.mem_image]; exact Or.inl (Or.inr ⟨l, hl, rfl⟩)
  · simp only [Finset.mem_union, Finset.mem_image]; exact Or.inr ⟨l, hl, rfl⟩

end Keys
end CS

open DirectedGlobalMincut.Sampling

open Classical in
theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (T : Finset (Fin m)) (hT : IsTree G r T)
    (x : Fin n) :
    (Finset.univ.filter (fun key => ∃ f ∈ pieceEdges G r T key,
      Relation.ReflTransGen (fun x y => ∃ a ∈ T, G.tail a = x ∧ G.head a = y) (G.head f) x)).card ≤
      2 * Nat.log 2 n + 1 := by
  have h := CS.tf_of hT
  refine le_trans (Finset.card_le_card ?_) (CS.keysOf_card h x)
  intro key hk
  rw [Finset.mem_filter] at hk
  obtain ⟨f, hf, hfx⟩ := hk.2
  exact CS.mem_keysOf h x key f hf (CS.mem_anc.2 ⟨CS.piece_sub key f hf, hfx⟩)
