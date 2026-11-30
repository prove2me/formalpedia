-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.lemma_3_1_integral_characterization
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:09:55.589848+00:00
-- url     : https://prove2.me/submissions/81895334-4f06-4a65-a955-7a7d0dcf6be1

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts

open Classical
open DirectedGlobalMincut.Sampling BasicPackArb.Main

namespace L31C

variable {n m : ℕ}

def Rel (G : Graph n m) (T : Finset (Fin m)) (x y : Fin n) : Prop :=
  ∃ a ∈ T, G.tail a = x ∧ G.head a = y

structure TP (G : Graph n m) (r : Fin n) (T : Finset (Fin m)) : Prop where
  sub : T ⊆ G.arcs
  noroot : ∀ a ∈ T, G.head a ≠ r
  uniq : ∀ v, v ≠ r → ∃! a, a ∈ T ∧ G.head a = v
  reach : ∀ v, Relation.ReflTransGen (Rel G T) r v

lemma tp_of {G : Graph n m} {r : Fin n} {T : Finset (Fin m)} (h : IsTree G r T) : TP G r T := by
  obtain ⟨A, hv, hr, ha⟩ := h
  subst hr ha
  refine ⟨A.arcs_subset, A.root_inDeg, fun v hv' => A.inDeg_one v (by simp [hv]) hv', fun v => ?_⟩
  exact A.reach v (by simp [hv])

variable {G : Graph n m} {r : Fin n} {T : Finset (Fin m)}

lemma TP.eq_of_head (h : TP G r T) {a b : Fin m} (ha : a ∈ T) (hb : b ∈ T)
    (hab : G.head a = G.head b) : a = b := by
  obtain ⟨c, _, hc⟩ := h.uniq (G.head a) (h.noroot a ha)
  exact (hc a ⟨ha, rfl⟩).trans (hc b ⟨hb, hab.symm⟩).symm

lemma TP.not_cyc (h : TP G r T) (x : Fin n) : ¬ Relation.TransGen (Rel G T) x x := by
  have key : ∀ x, Relation.TransGen (Rel G T) x x →
      x ≠ r ∧ ∃ a ∈ T, G.head a = x ∧ Relation.TransGen (Rel G T) (G.tail a) (G.tail a) := by
    intro x hx
    obtain ⟨y, hxy, a, ha, hay, hax⟩ := Relation.TransGen.tail'_iff.1 hx
    refine ⟨fun hxr => h.noroot a ha (hax.trans hxr), a, ha, hax, ?_⟩
    rw [hay]
    exact Relation.TransGen.head' ⟨a, ha, hay, hax⟩ hxy
  have : ∀ u, Relation.ReflTransGen (Rel G T) r u → ¬ Relation.TransGen (Rel G T) u u := by
    intro u hu
    induction hu with
    | refl => intro hc; exact (key r hc).1 rfl
    | @tail s t _ hst ih =>
      obtain ⟨a, ha, has, hat⟩ := hst
      intro hc
      obtain ⟨_, b, hb, hbt, hcb⟩ := key t hc
      have : a = b := h.eq_of_head ha hb (hat.trans hbt.symm)
      subst this
      rw [has] at hcb
      exact ih hcb
  exact this x (h.reach x)

lemma TP.antisymm (h : TP G r T) {x y : Fin n} (hxy : Relation.ReflTransGen (Rel G T) x y)
    (hyx : Relation.ReflTransGen (Rel G T) y x) : x = y := by
  by_contra hne
  rcases Relation.ReflTransGen.cases_head hxy with h1 | ⟨c, hxc, hcy⟩
  · exact hne h1
  · exact h.not_cyc x (Relation.TransGen.head' hxc (hcy.trans hyx))

def Sub (G : Graph n m) (T : Finset (Fin m)) (c u : Fin n) : Prop :=
  Relation.ReflTransGen (Rel G T) c u

lemma TP.not_sub_root (h : TP G r T) {c : Fin n} (hc : c ≠ r) : ¬ Sub G T c r := by
  intro hs
  rcases Relation.ReflTransGen.cases_tail hs with h1 | ⟨z, _, a, ha, _, har⟩
  · exact hc h1.symm
  · exact h.noroot a ha har

lemma TP.sub_step_iff (h : TP G r T) {f e : Fin m} (hf : f ∈ T) (he : e ∈ T) (hne : e ≠ f) :
    Sub G T (G.head f) (G.tail e) ↔ Sub G T (G.head f) (G.head e) := by
  constructor
  · intro hs; exact hs.tail ⟨e, he, rfl, rfl⟩
  · intro hs
    rcases Relation.ReflTransGen.cases_tail hs with h1 | ⟨z, hz, a, ha, haz, hae⟩
    · exact absurd (h.eq_of_head he hf h1) hne
    · have : a = e := h.eq_of_head ha he hae
      subst this
      rw [haz]; exact hz

lemma TP.ureach_sub (h : TP G r T) {f : Fin m} (hf : f ∈ T) {u v : Fin n}
    (huv : UndirectedReach G (T.erase f) u v) :
    (Sub G T (G.head f) u ↔ Sub G T (G.head f) v) := by
  induction huv with
  | refl => exact Iff.rfl
  | @tail s t _ hst ih =>
    obtain ⟨e, he, hst⟩ := hst
    have hne : e ≠ f := Finset.ne_of_mem_erase he
    have heT : e ∈ T := Finset.mem_of_mem_erase he
    have := h.sub_step_iff hf heT hne
    rcases hst with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [ih, ← h1, ← h2]; exact this
    · rw [ih, ← h1, ← h2]; exact this.symm

lemma TP.mem_path (h : TP G r T) {f e : Fin m} (hf : f ∈ T)
    (hsep : ¬ (Sub G T (G.head f) (G.tail e) ↔ Sub G T (G.head f) (G.head e))) :
    f ∈ pathEdges G T e := by
  classical
  unfold pathEdges
  rw [Finset.mem_filter]
  exact ⟨hf, fun hr => hsep (h.ureach_sub hf hr)⟩

lemma TP.card (h : TP G r T) : T.card = (Finset.univ.erase r).card := by
  apply Finset.card_bij (fun a _ => G.head a)
  · intro a ha; simp [h.noroot a ha]
  · intro a ha b hb hab; exact h.eq_of_head ha hb hab
  · intro v hv
    obtain ⟨a, ⟨ha, hav⟩, _⟩ := h.uniq v (Finset.ne_of_mem_erase hv)
    exact ⟨a, ha, hav⟩



lemma ureach_mono {A B : Finset (Fin m)} (hAB : A ⊆ B) {u v : Fin n}
    (h : UndirectedReach G A u v) : UndirectedReach G B u v := by
  unfold UndirectedReach at *
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hst ih =>
    obtain ⟨e, he, h⟩ := hst
    exact ih.tail ⟨e, hAB he, h⟩

lemma ureach_symm {A : Finset (Fin m)} {u v : Fin n}
    (h : UndirectedReach G A u v) : UndirectedReach G A v u := by
  unfold UndirectedReach at *
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hst ih =>
    obtain ⟨e, he, h⟩ := hst
    exact Relation.ReflTransGen.head ⟨e, he, h.symm⟩ ih

lemma ureach_trans {A : Finset (Fin m)} {u v w : Fin n}
    (h1 : UndirectedReach G A u v) (h2 : UndirectedReach G A v w) : UndirectedReach G A u w :=
  Relation.ReflTransGen.trans h1 h2


def IsTop (G : Graph n m) (r : Fin n) (T F : Finset (Fin m)) (z x : Fin n) : Prop :=
  (z = r ∨ ∃ f ∈ F, f ∈ T ∧ G.head f = z) ∧ Sub G T z x ∧
    ∀ f ∈ F, f ∈ T → Sub G T (G.head f) x → Sub G T (G.head f) z

lemma TP.top_unique (h : TP G r T) {F : Finset (Fin m)} {x z1 z2 : Fin n}
    (h1 : IsTop G r T F z1 x) (h2 : IsTop G r T F z2 x) : z1 = z2 := by
  have a : ∀ {z1 z2}, IsTop G r T F z1 x → IsTop G r T F z2 x → Sub G T z1 z2 := by
    intro z1 z2 h1 h2
    rcases h1.1 with rfl | ⟨f, hf, hfT, rfl⟩
    · exact h.reach z2
    · exact h2.2.2 f hf hfT h1.2.1
  exact h.antisymm (a h1 h2) (a h2 h1)

lemma TP.top_step (h : TP G r T) {F : Finset (Fin m)} {z s t : Fin n} {a : Fin m}
    (ha : a ∈ T) (haF : a ∉ F) (has : G.tail a = s) (hat : G.head a = t)
    (hz : IsTop G r T F z s) : IsTop G r T F z t := by
  refine ⟨hz.1, hz.2.1.tail ⟨a, ha, has, hat⟩, ?_⟩
  intro f hf hfT hs
  rcases Relation.ReflTransGen.cases_tail hs with h1 | ⟨w, hw, b, hb, hbw, hbt⟩
  · have : f = a := h.eq_of_head hfT ha (h1.symm.trans hat.symm)
    subst this; exact absurd hf haF
  · have : b = a := h.eq_of_head hb ha (hbt.trans hat.symm)
    subst this
    rw [has] at hbw
    rw [← hbw] at hw
    exact hz.2.2 f hf hfT hw

lemma TP.top_exists (h : TP G r T) (F : Finset (Fin m)) (x : Fin n) :
    ∃ z, IsTop G r T F z x ∧ UndirectedReach G (T \ F) x z := by
  classical
  have hx := h.reach x
  induction hx with
  | refl =>
    exact ⟨r, ⟨Or.inl rfl, Relation.ReflTransGen.refl, fun f _ _ hs => hs⟩,
      Relation.ReflTransGen.refl⟩
  | @tail s t _ hst ih =>
    obtain ⟨z, hz, hreach⟩ := ih
    obtain ⟨a, ha, has, hat⟩ := hst
    by_cases haF : a ∈ F
    · exact ⟨t, ⟨Or.inr ⟨a, haF, ha, hat⟩, Relation.ReflTransGen.refl, fun f _ _ hs => hs⟩,
        Relation.ReflTransGen.refl⟩
    · refine ⟨z, h.top_step ha haF has hat hz, ?_⟩
      have : UndirectedReach G (T \ F) t s :=
        Relation.ReflTransGen.single ⟨a, Finset.mem_sdiff.2 ⟨ha, haF⟩, Or.inr ⟨has, hat⟩⟩
      exact ureach_trans this hreach

lemma TP.self_top (h : TP G r T) {F : Finset (Fin m)} {z : Fin n}
    (hz : z = r ∨ ∃ f ∈ F, f ∈ T ∧ G.head f = z) : IsTop G r T F z z :=
  ⟨hz, Relation.ReflTransGen.refl, fun _ _ _ hs => hs⟩

lemma TP.top_of_reach (h : TP G r T) {F : Finset (Fin m)} {u v z : Fin n}
    (huv : UndirectedReach G (T \ F) u v) (hz : IsTop G r T F z u) : IsTop G r T F z v := by
  induction huv with
  | refl => exact hz
  | @tail s t _ hst ih =>
    obtain ⟨e, he, hst⟩ := hst
    rw [Finset.mem_sdiff] at he
    rcases hst with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h.top_step he.1 he.2 h1 h2 ih
    · obtain ⟨z', hz', _⟩ := h.top_exists F t
      have := h.top_step he.1 he.2 h1 h2 hz'
      rw [h.top_unique ih this]; exact hz'

theorem comp_count (hT : IsTree G r T) (F : Finset (Fin m)) (hF : F ⊆ T) :
    (Finset.univ.image (fun v => Finset.univ.filter (fun u => UndirectedReach G (T \ F) v u))).card
      = F.card + 1 := by
  classical
  have h := tp_of hT
  choose top htop hreach using h.top_exists F
  let C : Fin n → Finset (Fin n) := fun v => Finset.univ.filter (fun u => UndirectedReach G (T \ F) v u)
  have key : ∀ v w, C v = C w ↔ top v = top w := by
    intro v w
    constructor
    · intro hc
      have : w ∈ C v := by rw [hc]; simp [C]; exact Relation.ReflTransGen.refl
      simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact h.top_unique (h.top_of_reach this (htop v)) (htop w)
    · intro ht
      have hvw : UndirectedReach G (T \ F) v w :=
        ureach_trans (hreach v) (by rw [ht]; exact ureach_symm (hreach w))
      ext u
      simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hu => ureach_trans (ureach_symm hvw) hu, fun hu => ureach_trans hvw hu⟩
  let Z : Finset (Fin n) := insert r (F.image G.head)
  have himg : Finset.univ.image C = Z.image C := by
    ext c
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨v, rfl⟩
      refine ⟨top v, ?_, ?_⟩
      · rcases (htop v).1 with h1 | ⟨f, hf, _, h2⟩
        · rw [h1]; exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨f, hf, h2⟩)
      · rw [key]
        exact h.top_unique (htop (top v)) (h.self_top (htop v).1)
    · rintro ⟨z, _, rfl⟩; exact ⟨z, rfl⟩
  have hZ : ∀ z ∈ Z, z = r ∨ ∃ f ∈ F, f ∈ T ∧ G.head f = z := by
    intro z hz
    rcases Finset.mem_insert.1 hz with h1 | h1
    · exact Or.inl h1
    · obtain ⟨f, hf, h2⟩ := Finset.mem_image.1 h1
      exact Or.inr ⟨f, hf, hF hf, h2⟩
  rw [himg, Finset.card_image_of_injOn]
  · rw [Finset.card_insert_of_notMem, Finset.card_image_of_injOn]
    · intro a ha b hb hab
      exact h.eq_of_head (hF ha) (hF hb) hab
    · intro hr
      obtain ⟨f, hf, h2⟩ := Finset.mem_image.1 hr
      exact h.noroot f (hF hf) h2
  · intro z1 hz1 z2 hz2 hc
    have := (key z1 z2).1 hc
    have e1 := h.top_unique (htop z1) (h.self_top (hZ z1 hz1))
    have e2 := h.top_unique (htop z2) (h.self_top (hZ z2 hz2))
    rw [← e1, ← e2, this]

/-- Every vertex is joined in `T \ F` to its lowest ancestor that is the root or the head of an
arc of `F ∩ T`. -/
lemma TP.top (h : TP G r T) (F : Finset (Fin m)) (x : Fin n) :
    ∃ z, (z = r ∨ ∃ f ∈ F, f ∈ T ∧ G.head f = z) ∧ Sub G T z x ∧
      UndirectedReach G (T \ F) x z ∧
      ∀ f ∈ F, f ∈ T → Sub G T (G.head f) x → Sub G T (G.head f) z := by
  classical
  have hx := h.reach x
  induction hx with
  | refl =>
    refine ⟨r, Or.inl rfl, Relation.ReflTransGen.refl, Relation.ReflTransGen.refl, ?_⟩
    intro f _ _ hs; exact hs
  | @tail s t _ hst ih =>
    obtain ⟨z, hz, hzs, hreach, hlow⟩ := ih
    obtain ⟨a, ha, has, hat⟩ := hst
    by_cases haF : a ∈ F
    · refine ⟨t, Or.inr ⟨a, haF, ha, hat⟩, Relation.ReflTransGen.refl,
        Relation.ReflTransGen.refl, ?_⟩
      intro f _ _ hs; exact hs
    · refine ⟨z, hz, hzs.tail ⟨a, ha, has, hat⟩, ?_, ?_⟩
      · have : UndirectedReach G (T \ F) t s :=
          Relation.ReflTransGen.single ⟨a, Finset.mem_sdiff.2 ⟨ha, haF⟩, Or.inr ⟨has, hat⟩⟩
        exact ureach_trans this hreach
      · intro f hf hfT hs
        rcases Relation.ReflTransGen.cases_tail hs with h1 | ⟨w, hw, b, hb, hbw, hbt⟩
        · have : f = a := h.eq_of_head hfT ha (h1.symm.trans hat.symm)
          subst this; exact absurd hf haF
        · have : b = a := h.eq_of_head hb ha (hbt.trans hat.symm)
          subst this
          rw [has] at hbw
          rw [← hbw] at hw
          exact hlow f hf hfT hw

lemma TP.sub_of_top (h : TP G r T) (F : Finset (Fin m)) {u v z z' : Fin n}
    (hsep : ∀ f ∈ F, f ∈ T → (Sub G T (G.head f) u ↔ Sub G T (G.head f) v))
    (hz : z = r ∨ ∃ f ∈ F, f ∈ T ∧ G.head f = z) (hzu : Sub G T z u)
    (hlow : ∀ f ∈ F, f ∈ T → Sub G T (G.head f) v → Sub G T (G.head f) z') :
    Sub G T z z' := by
  rcases hz with rfl | ⟨f, hf, hfT, rfl⟩
  · exact h.reach z'
  · exact hlow f hf hfT ((hsep f hf hfT).1 hzu)

lemma TP.connect (h : TP G r T) (F : Finset (Fin m)) {u v : Fin n}
    (hsep : ∀ f ∈ F, f ∈ T → (Sub G T (G.head f) u ↔ Sub G T (G.head f) v)) :
    UndirectedReach G (T \ F) u v := by
  obtain ⟨z, hz, hzu, hru, hlu⟩ := h.top F u
  obtain ⟨z', hz', hzv, hrv, hlv⟩ := h.top F v
  have h1 := h.sub_of_top F hsep hz hzu hlv
  have hsep' : ∀ f ∈ F, f ∈ T → (Sub G T (G.head f) v ↔ Sub G T (G.head f) u) :=
    fun f hf hfT => (hsep f hf hfT).symm
  have h2 := h.sub_of_top F hsep' hz' hzv hlu
  have : z = z' := h.antisymm h1 h2
  subst this
  exact ureach_trans hru (ureach_symm hrv)

theorem cut_neighbors (hT : IsTree G r T) (F : Finset (Fin m)) (e : Fin m) :
    (∃ f ∈ F, f ∈ pathEdges G T e) ↔ ¬ UndirectedReach G (T \ F) (G.tail e) (G.head e) := by
  classical
  have h := tp_of hT
  constructor
  · rintro ⟨f, hf, hfp⟩ hr
    unfold pathEdges at hfp
    rw [Finset.mem_filter] at hfp
    apply hfp.2
    refine ureach_mono ?_ hr
    intro a ha
    rw [Finset.mem_sdiff] at ha
    exact Finset.mem_erase.2 ⟨fun hfa => ha.2 (hfa ▸ hf), ha.1⟩
  · intro hn
    by_contra hall
    push Not at hall
    apply hn
    apply h.connect F
    intro f hf hfT
    have hnp := hall f hf
    unfold pathEdges at hnp
    rw [Finset.mem_filter] at hnp
    push Not at hnp
    exact h.ureach_sub hfT (hnp hfT)



theorem charact (hT : IsTree G r T) (f : Fin m → ℕ) (hfE : ∑ e, f e = n - 1)
    (hcut : ∀ S, IsRootedCut r S →
      2 ≤ ∑ e ∈ G.enteringArcs S, ((if e ∈ T then 1 else 0) + f e)) :
    ∃ (R : Finset (Fin m)) (σ : {f // f ∈ T} → Fin m), R ⊆ G.arcs ∧ (∀ a ∈ R, G.head a ≠ r) ∧
      (∀ v, v ≠ r → ∃! a, a ∈ R ∧ G.head a = v) ∧ Function.Injective σ ∧
      (∀ g, σ g ∈ R ∧ g.1 ∈ pathEdges G T (σ g)) ∧ (∀ e ∈ R, ∃ g, σ g = e) ∧
      ∀ e, f e = if e ∈ R then 1 else 0 := by
  classical
  have h := tp_of hT
  -- tree arcs entering a cut with at most one tree arc force an f-arc
  have force : ∀ S, IsRootedCut r S → (T ∩ G.enteringArcs S).card ≤ 1 →
      ∃ e ∈ G.enteringArcs S, 1 ≤ f e := by
    intro S hS h1
    have h2 := hcut S hS
    rw [Finset.sum_add_distrib, Finset.sum_boole] at h2
    have e1 : (Finset.filter (fun e => e ∈ T) (G.enteringArcs S)) = T ∩ G.enteringArcs S := by
      ext e; simp [and_comm]
    rw [e1] at h2
    simp only [Nat.cast_id] at h2
    by_contra hn
    push Not at hn
    have : ∑ e ∈ G.enteringArcs S, f e = 0 :=
      Finset.sum_eq_zero (fun e he => by have := hn e he; omega)
    omega
  -- in-degree sums
  let A : Fin n → Finset (Fin m) := fun v => G.arcs.filter (fun e => G.head e = v)
  have hin1 : ∀ v, v ≠ r → 1 ≤ ∑ e ∈ A v, f e := by
    intro v hv
    have hS : IsRootedCut r {v} := ⟨Finset.singleton_nonempty v, by simpa using Ne.symm hv⟩
    have hc : (T ∩ G.enteringArcs {v}).card ≤ 1 := by
      obtain ⟨a, _, ha⟩ := h.uniq v hv
      apply Finset.card_le_one.2
      intro x hx y hy
      simp only [Finset.mem_inter, Digraph.enteringArcs, Finset.mem_filter,
        Finset.mem_singleton] at hx hy
      exact (ha x ⟨hx.1, hx.2.2.2⟩).trans (ha y ⟨hy.1, hy.2.2.2⟩).symm
    obtain ⟨e, he, hfe⟩ := force {v} hS hc
    simp only [Digraph.enteringArcs, Finset.mem_filter, Finset.mem_singleton] at he
    calc 1 ≤ f e := hfe
      _ ≤ ∑ e ∈ A v, f e := Finset.single_le_sum (fun _ _ => Nat.zero_le _)
          (Finset.mem_filter.2 ⟨he.1, he.2.2⟩)
  let s := G.arcs.filter (fun e => G.head e ≠ r)
  have hfib : ∑ v ∈ Finset.univ.erase r, ∑ e ∈ A v, f e = ∑ e ∈ s, f e := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := s) (t := Finset.univ.erase r) (g := G.head)]
    · apply Finset.sum_congr rfl
      intro v hv
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext e
      simp only [A, s, Finset.mem_filter]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2 ▸ Finset.ne_of_mem_erase hv⟩, h2⟩
      · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
    · intro e he
      simp only [s, Finset.mem_filter] at he
      exact Finset.mem_erase.2 ⟨he.2, Finset.mem_univ _⟩
  have hcardr : (Finset.univ.erase r).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hlow : n - 1 ≤ ∑ v ∈ Finset.univ.erase r, ∑ e ∈ A v, f e := by
    calc n - 1 = ∑ _v ∈ Finset.univ.erase r, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one, hcardr]
      _ ≤ _ := Finset.sum_le_sum (fun v hv => hin1 v (Finset.ne_of_mem_erase hv))
  have hs_le : ∑ e ∈ s, f e ≤ ∑ e, f e :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
  -- equalities
  have hAv : ∀ v, v ≠ r → ∑ e ∈ A v, f e = 1 := by
    have hsum : ∑ v ∈ Finset.univ.erase r, ∑ e ∈ A v, f e = ∑ _v ∈ Finset.univ.erase r, 1 := by
      rw [Finset.sum_const, smul_eq_mul, mul_one, hcardr]; omega
    have := (Finset.sum_eq_sum_iff_of_le (fun v hv => hin1 v (Finset.ne_of_mem_erase hv))).1 hsum.symm
    intro v hv
    exact (this v (Finset.mem_erase.2 ⟨hv, Finset.mem_univ _⟩)).symm
  have hoff : ∀ e, e ∉ s → f e = 0 := by
    intro e he
    have hsplit : ∑ e, f e = ∑ e ∈ s, f e + ∑ e ∈ Finset.univ \ s, f e := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ _)]
    have h0 : ∑ e ∈ Finset.univ \ s, f e = 0 := by omega
    exact (Finset.sum_eq_zero_iff.1 h0) e (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, he⟩)
  have hle1 : ∀ e, f e ≤ 1 := by
    intro e
    by_cases he : e ∈ s
    · simp only [s, Finset.mem_filter] at he
      rw [← hAv (G.head e) he.2]
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_filter.2 ⟨he.1, rfl⟩)
    · rw [hoff e he]; omega
  let R := Finset.univ.filter (fun e => f e = 1)
  have hfR : ∀ e, f e = if e ∈ R then 1 else 0 := by
    intro e
    simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with h1
    · exact h1
    · have := hle1 e; omega
  have hRs : ∀ e ∈ R, e ∈ s := by
    intro e he
    by_contra hn
    have := hoff e hn
    simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at he
    omega
  have hRsub : R ⊆ G.arcs := fun e he => (Finset.mem_filter.1 (hRs e he)).1
  have hRroot : ∀ a ∈ R, G.head a ≠ r := fun e he => (Finset.mem_filter.1 (hRs e he)).2
  have hRun : ∀ v, v ≠ r → ∃! a, a ∈ R ∧ G.head a = v := by
    intro v hv
    have h1 := hAv v hv
    have hex : ∃ e ∈ A v, f e = 1 := by
      by_contra hn
      push Not at hn
      have : ∑ e ∈ A v, f e = 0 :=
        Finset.sum_eq_zero (fun e he => by have := hle1 e; have := hn e he; omega)
      omega
    obtain ⟨e, he, hfe⟩ := hex
    have heA := Finset.mem_filter.1 he
    refine ⟨e, ⟨by simp [R, hfe], heA.2⟩, ?_⟩
    rintro e' ⟨he', hv'⟩
    by_contra hne
    have hfe' : f e' = 1 := by simpa [R] using he'
    have hpair : f e' + f e ≤ ∑ x ∈ A v, f x := by
      rw [← Finset.sum_pair hne]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_filter.2 ⟨hRsub he', hv'⟩
        · exact he
      · intro _ _ _; exact Nat.zero_le _
    omega
  -- Hall's condition via components of T \ F
  let t : {g // g ∈ T} → Finset (Fin m) := fun g => R.filter (fun e => g.1 ∈ pathEdges G T e)
  have hcond : ∀ S0 : Finset {g // g ∈ T}, S0.card ≤ (S0.biUnion t).card := by
    intro S0
    let F : Finset (Fin m) := S0.map (Function.Embedding.subtype _)
    have hFT : F ⊆ T := by
      intro x hx
      simp only [F, Finset.mem_map, Function.Embedding.subtype_apply] at hx
      obtain ⟨y, _, rfl⟩ := hx; exact y.2
    have hmemF : ∀ g : {g // g ∈ T}, g ∈ S0 → g.1 ∈ F := by
      intro g hg; simp only [F, Finset.mem_map, Function.Embedding.subtype_apply]; exact ⟨g, hg, rfl⟩
    choose top htop hreach using h.top_exists F
    have hZ_self : ∀ g : {g // g ∈ T}, g ∈ S0 → top (G.head g.1) = G.head g.1 := by
      intro g hg
      exact h.top_unique (htop _) (h.self_top (Or.inr ⟨g.1, hmemF g hg, g.2, rfl⟩))
    have htop_r : top r = r := h.top_unique (htop r) (h.self_top (Or.inl rfl))
    have hstep : ∀ a ∈ T, a ∉ F → top (G.tail a) = top (G.head a) := by
      intro a ha haF
      exact h.top_unique (h.top_step ha haF rfl rfl (htop (G.tail a))) (htop (G.head a))
    let C : {g // g ∈ T} → Finset (Fin n) := fun g => Finset.univ.filter (fun x => top x = G.head g.1)
    have hex : ∀ g ∈ S0, ∃ e ∈ G.enteringArcs (C g), 1 ≤ f e := by
      intro g hg
      apply force
      · refine ⟨⟨G.head g.1, by simp [C, hZ_self g hg]⟩, ?_⟩
        simp only [C, Finset.mem_filter, Finset.mem_univ, true_and, htop_r]
        exact fun h' => h.noroot g.1 g.2 h'.symm
      · apply Finset.card_le_one.2
        have key : ∀ a ∈ T ∩ G.enteringArcs (C g), a = g.1 := by
          intro a ha
          simp only [Finset.mem_inter, Digraph.enteringArcs, Finset.mem_filter, C,
            Finset.mem_univ, true_and] at ha
          obtain ⟨haT, _, ht, hh⟩ := ha
          by_cases haF : a ∈ F
          · have hs := h.top_unique (htop (G.head a)) (h.self_top (Or.inr ⟨a, haF, haT, rfl⟩))
            rw [hs] at hh
            exact h.eq_of_head haT g.2 hh
          · exact absurd (by rw [hstep a haT haF]; exact hh) ht
        intro x hx y hy
        rw [key x hx, key y hy]
    rcases S0.eq_empty_or_nonempty with h0 | ⟨g0, _⟩
    · simp [h0]
    have : Nonempty (Fin m) := ⟨g0.1⟩
    choose! E hEent hE1 using hex
    apply Finset.card_le_card_of_injOn E
    · intro g hg
      simp only [Finset.mem_coe] at hg
      have hent := hEent g hg
      simp only [Digraph.enteringArcs, Finset.mem_filter, C, Finset.mem_univ, true_and] at hent
      obtain ⟨_, ht, hh⟩ := hent
      have hER : E g ∈ R := by
        simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
        have := hle1 (E g); have := hE1 g hg; omega
      have hsep : ¬ UndirectedReach G (T \ F) (G.tail (E g)) (G.head (E g)) := by
        intro hr'
        apply ht
        rw [← hh]
        exact h.top_unique (h.top_of_reach hr' (htop _)) (htop _)
      obtain ⟨f', hf'F, hf'p⟩ := (cut_neighbors hT F (E g)).2 hsep
      simp only [F, Finset.mem_map, Function.Embedding.subtype_apply] at hf'F
      obtain ⟨g', hg', rfl⟩ := hf'F
      simp only [Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe]
      exact ⟨g', hg', Finset.mem_filter.2 ⟨hER, hf'p⟩⟩
    · intro g hg g' hg' hgg
      simp only [Finset.mem_coe] at hg hg'
      have h1 := hEent g hg
      have h2 := hEent g' hg'
      simp only [Digraph.enteringArcs, Finset.mem_filter, C, Finset.mem_univ, true_and] at h1 h2
      rw [hgg] at h1
      have := h1.2.2.symm.trans h2.2.2
      exact Subtype.ext (h.eq_of_head g.2 g'.2 this)
  obtain ⟨σ, hσ, hmem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).1 hcond
  have hm : ∀ g, σ g ∈ R ∧ g.1 ∈ pathEdges G T (σ g) := by
    intro g
    have := hmem g
    simp only [t, Finset.mem_filter] at this
    exact this
  have hRcard : R.card = (Finset.univ.erase r).card := by
    apply Finset.card_bij (fun a _ => G.head a)
    · intro a ha; simp [hRroot a ha]
    · intro a ha b hb hab
      obtain ⟨c, _, hc⟩ := hRun (G.head a) (hRroot a ha)
      exact (hc a ⟨ha, rfl⟩).trans (hc b ⟨hb, hab.symm⟩).symm
    · intro v hv
      obtain ⟨a, ⟨ha, hav⟩, _⟩ := hRun v (Finset.ne_of_mem_erase hv)
      exact ⟨a, ha, hav⟩
  have hsurj : ∀ e ∈ R, ∃ g, σ g = e := by
    have hsub : Finset.univ.image σ ⊆ R := by
      intro e he
      simp only [Finset.mem_image] at he
      obtain ⟨g, _, rfl⟩ := he
      exact (hm g).1
    have hc : R.card ≤ (Finset.univ.image σ).card := by
      rw [Finset.card_image_of_injective _ hσ, Finset.card_univ, Fintype.card_coe, h.card, hRcard]
    have := Finset.eq_of_subset_of_card_le hsub hc
    intro e he
    rw [← this] at he
    simp only [Finset.mem_image] at he
    obtain ⟨g, _, hg⟩ := he
    exact ⟨g, hg⟩
  exact ⟨R, σ, hRsub, hRroot, hRun, hσ, hm, hsurj, hfR⟩

end L31C

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (T : Finset (Fin m))
    (hT : IsTree G r T) (f : Fin m → ℕ) (hfE : ∑ e, f e = n - 1)
    (hcut : ∀ S, IsRootedCut r S →
      2 ≤ ∑ e ∈ G.enteringArcs S, ((if e ∈ T then 1 else 0) + f e)) :
    ∃ (R : Finset (Fin m)) (σ : {f // f ∈ T} → Fin m), R ⊆ G.arcs ∧ (∀ a ∈ R, G.head a ≠ r) ∧
      (∀ v, v ≠ r → ∃! a, a ∈ R ∧ G.head a = v) ∧ Function.Injective σ ∧
      (∀ g, σ g ∈ R ∧ g.1 ∈ pathEdges G T (σ g)) ∧ (∀ e ∈ R, ∃ g, σ g = e) ∧
      ∀ e, f e = if e ∈ R then 1 else 0 :=
  L31C.charact hT f hfE hcut
