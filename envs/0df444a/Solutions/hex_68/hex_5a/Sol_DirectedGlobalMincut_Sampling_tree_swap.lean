-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.tree_swap
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T07:12:35.530151+00:00
-- url     : https://prove2.me/submissions/75c2f998-31f9-4d48-ba00-f5662a17eb93

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts

namespace SW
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

end Path

section Swap
variable {n m : ℕ} {G : Graph n m} {r : Fin n} {T : Finset (Fin m)}

theorem undir_mono {T₁ T₂ : Finset (Fin m)} (hT : T₁ ⊆ T₂) {u v : Fin n}
    (h : UndirectedReach G T₁ u v) : UndirectedReach G T₂ u v := by
  unfold UndirectedReach at *
  exact Relation.ReflTransGen.mono (fun a b ⟨e, he, h'⟩ => ⟨e, hT he, h'⟩) _ _ h

theorem undir_arc' {T' : Finset (Fin m)} {e : Fin m} (he : e ∈ T') :
    UndirectedReach G T' (G.tail e) (G.head e) :=
  Relation.ReflTransGen.single ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩

theorem reach_root (h : TF G r T) {f : Fin m} (hf : f ∈ T) (x : Fin n) :
    (¬ Relation.ReflTransGen (st G T) (G.head f) x → UndirectedReach G (T.erase f) r x) ∧
    (Relation.ReflTransGen (st G T) (G.head f) x → UndirectedReach G (T.erase f) (G.head f) x) :=
  ⟨fun hn => st_ureach (avoid_out hf _ (h.reach _) hn), fun hd => st_ureach (avoid_in h hf _ hd)⟩

theorem preserve (h : TF G r T) {f e : Fin m} (hf : f ∈ T)
    (he : Relation.ReflTransGen (st G T) (G.head f) (G.tail e) ↔
      Relation.ReflTransGen (st G T) (G.head f) (G.head e)) {u v : Fin n}
    (huv : UndirectedReach G (insert e (T.erase f)) u v) :
    (Relation.ReflTransGen (st G T) (G.head f) u ↔ Relation.ReflTransGen (st G T) (G.head f) v) := by
  induction huv with
  | refl => exact Iff.rfl
  | @tail s t _ hst ih =>
    obtain ⟨a, ha, hst⟩ := hst
    have step : Relation.ReflTransGen (st G T) (G.head f) (G.tail a) ↔
        Relation.ReflTransGen (st G T) (G.head f) (G.head a) := by
      rcases Finset.mem_insert.1 ha with rfl | ha'
      · exact he
      · exact ureach_sub h hf (undir_arc' ha')
    rcases hst with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · subst h1; subst h2; exact ih.trans step
    · subst h1; subst h2; exact ih.trans step.symm

theorem swap (hT : IsTree G r T) (e f : Fin m) (hf : f ∈ T) :
    (∀ u v, UndirectedReach G (insert e (T.erase f)) u v) ↔ f ∈ pathEdges G T e := by
  have h := tf_of hT
  have hsub : T.erase f ⊆ insert e (T.erase f) := Finset.subset_insert _ _
  rw [path_iff h]
  constructor
  · intro hall
    refine ⟨hf, fun hiff => ?_⟩
    have := (preserve h hf hiff (hall (G.head f) (G.tail f))).1 Relation.ReflTransGen.refl
    exact acyc h _ (Relation.TransGen.tail' this ⟨f, hf, rfl, rfl⟩)
  · rintro ⟨_, hn⟩
    have hrf : UndirectedReach G (insert e (T.erase f)) r (G.head f) := by
      have heT : UndirectedReach G (insert e (T.erase f)) (G.tail e) (G.head e) :=
        undir_arc' (Finset.mem_insert_self _ _)
      by_cases ht : Relation.ReflTransGen (st G T) (G.head f) (G.tail e)
      · have hh : ¬ Relation.ReflTransGen (st G T) (G.head f) (G.head e) :=
          fun hc => hn ⟨fun _ => hc, fun _ => ht⟩
        have a1 := undir_mono hsub ((reach_root h hf _).1 hh)
        have a2 := undir_mono hsub ((reach_root h hf _).2 ht)
        exact a1.trans ((undir_symm' heT).trans (undir_symm' a2))
      · have hh : Relation.ReflTransGen (st G T) (G.head f) (G.head e) := by
          by_contra hc; exact hn ⟨fun h1 => absurd h1 ht, fun h1 => absurd h1 hc⟩
        have a1 := undir_mono hsub ((reach_root h hf _).1 ht)
        have a2 := undir_mono hsub ((reach_root h hf _).2 hh)
        exact a1.trans (heT.trans (undir_symm' a2))
    have hx : ∀ x, UndirectedReach G (insert e (T.erase f)) r x := by
      intro x
      by_cases hd : Relation.ReflTransGen (st G T) (G.head f) x
      · exact hrf.trans (undir_mono hsub ((reach_root h hf _).2 hd))
      · exact undir_mono hsub ((reach_root h hf _).1 hd)
    intro u v
    exact (undir_symm' (hx u)).trans (hx v)

end Swap
end SW

theorem solution {n m : ℕ} (G : DirectedGlobalMincut.Sampling.Graph n m) (r : Fin n)
    (T : Finset (Fin m)) (hT : DirectedGlobalMincut.Sampling.IsTree G r T) (e f : Fin m)
    (hf : f ∈ T) (_he : e ∉ T) :
    (∀ u v, DirectedGlobalMincut.Sampling.UndirectedReach G (insert e (T.erase f)) u v) ↔
      f ∈ DirectedGlobalMincut.Sampling.pathEdges G T e :=
  SW.swap hT e f hf
