-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.swap_bijection_spanning_tree
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:18:59.10116+00:00
-- url     : https://prove2.me/submissions/5aee0ee7-8ede-413a-aea9-8775266a3676

import Mathlib
import Theorems.hex_ed.hex_ce.Thm_DirectedGlobalMincut_Sampling_hall_condition_connected

open DirectedGlobalMincut.Sampling BasicPackArb.Main

namespace HB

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



theorem bij (hT : IsTree G r T) (R : Finset (Fin m))
    (hR : ∀ u v, UndirectedReach G R u v) (hRc : R.card + 1 = n) :
    ∃ σ : {f // f ∈ T} → Fin m, Function.Injective σ ∧
      (∀ f, σ f ∈ R ∧ f.1 ∈ pathEdges G T (σ f)) ∧ ∀ e ∈ R, ∃ f, σ f = e := by
  classical
  have h := tp_of hT
  let t : {f // f ∈ T} → Finset (Fin m) := fun f => R.filter (fun e => f.1 ∈ pathEdges G T e)
  have hcond : ∀ s : Finset {f // f ∈ T}, s.card ≤ (s.biUnion t).card := by
    intro s
    have hc := hall_condition_connected G r T R hT hR (s.map (Function.Embedding.subtype _))
      (by intro f hf; simp only [Finset.mem_map, Function.Embedding.subtype_apply] at hf
          obtain ⟨x, _, rfl⟩ := hf; exact x.2)
    rw [Finset.card_map] at hc
    refine hc.trans (Finset.card_le_card ?_)
    intro e he
    simp only [Finset.mem_filter, Finset.mem_map, Function.Embedding.subtype_apply] at he
    obtain ⟨heR, f, ⟨x, hx, rfl⟩, hfe⟩ := he
    simp only [Finset.mem_biUnion, t, Finset.mem_filter]
    exact ⟨x, hx, heR, hfe⟩
  obtain ⟨σ, hσ, hmem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).1 hcond
  have hm : ∀ f, σ f ∈ R ∧ f.1 ∈ pathEdges G T (σ f) := by
    intro f
    have := hmem f
    simp only [t, Finset.mem_filter] at this
    exact this
  refine ⟨σ, hσ, hm, ?_⟩
  have hsub : Finset.univ.image σ ⊆ R := by
    intro e he
    simp only [Finset.mem_image] at he
    obtain ⟨f, _, rfl⟩ := he
    exact (hm f).1
  have hcard : R.card ≤ (Finset.univ.image σ).card := by
    rw [Finset.card_image_of_injective _ hσ, Finset.card_univ, Fintype.card_coe, h.card]
    rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin]
    omega
  have := Finset.eq_of_subset_of_card_le hsub hcard
  intro e he
  rw [← this] at he
  simp only [Finset.mem_image] at he
  obtain ⟨f, _, hf⟩ := he
  exact ⟨f, hf⟩

end HB

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (T R : Finset (Fin m))
    (hT : IsTree G r T) (hR : ∀ u v, UndirectedReach G R u v) (hRc : R.card + 1 = n) :
    ∃ σ : {f // f ∈ T} → Fin m, Function.Injective σ ∧
      (∀ f, σ f ∈ R ∧ f.1 ∈ pathEdges G T (σ f)) ∧ ∀ e ∈ R, ∃ f, σ f = e :=
  HB.bij hT R hR hRc
