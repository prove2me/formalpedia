-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.swap_structure_not_arborescence
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:11:59.915467+00:00
-- url     : https://prove2.me/submissions/461e348e-82c9-4cc6-a800-cd69afd47d86

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts

open DirectedGlobalMincut.Sampling BasicPackArb.Main

namespace SNA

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


lemma entering' {R : Finset (Fin m)} (p : Fin n → Prop) {x y : Fin n}
    (hxy : Relation.ReflTransGen (Rel G R) x y) (hx : ¬ p x) (hy : p y) :
    ∃ a ∈ R, ¬ p (G.tail a) ∧ p (G.head a) := by
  induction hxy with
  | refl => exact absurd hy hx
  | @tail s t _ hst ih =>
    by_cases hs : p s
    · exact ih hs
    · obtain ⟨a, ha, has, hat⟩ := hst
      exact ⟨a, ha, by rw [has]; exact hs, by rw [hat]; exact hy⟩

def tl : Fin 6 → Fin 4 := ![0, 0, 0, 1, 2, 3]
def hd : Fin 6 → Fin 4 := ![1, 2, 3, 2, 3, 1]
def GG : DirectedGlobalMincut.Sampling.Graph 4 6 := ⟨tl, hd, Finset.univ⟩
def TT : Finset (Fin 6) := {0, 1, 2}
def RR : Finset (Fin 6) := {3, 4, 5}

lemma treeT : IsTree GG 0 TT :=
  ⟨{ verts := Finset.univ, arcs := TT, root := 0,
     arcs_subset := fun a _ => Finset.mem_univ a,
     tail_mem := fun a _ => Finset.mem_univ _,
     head_mem := fun a _ => Finset.mem_univ _,
     root_mem := Finset.mem_univ _,
     root_inDeg := by decide,
     inDeg_one := by
       intro v _ hv
       fin_cases v
       · exact absurd rfl hv
       · exact ⟨0, by decide, fun a ha => by revert a; decide⟩
       · exact ⟨1, by decide, fun a ha => by revert a; decide⟩
       · exact ⟨2, by decide, fun a ha => by revert a; decide⟩
     reach := by
       intro v _
       fin_cases v
       · exact Relation.ReflTransGen.refl
       · exact Relation.ReflTransGen.single ⟨0, by decide, rfl, rfl⟩
       · exact Relation.ReflTransGen.single ⟨1, by decide, rfl, rfl⟩
       · exact Relation.ReflTransGen.single ⟨2, by decide, rfl, rfl⟩ }, rfl, rfl, rfl⟩

lemma sub_leaf {y x : Fin 4} (hy : y ≠ 0) (h : Sub GG TT y x) : x = y := by
  rcases Relation.ReflTransGen.cases_head h with h1 | ⟨z, ⟨a, ha, hat, _⟩, _⟩
  · exact h1.symm
  · have htl : ∀ a ∈ TT, GG.tail a = 0 := by decide
    exact absurd (hat.symm.trans (htl a ha)) hy

lemma mem_path_of {f e : Fin 6} (hf : f ∈ TT) (hfne : GG.head f ≠ 0)
    (hsep : GG.head e = GG.head f ∨ GG.tail e = GG.head f)
    (hne : GG.tail e ≠ GG.head e) : f ∈ pathEdges GG TT e := by
  apply (tp_of treeT).mem_path hf
  intro hiff
  rcases hsep with h1 | h1
  · have := sub_leaf hfne (hiff.2 (by rw [h1]; exact Relation.ReflTransGen.refl))
    exact hne (this.trans h1.symm)
  · have := sub_leaf hfne (hiff.1 (by rw [h1]; exact Relation.ReflTransGen.refl))
    exact hne (h1.trans this.symm)

def sig (f : {f // f ∈ TT}) : Fin 6 := if f.1 = 0 then 5 else if f.1 = 1 then 3 else 4

theorem example' : ∃ (G : DirectedGlobalMincut.Sampling.Graph 4 6) (T R : Finset (Fin 6))
      (σ : {f // f ∈ T} → Fin 6),
      IsTree G 0 T ∧ R ⊆ G.arcs ∧ (∀ a ∈ R, G.head a ≠ 0) ∧
      (∀ v, v ≠ 0 → ∃! a, a ∈ R ∧ G.head a = v) ∧ Function.Injective σ ∧
      (∀ f, σ f ∈ R ∧ f.1 ∈ pathEdges G T (σ f)) ∧ (∀ e ∈ R, ∃ f, σ f = e) ∧
      Disjoint T R ∧ ¬ IsTree G 0 R := by
  refine ⟨GG, TT, RR, sig, treeT, fun a _ => Finset.mem_univ a, by decide, ?_, ?_, ?_, ?_,
    by decide, ?_⟩
  · intro v hv
    fin_cases v
    · exact absurd rfl hv
    · exact ⟨5, by decide, fun a ha => by revert a; decide⟩
    · exact ⟨3, by decide, fun a ha => by revert a; decide⟩
    · exact ⟨4, by decide, fun a ha => by revert a; decide⟩
  · rintro ⟨f, hf⟩ ⟨g, hg⟩ h
    simp only [TT, Finset.mem_insert, Finset.mem_singleton] at hf hg
    apply Subtype.ext
    simp only [sig] at h
    rcases hf with rfl | rfl | rfl <;> rcases hg with rfl | rfl | rfl <;> simp_all <;> decide
  · rintro ⟨f, hf⟩
    have hf' := hf
    simp only [TT, Finset.mem_insert, Finset.mem_singleton] at hf'
    rcases hf' with rfl | rfl | rfl
    · show (5 : Fin 6) ∈ RR ∧ (0 : Fin 6) ∈ pathEdges GG TT 5
      exact ⟨by decide, mem_path_of (by decide) (by decide) (Or.inl rfl) (by decide)⟩
    · show (3 : Fin 6) ∈ RR ∧ (1 : Fin 6) ∈ pathEdges GG TT 3
      exact ⟨by decide, mem_path_of (by decide) (by decide) (Or.inl rfl) (by decide)⟩
    · show (4 : Fin 6) ∈ RR ∧ (2 : Fin 6) ∈ pathEdges GG TT 4
      exact ⟨by decide, mem_path_of (by decide) (by decide) (Or.inl rfl) (by decide)⟩
  · intro e he
    simp only [RR, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · exact ⟨⟨1, by decide⟩, rfl⟩
    · exact ⟨⟨2, by decide⟩, rfl⟩
    · exact ⟨⟨0, by decide⟩, rfl⟩
  · intro hR
    have h := tp_of hR
    obtain ⟨a, ha, h1, h2⟩ := entering' (G := GG) (R := RR) (fun x => x ≠ 0)
      (h.reach 1) (by simp) (by decide)
    apply h1
    revert a; decide

end SNA

theorem solution : ∃ (G : DirectedGlobalMincut.Sampling.Graph 4 6) (T R : Finset (Fin 6))
      (σ : {f // f ∈ T} → Fin 6),
      IsTree G 0 T ∧ R ⊆ G.arcs ∧ (∀ a ∈ R, G.head a ≠ 0) ∧
      (∀ v, v ≠ 0 → ∃! a, a ∈ R ∧ G.head a = v) ∧ Function.Injective σ ∧
      (∀ f, σ f ∈ R ∧ f.1 ∈ pathEdges G T (σ f)) ∧ (∀ e ∈ R, ∃ f, σ f = e) ∧
      Disjoint T R ∧ ¬ IsTree G 0 R :=
  SNA.example'
