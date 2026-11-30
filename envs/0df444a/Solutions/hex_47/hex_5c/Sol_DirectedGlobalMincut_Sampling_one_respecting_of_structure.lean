-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.one_respecting_of_structure
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T09:19:10.353053+00:00
-- url     : https://prove2.me/submissions/375b50e9-b641-4530-b191-9faae0423469

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts

namespace OC
open DirectedGlobalMincut.Sampling BasicPackArb.Main

section OCS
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

end OCS

theorem oc {n m : ℕ} (G : Graph n m) (r : Fin n) (T : Finset (Fin m)) (hT : IsTree G r T)
    (e : Fin m) (heT : e ∈ T) (S : Finset (Fin n)) (heS : G.head e ∈ S)
    (hsub : ∀ x ∈ S, Relation.ReflTransGen (st G T) (G.head e) x)
    (hcl : ∀ a ∈ T, a ≠ e → G.head a ∈ S → G.tail a ∈ S) :
    IsRootedCut r S ∧ T ∩ G.enteringArcs S = {e} := by
  classical
  have h := tf_of hT
  have hrS : r ∉ S := by
    intro hr
    have hp := hsub r hr
    rcases Relation.ReflTransGen.cases_tail hp with h0 | ⟨c, _, a, ha, _, hh⟩
    · exact h.root e heT h0.symm
    · exact h.root a ha hh
  have htail : G.tail e ∉ S := by
    intro ht
    have hp := hsub _ ht
    exact acyc h (G.head e) (Relation.TransGen.tail'_iff.2 ⟨_, hp, ⟨e, heT, rfl, rfl⟩⟩)
  refine ⟨⟨⟨_, heS⟩, hrS⟩, ?_⟩
  ext a
  simp only [Finset.mem_inter, Finset.mem_singleton, Digraph.enteringArcs, Finset.mem_filter]
  constructor
  · rintro ⟨haT, _, h1, h2⟩
    by_contra hne
    exact h1 (hcl a haT hne h2)
  · rintro rfl
    exact ⟨heT, h.sub heT, htail, heS⟩

end OC

open DirectedGlobalMincut.Sampling BasicPackArb.Main

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (T : Finset (Fin m)) (hT : IsTree G r T)
    (e : Fin m) (heT : e ∈ T) (S : Finset (Fin n)) (heS : G.head e ∈ S)
    (hsub : ∀ x ∈ S, Relation.ReflTransGen (fun x y => ∃ a ∈ T, G.tail a = x ∧ G.head a = y)
      (G.head e) x)
    (hcl : ∀ a ∈ T, a ≠ e → G.head a ∈ S → G.tail a ∈ S) :
    IsRootedCut r S ∧ T ∩ G.enteringArcs S = {e} :=
  OC.oc G r T hT e heT S heS hsub hcl
