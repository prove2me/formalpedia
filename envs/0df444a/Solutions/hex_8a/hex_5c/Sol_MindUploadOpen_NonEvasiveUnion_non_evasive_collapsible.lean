-- Prove2me | solution 1 for MindUploadOpen.NonEvasiveUnion.non_evasive_collapsible
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-13T18:06:59.851598+00:00
-- url     : https://prove2.me/submissions/18b38e8b-9ca1-4974-833d-36b0f24221a0

import Definitions.hex_f3.hex_87.Def_MOP_NonEvasiveUnion
import Mathlib.Data.Finset.Erase

open MindUploadOpen.ConvexCodes MindUploadOpen.SimplicialLift
open MindUploadOpen.AlexanderUnion MindUploadOpen.NonEvasiveUnion
set_option maxHeartbeats 500000

private def p2m_lift {n : ℕ} (v : Fin n) (D L : Code n) : Code n :=
  {t | t ∈ D ∨ v ∈ t ∧ t.erase v ∈ L}

private theorem p2m_erase_mono {n : ℕ} (v : Fin n) {s t : Finset (Fin n)} (h : s ⊆ t) :
    s.erase v ⊆ t.erase v :=
  fun _ ha => Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp ha).1, h (Finset.mem_erase.mp ha).2⟩

private theorem p2m_erase_ins {n : ℕ} {v : Fin n} {s : Finset (Fin n)} (h : v ∉ s) :
    (insert v s).erase v = s := by simp [h]

private theorem p2m_sub_erase {n : ℕ} {v : Fin n} {s t : Finset (Fin n)} (hn : v ∉ s)
    (h : s ⊆ t) : s ⊆ t.erase v :=
  fun _ ha => Finset.mem_erase.mpr ⟨fun he => hn (he ▸ ha), h ha⟩

private theorem p2m_lift_simplicial {n : ℕ} (v : Fin n) (D L : Code n)
    (hD : IsSimplicial D) (hL : IsSimplicial L) (hLD : L ⊆ D) :
    IsSimplicial (p2m_lift v D L) := by
  intro s hs t hts
  change s ∈ D ∨ v ∈ s ∧ s.erase v ∈ L at hs
  change t ∈ D ∨ v ∈ t ∧ t.erase v ∈ L
  rcases hs with hs | ⟨_, hs⟩
  · exact Or.inl (hD s hs t hts)
  · by_cases ht : v ∈ t
    · exact Or.inr ⟨ht, hL _ hs _ (p2m_erase_mono v hts)⟩
    · exact Or.inl (hD _ (hLD hs) _ (p2m_sub_erase ht hts))

private theorem p2m_lift_facet {n : ℕ} {v : Fin n} {D L : Code n}
    (hDv : ∀ t ∈ D, v ∉ t) (hLD : L ⊆ D) {s : Finset (Fin n)}
    (hsv : v ∉ s) :
    Facet (p2m_lift v D L) (insert v s) ↔ Facet L s := by
  have hin (t : Finset (Fin n)) (ht : t ∈ L) : insert v t ∈ p2m_lift v D L :=
    Or.inr ⟨Finset.mem_insert_self _ _, (p2m_erase_ins (hDv t (hLD ht))).symm ▸ ht⟩
  constructor
  · rintro ⟨hs, hmax⟩
    have hs' : s ∈ L := by
      rcases hs with hD | ⟨_,hL⟩
      · exact (hDv _ hD (Finset.mem_insert_self _ _)).elim
      · rwa [p2m_erase_ins hsv] at hL
    refine ⟨hs', fun t ht hst => ?_⟩
    have hi := hmax _ (hin t ht) (Finset.insert_subset_insert _ hst)
    simpa only [p2m_erase_ins (hDv t (hLD ht)), p2m_erase_ins hsv] using
      congrArg (fun u : Finset (Fin n) => u.erase v) hi
  · rintro ⟨hs, hmax⟩
    refine ⟨hin s hs, fun t ht hst => ?_⟩
    have hvt := hst (Finset.mem_insert_self v s)
    have hL : t.erase v ∈ L := by
      rcases ht with hD | ⟨_, hL⟩
      · exact (hDv t hD hvt).elim
      · exact hL
    have hs' : s ⊆ t.erase v := p2m_sub_erase hsv
      ((Finset.subset_insert v s).trans hst)
    have he := hmax _ hL hs'
    rw [← he, Finset.insert_erase hvt]

private theorem p2m_lift_step {n : ℕ} {v : Fin n} {D L L' : Code n}
    (hD : IsSimplicial D) (hDv : ∀ t ∈ D, v ∉ t) (hLD : L ⊆ D)
    (h : ElementaryCollapse L L') :
    ElementaryCollapse (p2m_lift v D L) (p2m_lift v D L') ∧ L' ⊆ D := by
  rcases h with ⟨hL,s,hs,rfl⟩
  have hsv := hDv s (hLD hs.1)
  have hiff {t : Finset (Fin n)} (ht : v ∉ t) :=
    p2m_lift_facet (v := v) hDv hLD ht
  refine ⟨⟨p2m_lift_simplicial v D L hD hL hLD, insert v s, ?_, ?_⟩,
    fun _ ht => hLD ht.1⟩
  · refine ⟨Or.inr ⟨Finset.mem_insert_self _ _, (p2m_erase_ins hsv).symm ▸ hs.1⟩,
      fun hf => hs.2.1 ((hiff hsv).mp hf), ?_⟩
    obtain ⟨t, ⟨ht, hst⟩, huniq⟩ := hs.2.2
    have htv := hDv t (hLD ht.1)
    refine ⟨insert v t, ⟨(hiff htv).mpr ht, Finset.insert_subset_insert _ hst⟩, ?_⟩
    rintro u ⟨hu, hsu⟩
    have hvu := hsu (Finset.mem_insert_self v s)
    have hu' : Facet (p2m_lift v D L) (insert v (u.erase v)) := by
      rwa [Finset.insert_erase hvu]
    have hfu := (hiff (Finset.notMem_erase v u)).mp hu'
    have hse := p2m_sub_erase hsv ((Finset.subset_insert v s).trans hsu)
    have he := huniq _ ⟨hfu, hse⟩
    rw [← he, Finset.insert_erase hvu]
  · ext t
    change (t ∈ D ∨ v ∈ t ∧ (t.erase v ∈ L ∧ ¬ s ⊆ t.erase v)) ↔
      (t ∈ D ∨ v ∈ t ∧ t.erase v ∈ L) ∧ ¬insert v s ⊆ t
    by_cases hvt : v ∈ t
    · have hn : t ∉ D := fun h => hDv t h hvt
      have he : insert v s ⊆ t ↔ s ⊆ t.erase v := by
        constructor
        · intro h
          exact p2m_sub_erase hsv ((Finset.subset_insert v s).trans h)
        · intro h
          exact Finset.insert_subset_iff.mpr ⟨hvt, h.trans (Finset.erase_subset _ _)⟩
      simp [hn, hvt, he]
    · have hn : ¬insert v s ⊆ t := fun h => hvt (h (Finset.mem_insert_self _ _))
      simp [hvt, hn]

private theorem p2m_lift_chain {n : ℕ} {v : Fin n} {D L L' : Code n}
    (hD : IsSimplicial D) (hDv : ∀ t ∈ D, v ∉ t) (hLD : L ⊆ D)
    (h : Collapses L L') :
    Collapses (p2m_lift v D L) (p2m_lift v D L') ∧ L' ⊆ D := by
  induction h with
  | refl => exact ⟨Relation.ReflTransGen.refl,hLD⟩
  | tail _ hs ih =>
    obtain ⟨ht, hsub⟩ := p2m_lift_step hD hDv ih.2 hs
    exact ⟨ih.1.tail ht, hsub⟩

private theorem p2m_point {n : ℕ} (v : Fin n) : Collapsible ({∅,{v}} : Code n) := by
  let K : Code n := {∅,{v}}
  have hm (s : Finset (Fin n)) : s ∈ K ↔ s = ∅ ∨ s = {v} := by simp [K]
  apply Relation.ReflTransGen.single
  refine ⟨?_, ∅, ?_, ?_⟩
  · intro s hs t hts
    apply (hm t).mpr
    rcases (hm s).mp hs with rfl | rfl
    · exact Or.inl (Finset.subset_empty.mp hts)
    · exact Finset.subset_singleton_iff.mp hts
  · have hnv : ({v} : Finset (Fin n)) ≠ ∅ := Finset.singleton_ne_empty _
    refine ⟨(hm ∅).mpr (Or.inl rfl), ?_, {v}, ⟨?_, Finset.empty_subset _⟩, ?_⟩
    · intro h
      exact hnv (h.2 _ ((hm _).mpr (Or.inr rfl)) (Finset.empty_subset _))
    · refine ⟨(hm _).mpr (Or.inr rfl), fun t ht hs => ?_⟩
      rcases (hm t).mp ht with rfl | rfl
      · exact (hnv (Finset.subset_empty.mp hs)).elim
      · rfl
    · rintro t ⟨h, _⟩
      rcases (hm t).mp h.1 with rfl | rfl
      · exact (hnv (h.2 _ ((hm _).mpr (Or.inr rfl)) (Finset.empty_subset _))).elim
      · rfl
  · ext t
    simp

theorem solution (n : ℕ) (V : Finset (Fin n)) (K : Code n) (_hV : V.Nonempty)
    (_hK : IsSimplicial K) (_hGround : ∀ s ∈ K, s ⊆ V)
    (hN : NonEvasive V K) : Collapsible K := by
  clear _hV _hK _hGround
  induction hN with
  | void => exact Relation.ReflTransGen.refl
  | point _ v _ => exact p2m_point v
  | branch V K v hv hK hG hC hL ihC ihL =>
    let D := costar K v
    let L := vertexLink K v
    have hD : IsSimplicial D := by
      intro s hs t hts
      exact ⟨hK s hs.1 t hts, fun ht => hs.2 (hts ht)⟩
    have hDv : ∀ t ∈ D, v ∉ t := fun _ ht => ht.2
    have hLD : L ⊆ D := fun _ ht => ⟨ht.1,ht.2.1⟩
    have he : p2m_lift v D L = K := by
      ext t
      change (t ∈ D ∨ v ∈ t ∧ t.erase v ∈ L) ↔ t ∈ K
      constructor
      · rintro (h | ⟨hv, h⟩)
        · exact h.1
        · have hi := h.2.2
          rwa [Finset.insert_erase hv] at hi
      · intro ht
        by_cases hv : v ∈ t
        · exact Or.inr ⟨hv, hK _ ht _ (Finset.erase_subset _ _),
            Finset.notMem_erase _ _, by rwa [Finset.insert_erase hv]⟩
        · exact Or.inl ⟨ht,hv⟩
    have h := (p2m_lift_chain hD hDv hLD ihL).1
    have h0 : p2m_lift v D ∅ = D := by
      ext t
      simp [p2m_lift]
    rw [he,h0] at h
    exact h.trans ihC
