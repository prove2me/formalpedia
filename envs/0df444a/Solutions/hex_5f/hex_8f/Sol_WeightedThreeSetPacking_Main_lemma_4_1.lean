-- Prove2me | solution 1 for WeightedThreeSetPacking.Main.lemma_4_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:50:47.811687+00:00
-- url     : https://prove2.me/submissions/c052af47-13c6-4c7c-8f9b-bd2494f334ce

import Definitions.hex_23.hex_fa.Def_WeightedThreeSetPacking_Main_Cover

open WeightedThreeSetPacking.Main
open scoped BigOperators

namespace L41Aux

variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

theorem mem_neighbors' (D : Analysis V) (X Y : Finset V) (y : V) :
    y ∈ neighbors D X Y ↔ y ∈ Y ∧ (y ∈ X ∨ ∃ x ∈ X, D.graph.Adj x y) := by
  classical
  unfold neighbors; simp only [Finset.mem_filter]

theorem mem_neighbors_single (D : Analysis V) (o : V) (Y : Finset V) (y : V) :
    y ∈ neighbors D {o} Y ↔ y ∈ Y ∧ (y = o ∨ D.graph.Adj o y) := by
  rw [mem_neighbors']; simp

theorem mem_claw' (D : Analysis V) (v o : V) :
    o ∈ claw D v ↔ o ∈ D.O ∧ D.center o = v := by
  classical
  unfold claw; simp only [Finset.mem_filter]

open Classical in
noncomputable def liftCenter (D : Analysis V) (E : Analysis W) (p : W → V) (x : W) : W :=
  if p x = D.center (p x) then x else
    if h : ∃ y, E.graph.Adj x y ∧ p y = D.center (p x) then h.choose else x

end L41Aux

open L41Aux

theorem solution {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (D : Analysis V) (E : Analysis W) (hvalid : ValidAnalysis D)
    (p : W → V) (M : ℕ) (hcover : SheetCover D E p M) :
    ∃ pi : W → W, let L := withCenter E pi
      (∀ o ∈ L.O, pi o ∈ neighbors L {o} L.A ∧
        ∀ v ∈ neighbors L {o} L.A, L.w v ≤ L.w (pi o)) ∧
      (∀ v ∈ L.A,
        Set.BijOn p (claw L v : Set W) (claw D (p v) : Set V) ∧
        (∀ o ∈ claw L v, L.w o = D.w (p o)) ∧
        (neighbors L (claw L v) L.A).image p = neighbors D (claw D (p v)) D.A ∧
        mass D (neighbors D (claw D (p v)) D.A) ≤
          mass L (neighbors L (claw L v) L.A) ∧
        residual L v ≤ residual D (p v)) ∧
      (∀ o ∈ L.O \ L.A,
        Set.BijOn p {v | v ∈ L.A ∧ L.graph.Adj o v}
          {v | v ∈ D.A ∧ D.graph.Adj (p o) v} ∧
        (neighbors L {o} L.A).card ≤ 3 ∧
        (neighbors L {o} (L.A \ {pi o})).card ≤ 2) ∧
      (∀ J ⊆ L.A, (∑ v ∈ J, residual L v) ≤ (M : ℝ) * residualTotal D) := by
  classical
  obtain ⟨hM, hfib, hw, hA, hO, hb⟩ := hcover
  obtain ⟨hpos, hindA, hindO, hdegO, hdegA, hcen⟩ := hvalid
  set pi := liftCenter D E p with hpi
  -- center facts
  have cen : ∀ o ∈ D.O, D.center o ∈ D.A ∧ (D.center o = o ∨ D.graph.Adj o (D.center o)) := by
    intro o ho
    have := (hcen o ho).1
    rw [mem_neighbors_single] at this
    exact this
  -- properties of the lift
  have lift_eq : ∀ x, p x = D.center (p x) → pi x = x := by
    intro x hx; show liftCenter D E p x = x; unfold liftCenter; rw [if_pos hx]
  have lift_adj : ∀ x ∈ E.O, p x ≠ D.center (p x) →
      E.graph.Adj x (pi x) ∧ p (pi x) = D.center (p x) := by
    intro x hx hne
    have hxO : p x ∈ D.O := (hO x).1 hx
    have hadj : D.graph.Adj (p x) (D.center (p x)) :=
      ((cen _ hxO).2.resolve_left (Ne.symm hne))
    have hex : ∃ y, E.graph.Adj x y ∧ p y = D.center (p x) := by
      obtain ⟨y, hy, hpy⟩ := (hb x).2.2 (show D.center (p x) ∈ {v | D.graph.Adj (p x) v} from hadj)
      exact ⟨y, hy, hpy⟩
    have : pi x = hex.choose := by
      show liftCenter D E p x = _; unfold liftCenter; rw [if_neg hne, dif_pos hex]
    rw [this]; exact hex.choose_spec
  have p_lift : ∀ x ∈ E.O, p (pi x) = D.center (p x) := by
    intro x hx
    by_cases h : p x = D.center (p x)
    · rw [lift_eq x h]; exact h
    · exact (lift_adj x hx h).2
  have lift_A : ∀ x ∈ E.O, pi x ∈ E.A := by
    intro x hx; rw [hA, p_lift x hx]; exact (cen _ ((hO x).1 hx)).1
  have lift_or : ∀ x ∈ E.O, pi x = x ∨ E.graph.Adj x (pi x) := by
    intro x hx
    by_cases h : p x = D.center (p x)
    · exact Or.inl (lift_eq x h)
    · exact Or.inr (lift_adj x hx h).1
  -- uniqueness
  have lift_unique : ∀ x ∈ E.O, ∀ y, (y = x ∨ E.graph.Adj x y) → p y = D.center (p x) →
      y = pi x := by
    intro x hx y hy hpy
    by_cases h : p x = D.center (p x)
    · rw [lift_eq x h]
      rcases hy with hy | hy
      · exact hy
      · exfalso
        have : D.graph.Adj (p x) (p y) := (hb x).1 hy
        rw [hpy, ← h] at this
        exact this.ne rfl
    · rcases hy with hy | hy
      · exact absurd (hy ▸ hpy) h
      · exact (hb x).2.1 hy (lift_adj x hx h).1 (by rw [hpy, (lift_adj x hx h).2])
  -- membership lemmas for L
  have memClawL : ∀ v o, o ∈ claw (withCenter E pi) v ↔ o ∈ E.O ∧ pi o = v := by
    intro v o; rw [mem_claw']; rfl
  have memNbL : ∀ X Y y, y ∈ neighbors (withCenter E pi) X Y ↔
      y ∈ Y ∧ (y ∈ X ∨ ∃ x ∈ X, E.graph.Adj x y) := by
    intro X Y y; rw [mem_neighbors']; rfl
  have massL : ∀ X, mass (withCenter E pi) X = ∑ x ∈ X, D.w (p x) := by
    intro X; unfold mass; exact Finset.sum_congr rfl (fun x _ => hw x)
  -- claw bijection
  have clawBij : ∀ v ∈ E.A, Set.BijOn p (claw (withCenter E pi) v : Set W) (claw D (p v) : Set V) := by
    intro v hv
    refine ⟨?_, ?_, ?_⟩
    · intro o ho
      rw [Finset.mem_coe, memClawL] at ho
      rw [Finset.mem_coe, mem_claw']
      exact ⟨(hO o).1 ho.1, by rw [← p_lift o ho.1, ho.2]⟩
    · intro o1 h1 o2 h2 heq
      rw [Finset.mem_coe, memClawL] at h1 h2
      by_cases hc : p o1 = D.center (p o1)
      · have e1 : o1 = v := by rw [← lift_eq o1 hc]; exact h1.2
        have hc2 : p o2 = D.center (p o2) := by rw [← heq]; exact hc
        have e2 : o2 = v := by rw [← lift_eq o2 hc2]; exact h2.2
        rw [e1, e2]
      · have hc2 : p o2 ≠ D.center (p o2) := by rw [← heq]; exact hc
        have a1 := (lift_adj o1 h1.1 hc).1
        have a2 := (lift_adj o2 h2.1 hc2).1
        rw [h1.2] at a1; rw [h2.2] at a2
        exact (hb v).2.1 (show o1 ∈ {y | E.graph.Adj v y} from a1.symm)
          (show o2 ∈ {y | E.graph.Adj v y} from a2.symm) heq
    · intro o ho
      rw [Finset.mem_coe, mem_claw'] at ho
      obtain ⟨hoO, hco⟩ := ho
      rcases (cen o hoO).2 with h | h
      · -- common vertex
        refine ⟨v, ?_, ?_⟩
        · rw [Finset.mem_coe, memClawL]
          have hpv : p v = o := by rw [← hco, h]
          refine ⟨(hO v).2 (hpv ▸ hoO), lift_eq v ?_⟩
          rw [hpv, h]
        · rw [← hco, h]
      · rw [hco] at h
        obtain ⟨y, hy, hpy⟩ := (hb v).2.2 (show o ∈ {u | D.graph.Adj (p v) u} from h.symm)
        refine ⟨y, ?_, hpy⟩
        have hyO : y ∈ E.O := (hO y).2 (hpy ▸ hoO)
        rw [Finset.mem_coe, memClawL]
        refine ⟨hyO, ?_⟩
        symm
        apply lift_unique y hyO v (Or.inr hy.symm)
        rw [hpy, hco]
  -- neighborhood image
  have nbImage : ∀ v ∈ E.A, (neighbors (withCenter E pi) (claw (withCenter E pi) v) E.A).image p =
      neighbors D (claw D (p v)) D.A := by
    intro v hv
    have hB := clawBij v hv
    ext y
    rw [Finset.mem_image, mem_neighbors']
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [memNbL] at hx
      refine ⟨(hA x).1 hx.1, ?_⟩
      rcases hx.2 with h | ⟨z, hz, hzx⟩
      · exact Or.inl (hB.1 (Finset.mem_coe.2 h))
      · exact Or.inr ⟨p z, hB.1 (Finset.mem_coe.2 hz), (hb z).1 hzx⟩
    · rintro ⟨hyA, h | ⟨z, hz, hzy⟩⟩
      · obtain ⟨x, hx, rfl⟩ := hB.2.2 (Finset.mem_coe.2 h)
        refine ⟨x, ?_, rfl⟩
        rw [memNbL]; exact ⟨(hA x).2 hyA, Or.inl hx⟩
      · obtain ⟨x, hx, rfl⟩ := hB.2.2 (Finset.mem_coe.2 hz)
        obtain ⟨y', hy', rfl⟩ := (hb x).2.2 (show y ∈ {u | D.graph.Adj (p x) u} from hzy)
        refine ⟨y', ?_, rfl⟩
        rw [memNbL]; exact ⟨(hA y').2 hyA, Or.inr ⟨x, hx, hy'⟩⟩
  have massNb : ∀ v ∈ E.A, mass D (neighbors D (claw D (p v)) D.A) ≤
      mass (withCenter E pi) (neighbors (withCenter E pi) (claw (withCenter E pi) v) E.A) := by
    intro v hv
    rw [← nbImage v hv, massL]
    unfold mass
    apply Finset.sum_image_le_of_nonneg
    intro u hu
    rw [nbImage v hv, mem_neighbors'] at hu
    exact (hpos u (Finset.mem_union_left _ hu.1)).le
  have massClaw : ∀ v ∈ E.A, mass (withCenter E pi) (claw (withCenter E pi) v) =
      mass D (claw D (p v)) := by
    intro v hv
    have hB := clawBij v hv
    rw [massL]; unfold mass
    exact Finset.sum_nbij p (fun a ha => hB.1 ha) hB.2.1 (fun b hb' => hB.2.2 hb')
      (fun _ _ => rfl)
  have resLe : ∀ v ∈ E.A, residual (withCenter E pi) v ≤ residual D (p v) := by
    intro v hv
    unfold WeightedThreeSetPacking.Main.residual
    apply max_le_max_right
    have h1 := massNb v hv
    have h2 := massClaw v hv
    show mass (withCenter E pi) (claw (withCenter E pi) v) -
        mass (withCenter E pi) (neighbors (withCenter E pi) (claw (withCenter E pi) v) E.A) ≤ _
    linarith
  refine ⟨pi, ?_, ?_, ?_, ?_⟩
  · -- (1) max weight center
    intro o ho
    change o ∈ E.O at ho
    refine ⟨?_, ?_⟩
    · rw [memNbL]
      refine ⟨lift_A o ho, ?_⟩
      rcases lift_or o ho with h | h
      · exact Or.inl (by rw [h]; exact Finset.mem_singleton_self o)
      · exact Or.inr ⟨o, Finset.mem_singleton_self o, h⟩
    · intro v hv
      rw [memNbL] at hv
      change E.w v ≤ E.w (pi o)
      rw [hw, hw, p_lift o ho]
      apply (hcen (p o) ((hO o).1 ho)).2
      rw [mem_neighbors_single]
      refine ⟨(hA v).1 hv.1, ?_⟩
      rcases hv.2 with h | ⟨z, hz, hzv⟩
      · left; rw [Finset.mem_singleton.1 h]
      · rw [Finset.mem_singleton.1 hz] at hzv
        exact Or.inr ((hb o).1 hzv)
  · -- (2)
    intro v hv
    change v ∈ E.A at hv
    exact ⟨clawBij v hv, fun o _ => hw o, nbImage v hv, massNb v hv, resLe v hv⟩
  · -- (3)
    intro o ho
    change o ∈ E.O \ E.A at ho
    rw [Finset.mem_sdiff] at ho
    obtain ⟨hoO, hoA⟩ := ho
    have hpoA : p o ∉ D.A := fun h => hoA ((hA o).2 h)
    have hBij : Set.BijOn p {v | v ∈ E.A ∧ E.graph.Adj o v}
        {v | v ∈ D.A ∧ D.graph.Adj (p o) v} := by
      refine ⟨?_, ?_, ?_⟩
      · intro x hx; exact ⟨(hA x).1 hx.1, (hb o).1 hx.2⟩
      · intro x hx y hy h; exact (hb o).2.1 hx.2 hy.2 h
      · intro y hy
        obtain ⟨x, hx, rfl⟩ := (hb o).2.2 (show y ∈ {u | D.graph.Adj (p o) u} from hy.2)
        exact ⟨x, ⟨(hA x).2 hy.1, hx⟩, rfl⟩
    have hNL : neighbors (withCenter E pi) {o} E.A = E.A.filter (fun y => E.graph.Adj o y) := by
      ext y; rw [memNbL, Finset.mem_filter]; simp only [Finset.mem_singleton, exists_eq_left]
      constructor
      · rintro ⟨h1, h | h⟩
        · exact absurd (h ▸ h1) hoA
        · exact ⟨h1, h⟩
      · rintro ⟨h1, h⟩; exact ⟨h1, Or.inr h⟩
    have hcard3 : (neighbors (withCenter E pi) {o} E.A).card ≤ 3 := by
      rw [hNL]
      calc (E.A.filter (fun y => E.graph.Adj o y)).card
          = ((E.A.filter (fun y => E.graph.Adj o y)).image p).card := by
            rw [Finset.card_image_of_injOn]
            intro x hx y hy h
            rw [Finset.mem_coe, Finset.mem_filter] at hx hy
            exact (hb o).2.1 hx.2 hy.2 h
        _ ≤ (neighbors D {p o} D.A).card := by
            apply Finset.card_le_card
            intro y hy
            rw [Finset.mem_image] at hy
            obtain ⟨x, hx, rfl⟩ := hy
            rw [Finset.mem_filter] at hx
            rw [mem_neighbors_single]
            exact ⟨(hA x).1 hx.1, Or.inr ((hb o).1 hx.2)⟩
        _ ≤ 3 := hdegO (p o) ((hO o).1 hoO)
    refine ⟨hBij, hcard3, ?_⟩
    have hmem : pi o ∈ neighbors (withCenter E pi) {o} E.A := by
      rw [memNbL]
      refine ⟨lift_A o hoO, ?_⟩
      rcases lift_or o hoO with h | h
      · exact Or.inl (by rw [h]; exact Finset.mem_singleton_self o)
      · exact Or.inr ⟨o, Finset.mem_singleton_self o, h⟩
    have heq : neighbors (withCenter E pi) {o} (E.A \ {pi o}) =
        (neighbors (withCenter E pi) {o} E.A).erase (pi o) := by
      ext y
      rw [Finset.mem_erase, memNbL, memNbL, Finset.mem_sdiff, Finset.mem_singleton]
      tauto
    change (neighbors (withCenter E pi) {o} (E.A \ {pi o})).card ≤ 2
    rw [heq, Finset.card_erase_of_mem hmem]
    omega
  · -- (4)
    intro J hJ
    change J ⊆ E.A at hJ
    have hnn : ∀ v, 0 ≤ residual (withCenter E pi) v := fun v => le_max_right _ _
    calc (∑ v ∈ J, residual (withCenter E pi) v)
        ≤ ∑ v ∈ E.A, residual (withCenter E pi) v :=
          Finset.sum_le_sum_of_subset_of_nonneg hJ (fun v _ _ => hnn v)
      _ ≤ ∑ v ∈ E.A, residual D (p v) := Finset.sum_le_sum (fun v hv => resLe v hv)
      _ = ∑ u ∈ D.A, ∑ v ∈ E.A with p v = u, residual D (p v) :=
          (Finset.sum_fiberwise_of_maps_to (fun v hv => (hA v).1 hv) _).symm
      _ = ∑ u ∈ D.A, (M : ℝ) * residual D u := by
          apply Finset.sum_congr rfl
          intro u hu
          have hf : (E.A.filter (fun v => p v = u)) = Finset.univ.filter (fun v => p v = u) := by
            ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · exact fun h => h.2
            · intro h; exact ⟨(hA v).2 (h ▸ hu), h⟩
          rw [Finset.sum_congr rfl (fun v hv => by rw [(Finset.mem_filter.1 hv).2]), Finset.sum_const,
            hf, hfib u, nsmul_eq_mul]
      _ = (M : ℝ) * residualTotal D := by
          unfold residualTotal; rw [Finset.mul_sum]
