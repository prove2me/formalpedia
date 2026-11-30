-- Prove2me | solution 1 for SeymourMFMC.Binary.hasQ6Minor_of_rep
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:29:35.21125+00:00
-- url     : https://prove2.me/submissions/0f9567b7-41e3-4b6b-9acd-630f0162af51

import Mathlib
import Definitions.hex_eb.hex_16.Def_SMFC_Weights
import Definitions.hex_d1.hex_26.Def_SeymourMFMC_Binary_IsClutter
import Definitions.hex_ac.hex_aa.Def_SeymourMFMC_Binary_HasQ6Minor

namespace SeymourMFMC.Binary

section Q6TCommon
set_option linter.unusedSectionVars false
variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- Minimal members of a family. -/
private def qtMins (F : Finset (Finset α)) : Finset (Finset α) :=
  F.filter (fun A => ∀ A' ∈ F, A' ⊆ A → A' = A)

private lemma qt_mem_mins {F : Finset (Finset α)} {A : Finset α} :
    A ∈ qtMins F ↔ A ∈ F ∧ ∀ A' ∈ F, A' ⊆ A → A' = A := Finset.mem_filter

private lemma qt_contraction_eq (L : Finset (Finset α)) (Z : Finset α) :
    contraction L Z = qtMins (L.image (· \ Z)) := rfl

/-- Image of a family under an embedding. -/
private def qtImg (g : α ↪ β) (N : Finset (Finset α)) : Finset (Finset β) :=
  N.image (fun A => A.map g)

private lemma qt_mem_img {g : α ↪ β} {N : Finset (Finset α)} {Y : Finset β} :
    Y ∈ qtImg g N ↔ ∃ A ∈ N, A.map g = Y := Finset.mem_image

private lemma qt_img_injective (g : α ↪ β) {N N' : Finset (Finset α)}
    (h : qtImg g N = qtImg g N') : N = N' := by
  ext A
  constructor
  · intro hA
    have : A.map g ∈ qtImg g N' := h ▸ qt_mem_img.2 ⟨A, hA, rfl⟩
    obtain ⟨A', hA', he⟩ := qt_mem_img.1 this
    rw [Finset.map_injective g he] at hA'
    exact hA'
  · intro hA
    have : A.map g ∈ qtImg g N := h.symm ▸ qt_mem_img.2 ⟨A, hA, rfl⟩
    obtain ⟨A', hA', he⟩ := qt_mem_img.1 this
    rw [Finset.map_injective g he] at hA'
    exact hA'

private lemma qt_mins_img (g : α ↪ β) (F : Finset (Finset α)) :
    qtMins (qtImg g F) = qtImg g (qtMins F) := by
  ext Y
  constructor
  · intro h
    obtain ⟨hY, hmin⟩ := qt_mem_mins.1 h
    obtain ⟨A, hA, rfl⟩ := qt_mem_img.1 hY
    refine qt_mem_img.2 ⟨A, qt_mem_mins.2 ⟨hA, fun A' hA' hsub => ?_⟩, rfl⟩
    have := hmin (A'.map g) (qt_mem_img.2 ⟨A', hA', rfl⟩) (Finset.map_subset_map.2 hsub)
    exact Finset.map_injective g this
  · intro h
    obtain ⟨A, hA, rfl⟩ := qt_mem_img.1 h
    rw [qt_mem_mins] at hA
    refine qt_mem_mins.2 ⟨qt_mem_img.2 ⟨A, hA.1, rfl⟩, fun Y' hY' hsub => ?_⟩
    obtain ⟨A', hA', rfl⟩ := qt_mem_img.1 hY'
    rw [hA.2 A' hA' (Finset.map_subset_map.1 hsub)]

private lemma qt_map_sdiff (g : α ↪ β) (A : Finset α) (Z : Finset β) :
    A.map g \ Z = (A \ Z.preimage g g.injective.injOn).map g := by
  ext y
  simp only [Finset.mem_sdiff, Finset.mem_map, Finset.mem_preimage]
  constructor
  · rintro ⟨⟨a, ha, rfl⟩, hz⟩
    exact ⟨a, ⟨ha, hz⟩, rfl⟩
  · rintro ⟨a, ⟨ha, hz⟩, rfl⟩
    exact ⟨⟨a, ha, rfl⟩, hz⟩

private lemma qt_contraction_img (g : α ↪ β) (N : Finset (Finset α)) (Z : Finset β) :
    contraction (qtImg g N) Z =
      qtImg g (contraction N (Z.preimage g g.injective.injOn)) := by
  rw [qt_contraction_eq, qt_contraction_eq, ← qt_mins_img]
  congr 1
  unfold qtImg
  rw [Finset.image_image, Finset.image_image]
  congr 1
  funext A
  exact qt_map_sdiff g A Z

private lemma qt_deletion_img (g : α ↪ β) (N : Finset (Finset α)) (Z : Finset β) :
    deletion (qtImg g N) Z = qtImg g (deletion N (Z.preimage g g.injective.injOn)) := by
  ext Y
  simp only [deletion, Finset.mem_filter, qt_mem_img]
  constructor
  · rintro ⟨⟨A, hA, rfl⟩, hd⟩
    refine ⟨A, ⟨hA, ?_⟩, rfl⟩
    rw [Finset.disjoint_left] at hd ⊢
    intro a ha hz
    rw [Finset.mem_preimage] at hz
    exact hd (Finset.mem_map_of_mem g ha) hz
  · rintro ⟨A, ⟨hA, hd⟩, rfl⟩
    refine ⟨⟨A, hA, rfl⟩, ?_⟩
    rw [Finset.disjoint_left] at hd ⊢
    intro y hy hz
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hy
    exact hd ha (Finset.mem_preimage.2 hz)

private lemma qt_minor_tail {L N : Finset (Finset α)} (h : IsMinor N L) (Z : Finset α) :
    IsMinor (deletion N Z) L ∧ IsMinor (contraction N Z) L :=
  ⟨Relation.ReflTransGen.tail h ⟨Z, Or.inl rfl⟩, Relation.ReflTransGen.tail h ⟨Z, Or.inr rfl⟩⟩

private lemma qt_minor_img (g : α ↪ β) {N : Finset (Finset α)} {M : Finset (Finset β)}
    (h : IsMinor M (qtImg g N)) : ∃ N', IsMinor N' N ∧ M = qtImg g N' := by
  induction h with
  | refl => exact ⟨N, Relation.ReflTransGen.refl, rfl⟩
  | tail _ hstep ih =>
    obtain ⟨N', hN', rfl⟩ := ih
    obtain ⟨Z, rfl | rfl⟩ := hstep
    · exact ⟨_, (qt_minor_tail hN' _).1, qt_deletion_img g N' Z⟩
    · exact ⟨_, (qt_minor_tail hN' _).2, qt_contraction_img g N' Z⟩

private lemma qt_minor_sub {L N : Finset (Finset α)} (h : IsMinor N L) :
    ∀ A ∈ N, A ⊆ ground L := by
  induction h with
  | refl =>
    intro A hA
    exact Finset.le_sup (f := id) hA
  | tail _ hstep ih =>
    obtain ⟨Z, rfl | rfl⟩ := hstep
    · intro A hA
      exact ih A (Finset.mem_filter.1 hA).1
    · intro A hA
      rw [qt_contraction_eq, qt_mem_mins, Finset.mem_image] at hA
      obtain ⟨A₀, hA₀, rfl⟩ := hA.1
      exact Finset.sdiff_subset.trans (ih A₀ hA₀)

end Q6TCommon

section Q6TRep
set_option linter.unusedSectionVars false
variable {α : Type*} [DecidableEq α]

private lemma qr_mem_rep {N : Finset (Finset α)} {x x' : α} {Y : Finset α} :
    Y ∈ rep N x x' ↔ Y ∈ N ∨ ∃ A ∈ N, x ∈ A ∧ insert x' (A.erase x) = Y := by
  simp [rep, Finset.mem_union, Finset.mem_image, Finset.mem_filter, and_assoc]

private lemma qr_sw_fix {x x' : α} {A : Finset α} (hx : x ∉ A) (hx' : x' ∉ A) :
    A.map (Equiv.swap x x').toEmbedding = A := by
  ext b
  rw [Finset.mem_map_equiv, Equiv.symm_swap]
  by_cases hbx : b = x
  · subst hbx
    simp [Equiv.swap_apply_left, hx, hx']
  · by_cases hbx' : b = x'
    · subst hbx'
      simp [Equiv.swap_apply_right, hx, hx']
    · rw [Equiv.swap_apply_of_ne_of_ne hbx hbx']

private lemma qr_sw_clone {x x' : α} {A : Finset α} (hxx : x ≠ x') (hx : x ∈ A)
    (hx' : x' ∉ A) : A.map (Equiv.swap x x').toEmbedding = insert x' (A.erase x) := by
  ext b
  rw [Finset.mem_map_equiv, Equiv.symm_swap, Finset.mem_insert, Finset.mem_erase]
  by_cases hbx : b = x
  · subst hbx
    simp [Equiv.swap_apply_left, hx', hxx]
  · by_cases hbx' : b = x'
    · subst hbx'
      simp [Equiv.swap_apply_right, hx]
    · rw [Equiv.swap_apply_of_ne_of_ne hbx hbx']
      simp [hbx, hbx']

private lemma qr_sw_inv (x x' : α) (A : Finset α) :
    (A.map (Equiv.swap x x').toEmbedding).map (Equiv.swap x x').toEmbedding = A := by
  ext b
  simp [Finset.mem_map_equiv, Equiv.symm_swap]

private lemma qr_img_inv (x x' : α) (N : Finset (Finset α)) :
    qtImg (Equiv.swap x x').toEmbedding (qtImg (Equiv.swap x x').toEmbedding N) = N := by
  unfold qtImg
  rw [Finset.image_image]
  simp [Function.comp_def, qr_sw_inv]

private lemma qr_sym {N : Finset (Finset α)} {x x' : α} (hxx : x ≠ x')
    (hN : ∀ A ∈ N, x' ∉ A) :
    qtImg (Equiv.swap x x').toEmbedding (rep N x x') = rep N x x' := by
  ext Y
  rw [qt_mem_img]
  constructor
  · rintro ⟨R, hR, rfl⟩
    rcases qr_mem_rep.1 hR with hR | ⟨A, hA, hxA, rfl⟩
    · by_cases hxR : x ∈ R
      · rw [qr_sw_clone hxx hxR (hN R hR)]
        exact qr_mem_rep.2 (Or.inr ⟨R, hR, hxR, rfl⟩)
      · rw [qr_sw_fix hxR (hN R hR)]
        exact qr_mem_rep.2 (Or.inl hR)
    · rw [← qr_sw_clone hxx hxA (hN A hA), qr_sw_inv]
      exact qr_mem_rep.2 (Or.inl hA)
  · intro hY
    rcases qr_mem_rep.1 hY with hY' | ⟨A, hA, hxA, rfl⟩
    · by_cases hxY : x ∈ Y
      · refine ⟨insert x' (Y.erase x), qr_mem_rep.2 (Or.inr ⟨Y, hY', hxY, rfl⟩), ?_⟩
        rw [← qr_sw_clone hxx hxY (hN Y hY'), qr_sw_inv]
      · exact ⟨Y, hY, qr_sw_fix hxY (hN Y hY')⟩
    · exact ⟨A, qr_mem_rep.2 (Or.inl hA), qr_sw_clone hxx hxA (hN A hA)⟩

private lemma qr_rep_mem_of_not {K : Finset (Finset α)} {x x' : α} {Y : Finset α}
    (hY : Y ∈ rep K x x') (hY' : x' ∉ Y) : Y ∈ K := by
  rcases qr_mem_rep.1 hY with h | ⟨A, _, _, rfl⟩
  · exact h
  · exact absurd (Finset.mem_insert_self _ _) hY'

private lemma qr_mins_rep {K : Finset (Finset α)} {x x' : α} (hxx : x ≠ x')
    (hK : ∀ A ∈ K, x' ∉ A) : qtMins (rep K x x') = rep (qtMins K) x x' := by
  have hsym := qr_sym hxx hK
  have hσmem : ∀ Y ∈ rep K x x', Y.map (Equiv.swap x x').toEmbedding ∈ rep K x x' := by
    intro Y hY
    rw [← hsym]
    exact qt_mem_img.2 ⟨Y, hY, rfl⟩
  ext Y
  constructor
  · intro h
    obtain ⟨hY, hmin⟩ := qt_mem_mins.1 h
    rcases qr_mem_rep.1 hY with hYK | ⟨A, hA, hxA, rfl⟩
    · refine qr_mem_rep.2 (Or.inl (qt_mem_mins.2 ⟨hYK, fun A' hA' hsub => ?_⟩))
      exact hmin A' (qr_mem_rep.2 (Or.inl hA')) hsub
    · refine qr_mem_rep.2 (Or.inr ⟨A, qt_mem_mins.2 ⟨hA, fun A' hA' hsub => ?_⟩, hxA, rfl⟩)
      have h1 : A'.map (Equiv.swap x x').toEmbedding ⊆ insert x' (A.erase x) := by
        rw [← qr_sw_clone hxx hxA (hK A hA)]
        exact Finset.map_subset_map.2 hsub
      have h2 := hmin _ (hσmem A' (qr_mem_rep.2 (Or.inl hA'))) h1
      rw [← qr_sw_clone hxx hxA (hK A hA)] at h2
      exact Finset.map_injective _ h2
  · intro h
    rcases qr_mem_rep.1 h with hY | ⟨A, hA, hxA, rfl⟩
    · obtain ⟨hYK, hmin⟩ := qt_mem_mins.1 hY
      refine qt_mem_mins.2 ⟨qr_mem_rep.2 (Or.inl hYK), fun Y' hY' hsub => ?_⟩
      have hx'Y' : x' ∉ Y' := fun hh => hK Y hYK (hsub hh)
      exact hmin Y' (qr_rep_mem_of_not hY' hx'Y') hsub
    · obtain ⟨hAK, hmin⟩ := qt_mem_mins.1 hA
      have hcl := qr_sw_clone hxx hxA (hK A hAK)
      refine qt_mem_mins.2 ⟨qr_mem_rep.2 (Or.inr ⟨A, hAK, hxA, rfl⟩), fun Y' hY' hsub => ?_⟩
      rw [← hcl] at hsub ⊢
      have h1 : Y'.map (Equiv.swap x x').toEmbedding ⊆ A := by
        have := Finset.map_subset_map (f := (Equiv.swap x x').toEmbedding).2 hsub
        rwa [qr_sw_inv] at this
      have h2 : Y'.map (Equiv.swap x x').toEmbedding ∈ K :=
        qr_rep_mem_of_not (hσmem Y' hY') (fun hh => hK A hAK (h1 hh))
      have h3 := hmin _ h2 h1
      rw [← h3, qr_sw_inv]

private lemma qt_mins_cofinal {F G : Finset (Finset α)} (hGF : G ⊆ F)
    (h : ∀ f ∈ F, ∃ g ∈ G, g ⊆ f) : qtMins F = qtMins G := by
  ext Y
  rw [qt_mem_mins, qt_mem_mins]
  constructor
  · rintro ⟨hY, hmin⟩
    obtain ⟨g, hg, hgY⟩ := h Y hY
    have := hmin g (hGF hg) hgY
    subst this
    exact ⟨hg, fun A' hA' hsub => hmin A' (hGF hA') hsub⟩
  · rintro ⟨hY, hmin⟩
    refine ⟨hGF hY, fun A' hA' hsub => ?_⟩
    obtain ⟨g, hg, hgA⟩ := h A' hA'
    have := hmin g hg (hgA.trans hsub)
    subst this
    exact Finset.Subset.antisymm hsub hgA

private lemma qr_con1 {N : Finset (Finset α)} {x x' : α} {Z : Finset α} (hx'Z : x' ∈ Z) :
    contraction (rep N x x') Z = contraction N (insert x Z) := by
  have hcl : ∀ A : Finset α, insert x' (A.erase x) \ Z = A \ insert x Z := by
    intro A
    ext b
    by_cases hb : b = x'
    · subst hb
      simp [hx'Z]
    · simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, hb, false_or]
      tauto
  have hnx : ∀ A : Finset α, x ∉ A → A \ Z = A \ insert x Z := by
    intro A hxA
    ext b
    simp only [Finset.mem_sdiff, Finset.mem_insert]
    constructor
    · rintro ⟨hb, hbZ⟩
      exact ⟨hb, fun h => h.elim (fun e => hxA (e ▸ hb)) hbZ⟩
    · rintro ⟨hb, hbZ⟩
      exact ⟨hb, fun h => hbZ (Or.inr h)⟩
  rw [qt_contraction_eq, qt_contraction_eq]
  apply qt_mins_cofinal
  · intro Y hY
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.1 hY
    by_cases hxA : x ∈ A
    · exact Finset.mem_image.2 ⟨_, qr_mem_rep.2 (Or.inr ⟨A, hA, hxA, rfl⟩), hcl A⟩
    · exact Finset.mem_image.2 ⟨A, qr_mem_rep.2 (Or.inl hA), hnx A hxA⟩
  · intro Y hY
    obtain ⟨R, hR, rfl⟩ := Finset.mem_image.1 hY
    rcases qr_mem_rep.1 hR with hR | ⟨A, hA, _, rfl⟩
    · refine ⟨R \ insert x Z, Finset.mem_image.2 ⟨R, hR, rfl⟩, ?_⟩
      intro b hb
      simp only [Finset.mem_sdiff, Finset.mem_insert, not_or] at hb ⊢
      exact ⟨hb.1, hb.2.2⟩
    · exact ⟨A \ insert x Z, Finset.mem_image.2 ⟨A, hA, rfl⟩, (hcl A).ge⟩

private lemma qr_con3 {N : Finset (Finset α)} {x x' : α} {Z : Finset α} (hxx : x ≠ x')
    (hN : ∀ A ∈ N, x' ∉ A) (hxZ : x ∉ Z) (hx'Z : x' ∉ Z) :
    contraction (rep N x x') Z = rep (contraction N Z) x x' := by
  have hcl : ∀ A : Finset α, insert x' (A.erase x) \ Z = insert x' ((A \ Z).erase x) := by
    intro A
    ext b
    by_cases hb : b = x'
    · subst hb
      simp [hx'Z]
    · simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, hb, false_or]
      tauto
  have himg : (rep N x x').image (· \ Z) = rep (N.image (· \ Z)) x x' := by
    ext Y
    rw [Finset.mem_image, qr_mem_rep]
    constructor
    · rintro ⟨R, hR, rfl⟩
      rcases qr_mem_rep.1 hR with hR | ⟨A, hA, hxA, rfl⟩
      · exact Or.inl (Finset.mem_image.2 ⟨R, hR, rfl⟩)
      · refine Or.inr ⟨A \ Z, Finset.mem_image.2 ⟨A, hA, rfl⟩,
          Finset.mem_sdiff.2 ⟨hxA, hxZ⟩, (hcl A).symm⟩
    · rintro (hY | ⟨A0, hA0, hxA0, rfl⟩)
      · obtain ⟨A, hA, rfl⟩ := Finset.mem_image.1 hY
        exact ⟨A, qr_mem_rep.2 (Or.inl hA), rfl⟩
      · obtain ⟨A, hA, rfl⟩ := Finset.mem_image.1 hA0
        exact ⟨_, qr_mem_rep.2 (Or.inr ⟨A, hA, (Finset.mem_sdiff.1 hxA0).1, rfl⟩), hcl A⟩
  rw [qt_contraction_eq, himg, qr_mins_rep hxx, qt_contraction_eq]
  intro A hA
  obtain ⟨A0, hA0, rfl⟩ := Finset.mem_image.1 hA
  exact fun h => hN A0 hA0 (Finset.mem_sdiff.1 h).1

private lemma qr_del1 {N : Finset (Finset α)} {x x' : α} {Z : Finset α} (hx'Z : x' ∈ Z) :
    deletion (rep N x x') Z = deletion N Z := by
  ext Y
  simp only [deletion, Finset.mem_filter]
  constructor
  · rintro ⟨hY, hd⟩
    rcases qr_mem_rep.1 hY with hY | ⟨A, _, _, rfl⟩
    · exact ⟨hY, hd⟩
    · exact absurd hx'Z (Finset.disjoint_left.1 hd (Finset.mem_insert_self _ _))
  · rintro ⟨hY, hd⟩
    exact ⟨qr_mem_rep.2 (Or.inl hY), hd⟩

private lemma qr_del2 {N : Finset (Finset α)} {x x' : α} {Z : Finset α} (hxx : x ≠ x')
    (hN : ∀ A ∈ N, x' ∉ A) (hxZ : x ∈ Z) (hx'Z : x' ∉ Z) :
    deletion (rep N x x') Z = qtImg (Equiv.swap x x').toEmbedding (deletion N (Z.erase x)) := by
  ext Y
  simp only [deletion, Finset.mem_filter, qt_mem_img]
  constructor
  · rintro ⟨hY, hd⟩
    rcases qr_mem_rep.1 hY with hY | ⟨A, hA, hxA, rfl⟩
    · have hxY : x ∉ Y := fun h => Finset.disjoint_left.1 hd h hxZ
      refine ⟨Y, ⟨hY, ?_⟩, qr_sw_fix hxY (hN Y hY)⟩
      exact Finset.disjoint_of_subset_right (Finset.erase_subset _ _) hd
    · refine ⟨A, ⟨hA, ?_⟩, qr_sw_clone hxx hxA (hN A hA)⟩
      rw [Finset.disjoint_left] at hd ⊢
      intro b hb hbZ
      have hbx : b ≠ x := (Finset.mem_erase.1 hbZ).1
      exact hd (Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hbx, hb⟩))
        (Finset.mem_erase.1 hbZ).2
  · rintro ⟨A, ⟨hA, hd⟩, rfl⟩
    by_cases hxA : x ∈ A
    · rw [qr_sw_clone hxx hxA (hN A hA)]
      refine ⟨qr_mem_rep.2 (Or.inr ⟨A, hA, hxA, rfl⟩), ?_⟩
      rw [Finset.disjoint_left] at hd ⊢
      intro b hb hbZ
      rcases Finset.mem_insert.1 hb with rfl | hb
      · exact hx'Z hbZ
      · obtain ⟨hbx, hbA⟩ := Finset.mem_erase.1 hb
        exact hd hbA (Finset.mem_erase.2 ⟨hbx, hbZ⟩)
    · rw [qr_sw_fix hxA (hN A hA)]
      refine ⟨qr_mem_rep.2 (Or.inl hA), ?_⟩
      rw [Finset.disjoint_left] at hd ⊢
      intro b hb hbZ
      have hbx : b ≠ x := fun e => hxA (e ▸ hb)
      exact hd hb (Finset.mem_erase.2 ⟨hbx, hbZ⟩)

private lemma qr_del3 {N : Finset (Finset α)} {x x' : α} {Z : Finset α}
    (hxZ : x ∉ Z) (hx'Z : x' ∉ Z) :
    deletion (rep N x x') Z = rep (deletion N Z) x x' := by
  have hcl : ∀ A : Finset α, Disjoint (insert x' (A.erase x)) Z ↔ Disjoint A Z := by
    intro A
    rw [Finset.disjoint_left, Finset.disjoint_left]
    constructor
    · intro h b hb hbZ
      have hbx : b ≠ x := fun e => hxZ (e ▸ hbZ)
      exact h (Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hbx, hb⟩)) hbZ
    · intro h b hb hbZ
      rcases Finset.mem_insert.1 hb with rfl | hb
      · exact hx'Z hbZ
      · exact h (Finset.mem_erase.1 hb).2 hbZ
  ext Y
  simp only [deletion, Finset.mem_filter]
  rw [qr_mem_rep, qr_mem_rep]
  constructor
  · rintro ⟨hY | ⟨A, hA, hxA, rfl⟩, hd⟩
    · exact Or.inl (Finset.mem_filter.2 ⟨hY, hd⟩)
    · exact Or.inr ⟨A, Finset.mem_filter.2 ⟨hA, (hcl A).1 hd⟩, hxA, rfl⟩
  · rintro (hY | ⟨A, hA, hxA, rfl⟩)
    · obtain ⟨hY, hd⟩ := Finset.mem_filter.1 hY
      exact ⟨Or.inl hY, hd⟩
    · obtain ⟨hA, hd⟩ := Finset.mem_filter.1 hA
      exact ⟨Or.inr ⟨A, hA, hxA, rfl⟩, (hcl A).2 hd⟩

private lemma qr_Q6_noclone : ∀ i j : Fin 6, i ≠ j →
    Q6.image (fun A => A.map (Equiv.swap i j).toEmbedding) = Q6 →
      ∃ B ∈ Q6, i ∈ B ∧ j ∈ B := by
  decide

end Q6TRep

theorem solution_inner {α : Type*} [DecidableEq α] (L : Finset (Finset α)) (hL : IsClutter L)
    (x x' : α) (hx : x ∈ ground L) (hx' : x' ∉ ground L) (h : HasQ6Minor (rep L x x')) :
    HasQ6Minor L := by
  have hxx : x ≠ x' := fun e => hx' (e ▸ hx)
  obtain ⟨M, hM, f, hMf⟩ := h
  have hinv : ∃ N, IsMinor N L ∧ (M = N ∨ M = qtImg (Equiv.swap x x').toEmbedding N ∨
      M = rep N x x') := by
    clear hMf
    induction hM with
    | refl => exact ⟨L, Relation.ReflTransGen.refl, Or.inr (Or.inr rfl)⟩
    | tail _ hstep ih =>
      obtain ⟨N, hN, hcase⟩ := ih
      have hNx' : ∀ A ∈ N, x' ∉ A := fun A hA hh => hx' (qt_minor_sub hN A hA hh)
      obtain ⟨Z, rfl | rfl⟩ := hstep
      · rcases hcase with rfl | rfl | rfl
        · exact ⟨_, (qt_minor_tail hN Z).1, Or.inl rfl⟩
        · exact ⟨_, (qt_minor_tail hN _).1, Or.inr (Or.inl (qt_deletion_img _ N Z))⟩
        · by_cases h1 : x' ∈ Z
          · exact ⟨_, (qt_minor_tail hN Z).1, Or.inl (qr_del1 h1)⟩
          · by_cases h2 : x ∈ Z
            · exact ⟨_, (qt_minor_tail hN (Z.erase x)).1,
                Or.inr (Or.inl (qr_del2 hxx hNx' h2 h1))⟩
            · exact ⟨_, (qt_minor_tail hN Z).1, Or.inr (Or.inr (qr_del3 h2 h1))⟩
      · rcases hcase with rfl | rfl | rfl
        · exact ⟨_, (qt_minor_tail hN Z).2, Or.inl rfl⟩
        · exact ⟨_, (qt_minor_tail hN _).2, Or.inr (Or.inl (qt_contraction_img _ N Z))⟩
        · by_cases h1 : x' ∈ Z
          · exact ⟨_, (qt_minor_tail hN (insert x Z)).2, Or.inl (qr_con1 h1)⟩
          · by_cases h2 : x ∈ Z
            · have hx'p : x' ∈ Z.preimage (Equiv.swap x x').toEmbedding
                  (Equiv.swap x x').toEmbedding.injective.injOn := by
                rw [Finset.mem_preimage]
                simpa [Equiv.swap_apply_right] using h2
              refine ⟨_, (qt_minor_tail hN (insert x (Z.preimage (Equiv.swap x x').toEmbedding
                (Equiv.swap x x').toEmbedding.injective.injOn))).2, Or.inr (Or.inl ?_)⟩
              conv_lhs => rw [← qr_sym hxx hNx']
              rw [qt_contraction_img, qr_con1 hx'p]
            · exact ⟨_, (qt_minor_tail hN Z).2, Or.inr (Or.inr (qr_con3 hxx hNx' h2 h1))⟩
  obtain ⟨N, hN, hcase⟩ := hinv
  have hNx' : ∀ A ∈ N, x' ∉ A := fun A hA hh => hx' (qt_minor_sub hN A hA hh)
  rcases hcase with rfl | rfl | rfl
  · exact ⟨M, hN, f, hMf⟩
  · refine ⟨N, hN, f.trans (Equiv.swap x x').toEmbedding, ?_⟩
    rw [← qr_img_inv x x' N, hMf]
    unfold qtImg
    rw [Finset.image_image]
    congr 1
    funext A
    simp [Function.comp, Finset.map_map]
  · by_cases hex : ∃ A ∈ N, x ∈ A
    · exfalso
      obtain ⟨A, hA, hxA⟩ := hex
      have hAM : A ∈ rep N x x' := qr_mem_rep.2 (Or.inl hA)
      have hCM : insert x' (A.erase x) ∈ rep N x x' := qr_mem_rep.2 (Or.inr ⟨A, hA, hxA, rfl⟩)
      have hpre : ∀ Y ∈ rep N x x', ∀ y ∈ Y, ∃ k, f k = y := by
        intro Y hY y hy
        rw [hMf] at hY
        obtain ⟨B, _, rfl⟩ := Finset.mem_image.1 hY
        obtain ⟨k, _, hk⟩ := Finset.mem_map.1 hy
        exact ⟨k, hk⟩
      obtain ⟨i, hi⟩ := hpre A hAM x hxA
      obtain ⟨j, hj⟩ := hpre _ hCM x' (Finset.mem_insert_self _ _)
      have hij : i ≠ j := fun e => hxx (by rw [← hi, ← hj, e])
      have hcomm : ∀ k, f (Equiv.swap i j k) = Equiv.swap x x' (f k) := by
        intro k
        by_cases hki : k = i
        · subst hki
          rw [Equiv.swap_apply_left, hi, hj, Equiv.swap_apply_left]
        · by_cases hkj : k = j
          · subst hkj
            rw [Equiv.swap_apply_right, hi, hj, Equiv.swap_apply_right]
          · rw [Equiv.swap_apply_of_ne_of_ne hki hkj, Equiv.swap_apply_of_ne_of_ne]
            · exact fun e => hki (f.injective (e.trans hi.symm))
            · exact fun e => hkj (f.injective (e.trans hj.symm))
      have hsym := qr_sym hxx hNx'
      rw [hMf] at hsym
      have hQ : qtImg f (Q6.image (fun A => A.map (Equiv.swap i j).toEmbedding)) =
          qtImg f Q6 := by
        calc qtImg f (Q6.image (fun A => A.map (Equiv.swap i j).toEmbedding))
            = qtImg (Equiv.swap x x').toEmbedding (qtImg f Q6) := by
              unfold qtImg
              rw [Finset.image_image, Finset.image_image]
              congr 1
              funext B
              simp only [Function.comp, Finset.map_map]
              congr 1
              ext k
              simp [hcomm]
          _ = qtImg f Q6 := hsym
      obtain ⟨B, hB, hiB, hjB⟩ := qr_Q6_noclone i j hij (qt_img_injective f hQ)
      have hBM : B.map f ∈ rep N x x' := by
        rw [hMf]
        exact Finset.mem_image_of_mem _ hB
      have hxB : x ∈ B.map f := hi ▸ Finset.mem_map_of_mem f hiB
      have hx'B : x' ∈ B.map f := hj ▸ Finset.mem_map_of_mem f hjB
      rcases qr_mem_rep.1 hBM with hBN | ⟨A', _, _, he⟩
      · exact hNx' _ hBN hx'B
      · rw [← he] at hxB
        rcases Finset.mem_insert.1 hxB with e | e
        · exact hxx e
        · exact (Finset.mem_erase.1 e).1 rfl
    · push Not at hex
      have hrep : rep N x x' = N := by
        unfold rep
        rw [Finset.filter_false_of_mem (fun A hA => hex A hA), Finset.image_empty,
          Finset.union_empty]
      exact ⟨N, hN, f, hrep ▸ hMf⟩

end SeymourMFMC.Binary

open SeymourMFMC.Binary in
theorem solution {α : Type*} [DecidableEq α] (L : Finset (Finset α)) (hL : IsClutter L)
    (x x' : α) (hx : x ∈ ground L) (hx' : x' ∉ ground L) (h : HasQ6Minor (rep L x x')) :
    HasQ6Minor L := by
  exact SeymourMFMC.Binary.solution_inner L hL x x' hx hx' h
