-- Prove2me | solution 1 for Erdos607.A_in_pbdProfileSets
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:34:05.363729+00:00
-- url     : https://prove2.me/submissions/90316fbe-ef3c-4e62-98f4-749566d262fb

module
public import Mathlib
public import Definitions.hex_e4.hex_e8.Def_Erdos607_Proof
public import Theorems.hex_42.hex_ff.Thm_Erdos607_blocks_subset
public import Theorems.hex_d4.hex_0b.Thm_Erdos607_pbd_lemmas

set_option autoImplicit true
@[expose] public section
open Set Finset
attribute [instance] Classical.propDecidable
open Erdos607
namespace Erdos607
theorem _root_.solution (n : ℕ) (P : Finset (ℝ × ℝ)) (h : P.card = n) :
    A P ∈ pbdProfileSets n := by
  by_cases hn0 : n = 0
  · -- n = 0: substitute n := 0 so Fin 0 is empty; P = ∅ and A P = ∅
    subst hn0
    have hP : P = ∅ := by rwa [Finset.card_eq_zero] at h
    rw [hP]
    have hAempty : A ∅ = ∅ := by simp [A, blocks]
    rw [hAempty]
    rw [pbdProfileSets, Finset.mem_image]
    use ∅
    constructor
    · rw [Finset.mem_filter]
      constructor
      · simp
      · constructor
        · intro b hb; cases hb
        · intro x; exfalso; exact Nat.not_lt_zero x.1 x.2
    · simp
  · -- n > 0
    have hn1 : 0 < n := Nat.pos_of_ne_zero hn0
    have hcard : Fintype.card P = n := by simp [Fintype.card_coe, h]
    have he : P ≃ Fin n := Fintype.equivFinOfCardEq hcard
    let f : ℝ × ℝ → Fin n := fun z =>
      if hz : z ∈ P then he ⟨z, hz⟩ else ⟨0, hn1⟩
    let blocks' : Finset (Finset (Fin n)) := (blocks P).image (fun B => B.image f)
    -- f is injective on every block (each block is a subset of P)
    have hfInjBlock : ∀ B ∈ blocks P, Set.InjOn f B := by
      intro B hB
      have hBsub : B ⊆ P := blocks_subset P B hB
      intro z1 hz1 z2 hz2 hf
      have hz1P : z1 ∈ P := hBsub hz1
      have hz2P : z2 ∈ P := hBsub hz2
      have hf1 : f z1 = he (⟨z1, hz1P⟩ : {z // z ∈ P}) := by simp [f, hz1P]
      have hf2 : f z2 = he (⟨z2, hz2P⟩ : {z // z ∈ P}) := by simp [f, hz2P]
      have h_eq : he (⟨z1, hz1P⟩ : {z // z ∈ P}) = he (⟨z2, hz2P⟩ : {z // z ∈ P}) := by
        simpa [hf1, hf2] using hf
      have hsub : (⟨z1, hz1P⟩ : {z // z ∈ P}) = (⟨z2, hz2P⟩ : {z // z ∈ P}) :=
        he.injective h_eq
      exact congrArg Subtype.val hsub
    -- blocks' is a PBD on Fin n
    have hPBD : isPBD n blocks' := by
      constructor
      · intro b hb
        obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hb
        have hB2 : 2 ≤ B.card := (pbd_lemmas P).1 B hB
        have hcard' : (B.image f).card = B.card :=
          Finset.card_image_of_injOn (hfInjBlock B hB)
        rw [hcard']
        exact hB2
      · intro x y hxy
        have hexy : (he.symm x).1 ≠ (he.symm y).1 := by
          intro hexy
          have hsub : he.symm x = he.symm y := by
            apply Subtype.ext
            exact hexy
          have : x = y := (he.symm).injective hsub
          contradiction
        have hpair : ∃! B, B ∈ blocks P ∧ (he.symm x).1 ∈ B ∧ (he.symm y).1 ∈ B :=
          (pbd_lemmas P).2 (he.symm x).1 (he.symm x).2 (he.symm y).1 (he.symm y).2 hexy
        obtain ⟨B, hQ, huniq⟩ := hpair
        let B' := (B : Finset (ℝ × ℝ)).image f
        have hB' : B' ∈ blocks' := by
          rw [Finset.mem_image]
          exact ⟨B, hQ.1, rfl⟩
        have hpx : (he.symm x).1 ∈ P := (he.symm x).2
        have hfpx : f (he.symm x).1 = x := by
          have h1 : f (he.symm x).1 = he (he.symm x) := by simp [f, hpx]
          simpa [← h1] using he.apply_symm_apply x
        have hpy : (he.symm y).1 ∈ P := (he.symm y).2
        have hfpy : f (he.symm y).1 = y := by
          have h1 : f (he.symm y).1 = he (he.symm y) := by simp [f, hpy]
          simpa [← h1] using he.apply_symm_apply y
        have hx' : x ∈ B' := by
          rw [Finset.mem_image]
          exact ⟨(he.symm x).1, hQ.2.1, hfpx⟩
        have hy' : y ∈ B' := by
          rw [Finset.mem_image]
          exact ⟨(he.symm y).1, hQ.2.2, hfpy⟩
        refine ⟨B', ⟨hB', ⟨hx', hy'⟩⟩, fun B2' hb2' => ?_⟩
        obtain ⟨B2, hB2mem, hB2eq⟩ := Finset.mem_image.mp hb2'.1
        have hhex : (he.symm x).1 ∈ B2 := by
          have : x ∈ B2.image f := by rw [hB2eq]; exact hb2'.2.1
          rcases (Finset.mem_image.mp this) with ⟨w, hw, hwf⟩
          have hwP : w ∈ P := blocks_subset P B2 hB2mem hw
          have h_eq : he (⟨w, hwP⟩ : {z // z ∈ P}) = he (he.symm x) := by
            simp [f, hwP] at hwf
            rw [← he.apply_symm_apply x] at hwf
            exact hwf
          have hval : (he.symm x).1 = w :=
            (congrArg Subtype.val (he.injective h_eq)).symm
          rw [hval]
          exact hw
        have hhey : (he.symm y).1 ∈ B2 := by
          have : y ∈ B2.image f := by rw [hB2eq]; exact hb2'.2.2
          rcases (Finset.mem_image.mp this) with ⟨w, hw, hwf⟩
          have hwP : w ∈ P := blocks_subset P B2 hB2mem hw
          have h_eq : he (⟨w, hwP⟩ : {z // z ∈ P}) = he (he.symm y) := by
            simp [f, hwP] at hwf
            rw [← he.apply_symm_apply y] at hwf
            exact hwf
          have hval : (he.symm y).1 = w :=
            (congrArg Subtype.val (he.injective h_eq)).symm
          rw [hval]
          exact hw
        have hB2eqB : B2 = B := huniq B2 ⟨hB2mem, ⟨hhex, hhey⟩⟩
        rw [← hB2eq, hB2eqB]
    -- A P = (blocks').image Finset.card, because f is injective on each block
    have hAP : A P = blocks'.image Finset.card := by
      have h1 : blocks'.image Finset.card =
          ((blocks P).image (fun B => B.image f)).image Finset.card := by
        unfold blocks'
        rfl
      have h2 : ((blocks P).image (fun B => B.image f)).image Finset.card =
          (blocks P).image (fun B => (B.image f).card) := by
        rw [Finset.image_image]
        rfl
      have h3 : (blocks P).image (fun B => (B.image f).card) =
          (blocks P).image Finset.card := by
        apply Finset.ext
        intro c
        simp only [Finset.mem_image]
        constructor
        · rintro ⟨B, hB, hBc⟩
          use B
          constructor
          · exact hB
          · rw [← Finset.card_image_of_injOn (hfInjBlock B hB)]
            exact hBc
        · rintro ⟨B, hB, hBc⟩
          use B
          constructor
          · exact hB
          · rw [Finset.card_image_of_injOn (hfInjBlock B hB)]
            exact hBc
      unfold A
      rw [h3.symm, h2.symm, h1.symm]
    rw [pbdProfileSets, hAP, Finset.mem_image]
    refine ⟨blocks', ?_, rfl⟩
    rw [Finset.mem_filter]
    constructor
    · simp
    · exact hPBD
end Erdos607
