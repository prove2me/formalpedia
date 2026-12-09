-- Prove2me | solution 1 for GongMSD.lemma_A_2
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T19:30:48.512807+00:00
-- url     : https://prove2.me/submissions/4f4f1354-10ef-4612-9058-6d5492be4836

import Mathlib
import Definitions.hex_d7.hex_c7.Def_GongMSD_Constructions

set_option autoImplicit false
open Matrix
open scoped BigOperators
/-- A subspace of `T → F` that is totally isotropic for `Σ_t x_t y_t s_t`, with every `s_t ≠ 0`,
has dimension at most `|T| / 2`. -/
theorem gongA2_iso {F : Type*} [Field F] {T : Type*} [Fintype T] [DecidableEq T] (s : T → F)
    (hs : ∀ t, s t ≠ 0) (W : Submodule F (T → F))
    (hW : ∀ w₁ ∈ W, ∀ w₂ ∈ W, ∑ t, w₁ t * w₂ t * s t = 0) :
    2 * Module.finrank F W ≤ Fintype.card T := by
  have hB : (Matrix.toBilin' (Matrix.diagonal s)).Nondegenerate := by
    rw [Matrix.nondegenerate_toBilin'_iff]
    apply Matrix.nondegenerate_of_det_ne_zero
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr (fun t _ => hs t)
  have hle : W ≤ (Matrix.toBilin' (Matrix.diagonal s)).orthogonal W := by
    intro x hx
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    intro y hy
    rw [Matrix.toBilin'_apply', ← hW y hy x hx]
    simp only [dotProduct, Matrix.mulVec_diagonal]
    exact Finset.sum_congr rfl (fun t _ => by ring)
  have h := Submodule.finrank_mono hle
  rw [LinearMap.BilinForm.finrank_orthogonal hB, Module.finrank_fintype_fun_eq_card] at h
  have h2 : Module.finrank F W ≤ Fintype.card T := by
    have := Submodule.finrank_le W
    rwa [Module.finrank_fintype_fun_eq_card] at this
  omega

/-- The vectors of `L` that vanish on the coordinates `C`. -/
def gongA2K {F : Type*} [Field F] {n : ℕ} (L : Submodule F (Fin n → F)) (C : Finset (Fin n)) :
    Submodule F (Fin n → F) :=
  L ⊓ ⨅ i ∈ C, LinearMap.ker (LinearMap.proj i)

theorem gongA2_memK {F : Type*} [Field F] {n : ℕ} (L : Submodule F (Fin n → F))
    (C : Finset (Fin n)) (l : Fin n → F) : l ∈ gongA2K L C ↔ l ∈ L ∧ ∀ i ∈ C, l i = 0 := by
  simp [gongA2K, Submodule.mem_iInf]

open Classical in
/-- One peeling step: covering the new coordinates `T = supp s \ C` costs at most `|T| / 2`
dimensions. -/
theorem gongA2_step {F : Type*} [Field F] {n : ℕ} (L : Submodule F (Fin n → F))
    (s : Fin n → F) (hT : ∀ l₁ ∈ L, ∀ l₂ ∈ L, ∑ i, l₁ i * l₂ i * s i = 0) (C : Finset (Fin n)) :
    2 * Module.finrank F (gongA2K L C) ≤
      (Finset.univ.filter (fun i => s i ≠ 0 ∧ i ∉ C)).card +
      2 * Module.finrank F (gongA2K L (C ∪ Finset.univ.filter (fun i => s i ≠ 0 ∧ i ∉ C))) := by
  set T := Finset.univ.filter (fun i => s i ≠ 0 ∧ i ∉ C) with hTdef
  let φ : gongA2K L C →ₗ[F] (T → F) :=
    LinearMap.funLeft F F (Subtype.val : T → Fin n) ∘ₗ (gongA2K L C).subtype
  have hφ : ∀ l : gongA2K L C, ∀ t : T, φ l t = (l : Fin n → F) t := fun _ _ => rfl
  -- the range of `φ` is totally isotropic
  have hiso : 2 * Module.finrank F (LinearMap.range φ) ≤ Fintype.card T := by
    refine gongA2_iso (fun t : T => s t) (fun t => (Finset.mem_filter.mp t.2).2.1) _ ?_
    rintro w₁ ⟨l₁, rfl⟩ w₂ ⟨l₂, rfl⟩
    simp only [hφ]
    rw [Finset.sum_coe_sort T (fun i => (l₁ : Fin n → F) i * (l₂ : Fin n → F) i * s i),
      ← hT _ ((gongA2_memK L C _).mp l₁.2).1 _ ((gongA2_memK L C _).mp l₂.2).1]
    refine Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => ?_)
    rw [hTdef, Finset.mem_filter] at hi
    by_cases hs : s i = 0
    · rw [hs, mul_zero]
    · have hiC : i ∈ C := by
        by_contra h
        exact hi ⟨Finset.mem_univ _, hs, h⟩
      rw [((gongA2_memK L C _).mp l₁.2).2 i hiC, zero_mul, zero_mul]
  -- the kernel of `φ` embeds into the next stage
  have hmap : (LinearMap.ker φ).map (gongA2K L C).subtype ≤ gongA2K L (C ∪ T) := by
    rintro _ ⟨x, hx, rfl⟩
    have hxC := (gongA2_memK L C _).mp x.2
    rw [gongA2_memK]
    refine ⟨hxC.1, fun i hi => ?_⟩
    rcases Finset.mem_union.mp hi with hiC | hiT
    · exact hxC.2 i hiC
    · have h0 : φ x ⟨i, hiT⟩ = 0 := congrFun (LinearMap.mem_ker.mp hx) ⟨i, hiT⟩
      rw [hφ] at h0
      exact h0
  have hker : Module.finrank F (LinearMap.ker φ) ≤ Module.finrank F (gongA2K L (C ∪ T)) := by
    rw [← Submodule.finrank_map_subtype_eq]
    exact Submodule.finrank_mono hmap
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  rw [Fintype.card_coe] at hiso
  omega

open Classical in
theorem solution {F : Type*} [Field F] {n : ℕ} (L S : Submodule F (Fin n → F)) (_hS : S ≠ ⊥)
    (hsupp : ∀ i, ∃ s ∈ S, s i ≠ 0)
    (hT : ∀ l₁ ∈ L, ∀ l₂ ∈ L, ∀ s ∈ S, ∑ i, l₁ i * l₂ i * s i = 0) :
    2 * Module.finrank F L ≤ n := by
  have main : ∀ m : ℕ, ∃ C : Finset (Fin n), (m ≤ C.card ∨ C = Finset.univ) ∧
      2 * Module.finrank F L ≤ C.card + 2 * Module.finrank F (gongA2K L C) := by
    intro m
    induction m with
    | zero =>
      refine ⟨∅, Or.inl (Nat.zero_le _), ?_⟩
      have hK : gongA2K L ∅ = L := by
        ext l
        simp [gongA2_memK]
      rw [hK, Finset.card_empty]
      omega
    | succ m ih =>
      obtain ⟨C, hm, hC⟩ := ih
      by_cases hCu : C = Finset.univ
      · exact ⟨C, Or.inr hCu, hC⟩
      obtain ⟨i, hi⟩ : ∃ i, i ∉ C := by
        by_contra h
        push Not at h
        exact hCu (Finset.eq_univ_iff_forall.mpr h)
      obtain ⟨s, hsS, hsi⟩ := hsupp i
      have hstep := gongA2_step L s (fun l₁ h₁ l₂ h₂ => hT l₁ h₁ l₂ h₂ s hsS) C
      set T := Finset.univ.filter (fun j => s j ≠ 0 ∧ j ∉ C) with hTdef
      have hiT : i ∈ T := by
        rw [hTdef, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, hsi, hi⟩
      have hdisj : Disjoint C T := by
        rw [Finset.disjoint_left]
        intro j hjC hjT
        rw [hTdef, Finset.mem_filter] at hjT
        exact hjT.2.2 hjC
      have hcard : (C ∪ T).card = C.card + T.card := Finset.card_union_of_disjoint hdisj
      have hTpos : 1 ≤ T.card := Finset.card_pos.mpr ⟨i, hiT⟩
      have hmC : m ≤ C.card := hm.resolve_right hCu
      exact ⟨C ∪ T, Or.inl (by omega), by omega⟩
  obtain ⟨C, hm, hC⟩ := main n
  have hCu : C = Finset.univ := by
    rcases hm with hm | hm
    · apply Finset.eq_univ_of_card
      have := Finset.card_le_univ C
      rw [Fintype.card_fin] at this ⊢
      omega
    · exact hm
  have hK : gongA2K L C = ⊥ := by
    rw [eq_bot_iff]
    intro l hl
    rw [gongA2_memK, hCu] at hl
    rw [Submodule.mem_bot]
    funext j
    exact hl.2 j (Finset.mem_univ j)
  rw [hK, finrank_bot, hCu, Finset.card_univ, Fintype.card_fin] at hC
  omega
