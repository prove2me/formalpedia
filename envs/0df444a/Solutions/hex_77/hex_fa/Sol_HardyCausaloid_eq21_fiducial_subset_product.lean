-- Prove2me | solution 1 for HardyCausaloid.eq21_fiducial_subset_product
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T12:00:40.885134+00:00
-- url     : https://prove2.me/submissions/ebc625ed-4fb6-4d06-8a6b-9cd14ecbaab8

import Mathlib
import Definitions.hex_bc.hex_dd.Def_HardyCausaloid_Model
import Definitions.hex_f2.hex_3f.Def_HardyCausaloid_Region
import Definitions.hex_41.hex_f8.Def_HardyCausaloid_Fiducial

set_option autoImplicit false

open HardyCausaloid

namespace P2M_77fa9227


lemma glue_union_joinLab {X : Type*} {Setting : X → Type*}
    {Outcome : (x : X) → Setting x → Type*} [DecidableEq X]
    {O₁ O₂ : Finset X} (α₁ : Lab Setting Outcome O₁) (α₂ : Lab Setting Outcome O₂)
    (s : ∀ x, Label Setting Outcome x) :
    glue (O₁ ∪ O₂) (joinLab α₁ α₂) s = glue O₁ α₁ (glue O₂ α₂ s) := by
  funext x
  simp only [glue, joinLab]
  by_cases h1 : x ∈ O₁
  · simp [h1]
  · by_cases h2 : x ∈ O₂
    · simp [h1, h2]
    · simp [h1, h2]

lemma glue_comm {X : Type*} {Setting : X → Type*}
    {Outcome : (x : X) → Setting x → Type*} [DecidableEq X]
    {O₁ O₂ : Finset X} (hO : Disjoint O₁ O₂) (α₁ : Lab Setting Outcome O₁)
    (α₂ : Lab Setting Outcome O₂) (s : ∀ x, Label Setting Outcome x) :
    glue O₁ α₁ (glue O₂ α₂ s) = glue O₂ α₂ (glue O₁ α₁ s) := by
  funext x
  simp only [glue]
  by_cases h1 : x ∈ O₁
  · have h2 : x ∉ O₂ := Finset.disjoint_left.mp hO h1
    simp [h1, h2]
  · simp [h1]

/-- Eq. (22): the composite probability expands over `Ω₁ × Ω₂`. -/
lemma eq22 {X : Type*} {Setting : X → Type*}
    {Outcome : (x : X) → Setting x → Type*} [DecidableEq X] (M : Model Setting Outcome)
    {O₁ O₂ : Finset X} (hO : Disjoint O₁ O₂)
    (Ω₁ : Finset (Lab Setting Outcome O₁)) (Ω₂ : Finset (Lab Setting Outcome O₂))
    (r₁ : Lab Setting Outcome O₁ → Ω₁ → ℝ) (r₂ : Lab Setting Outcome O₂ → Ω₂ → ℝ)
    (h₁ : ∀ α₁ s, regionTable M O₁ α₁ s = r₁ α₁ ⬝ᵥ stateVec (regionTable M O₁) Ω₁ s)
    (h₂ : ∀ α₂ s, regionTable M O₂ α₂ s = r₂ α₂ ⬝ᵥ stateVec (regionTable M O₂) Ω₂ s)
    (α₁ : Lab Setting Outcome O₁) (α₂ : Lab Setting Outcome O₂)
    (s : ∀ x, Label Setting Outcome x) :
    regionTable M (O₁ ∪ O₂) (joinLab α₁ α₂) s =
      ∑ l₁ : Ω₁, ∑ l₂ : Ω₂,
        r₁ α₁ l₁ * r₂ α₂ l₂ * regionTable M (O₁ ∪ O₂) (joinLab l₁.1 l₂.1) s := by
  have key : ∀ (β₁ : Lab Setting Outcome O₁) (β₂ : Lab Setting Outcome O₂),
      regionTable M (O₁ ∪ O₂) (joinLab β₁ β₂) s = regionTable M O₁ β₁ (glue O₂ β₂ s) := by
    intro β₁ β₂
    simp only [regionTable, glue_union_joinLab]
  have key2 : ∀ (β₁ : Lab Setting Outcome O₁) (β₂ : Lab Setting Outcome O₂),
      regionTable M O₁ β₁ (glue O₂ β₂ s) = regionTable M O₂ β₂ (glue O₁ β₁ s) := by
    intro β₁ β₂
    simp only [regionTable, glue_comm hO]
  rw [key, h₁]
  simp only [dotProduct, stateVec]
  refine Finset.sum_congr rfl (fun l₁ _ => ?_)
  rw [key2, h₂]
  simp only [dotProduct, stateVec, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun l₂ _ => ?_)
  rw [key, key2]
  ring

/-- Sufficiency written with finset sums over `Ω` instead of dot products over the subtype. -/
lemma sufficient_iff_sum {A S : Type*} (q : A → S → ℝ) (Ω : Finset A) :
    Sufficient q Ω ↔ ∀ α, ∃ c : A → ℝ, ∀ s, q α s = ∑ a ∈ Ω, c a * q a s := by
  classical
  constructor
  · intro h α
    obtain ⟨r, hr⟩ := h α
    refine ⟨fun a => if h : a ∈ Ω then r ⟨a, h⟩ else 0, fun s => ?_⟩
    rw [hr s, dotProduct, ← Finset.sum_coe_sort Ω]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    simp [stateVec, l.2]
  · intro h α
    obtain ⟨c, hc⟩ := h α
    refine ⟨fun l => c l.1, fun s => ?_⟩
    rw [hc s, dotProduct, ← Finset.sum_coe_sort Ω]
    rfl

/-- Every sufficient set contains a fiducial set (take a sufficient subset of minimal size). -/
lemma exists_fiducial {A S : Type*} (q : A → S → ℝ) (Ω : Finset A) (h : Sufficient q Ω) :
    ∃ Ω' ⊆ Ω, Fiducial q Ω' := by
  classical
  obtain ⟨Ω', hmem, hmin⟩ :=
    Finset.exists_min_image (Ω.powerset.filter (Sufficient q)) Finset.card
      ⟨Ω, by simp [h]⟩
  rw [Finset.mem_filter, Finset.mem_powerset] at hmem
  refine ⟨Ω', hmem.1, hmem.2, fun Ω'' hss hsuf => ?_⟩
  have := hmin Ω''
    (by rw [Finset.mem_filter, Finset.mem_powerset]; exact ⟨hss.subset.trans hmem.1, hsuf⟩)
  exact absurd (Finset.card_lt_card hss) (not_lt.mpr this)

/-- A finite set `J` is sufficient as soon as every row of the table is a finite linear
combination of rows indexed (through `f`) by elements of `J`. -/
lemma sufficient_of_comb {A S ι : Type*} [Fintype ι] (q : A → S → ℝ) (J : Finset A)
    (f : ι → A) (hf : ∀ i, f i ∈ J)
    (h : ∀ α, ∃ c : ι → ℝ, ∀ s, q α s = ∑ i, c i * q (f i) s) :
    Sufficient q J := by
  classical
  rw [sufficient_iff_sum]
  intro α
  obtain ⟨c, hc⟩ := h α
  refine ⟨fun a => ∑ i ∈ Finset.univ.filter (fun i => f i = a), c i, fun s => ?_⟩
  rw [hc s]
  simp_rw [Finset.sum_mul]
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := J) (g := f)
    (fun i _ => hf i)]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun i hi => ?_))
  rw [(Finset.mem_filter.1 hi).2]

/-- Every label of `R₁ ∪ R₂` is the joint label of its two restrictions. -/
lemma joinLab_restrict {X : Type*} {Setting : X → Type*}
    {Outcome : (x : X) → Setting x → Type*} [DecidableEq X] {O₁ O₂ : Finset X}
    (α : Lab Setting Outcome (O₁ ∪ O₂)) :
    joinLab (fun x : O₁ => α ⟨x.1, Finset.mem_union_left _ x.2⟩)
      (fun x : O₂ => α ⟨x.1, Finset.mem_union_right _ x.2⟩) = α := by
  funext x
  simp only [joinLab]
  split_ifs <;> rfl

end P2M_77fa9227

open P2M_77fa9227

theorem solution {X : Type*} {Setting : X → Type*}
    {Outcome : (x : X) → Setting x → Type*} [DecidableEq X] (M : Model Setting Outcome)
    {O₁ O₂ : Finset X} (hO : Disjoint O₁ O₂)
    (Ω₁ : Finset (Lab Setting Outcome O₁)) (Ω₂ : Finset (Lab Setting Outcome O₂))
    (h₁ : Sufficient (regionTable M O₁) Ω₁) (h₂ : Sufficient (regionTable M O₂) Ω₂) :
    ∃ Ω₁₂ : Finset (Lab Setting Outcome (O₁ ∪ O₂)),
      (∀ k ∈ Ω₁₂, ∃ l₁ ∈ Ω₁, ∃ l₂ ∈ Ω₂, k = joinLab l₁ l₂) ∧
      Fiducial (regionTable M (O₁ ∪ O₂)) Ω₁₂ := by
  classical
  choose r₁ hr₁ using h₁
  choose r₂ hr₂ using h₂
  let f : Ω₁ × Ω₂ → Lab Setting Outcome (O₁ ∪ O₂) := fun p => joinLab p.1.1 p.2.1
  have hsuff : Sufficient (regionTable M (O₁ ∪ O₂)) (Finset.univ.image f) := by
    refine sufficient_of_comb _ _ f (fun p => Finset.mem_image_of_mem f (Finset.mem_univ p)) ?_
    intro α
    let α₁ : Lab Setting Outcome O₁ := fun x => α ⟨x.1, Finset.mem_union_left _ x.2⟩
    let α₂ : Lab Setting Outcome O₂ := fun x => α ⟨x.1, Finset.mem_union_right _ x.2⟩
    refine ⟨fun p => r₁ α₁ p.1 * r₂ α₂ p.2, fun s => ?_⟩
    have hα : joinLab α₁ α₂ = α := joinLab_restrict α
    have h22 := eq22 M hO Ω₁ Ω₂ r₁ r₂ hr₁ hr₂ α₁ α₂ s
    rw [hα] at h22
    rw [h22, Fintype.sum_prod_type]
  obtain ⟨Ω₁₂, hsub, hfid⟩ := exists_fiducial _ _ hsuff
  refine ⟨Ω₁₂, fun k hk => ?_, hfid⟩
  obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 (hsub hk)
  exact ⟨p.1.1, p.1.2, p.2.1, p.2.2, rfl⟩

