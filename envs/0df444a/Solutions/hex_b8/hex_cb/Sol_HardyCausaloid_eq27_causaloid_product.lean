-- Prove2me | solution 1 for HardyCausaloid.eq27_causaloid_product
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T12:02:12.041948+00:00
-- url     : https://prove2.me/submissions/3a2f0b05-84d4-46e1-96b3-c7bf3b4830d4

import Mathlib
import Definitions.hex_bc.hex_dd.Def_HardyCausaloid_Model
import Definitions.hex_f2.hex_3f.Def_HardyCausaloid_Region
import Definitions.hex_41.hex_f8.Def_HardyCausaloid_Fiducial
import Definitions.hex_02.hex_40.Def_HardyCausaloid_Causaloid

set_option autoImplicit false

open HardyCausaloid

namespace P2M_b8cb66cf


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

/-- For a fiducial set, the only coefficient family annihilating every state is zero. -/
lemma fiducial_zero {A S : Type*} {q : A → S → ℝ} {Ω : Finset A} (hΩ : Fiducial q Ω)
    (c : A → ℝ) (hc : ∀ s, ∑ a ∈ Ω, c a * q a s = 0) : ∀ a ∈ Ω, c a = 0 := by
  classical
  by_contra hne
  obtain ⟨a₀, ha₀, hca₀⟩ : ∃ a ∈ Ω, c a ≠ 0 := by
    by_contra h'
    exact hne (fun a ha => by_contra (fun hna => h' ⟨a, ha, hna⟩))
  apply hΩ.2 (Ω.erase a₀) (Finset.erase_ssubset ha₀)
  rw [sufficient_iff_sum]
  intro α
  obtain ⟨d, hd⟩ := (sufficient_iff_sum q Ω).1 hΩ.1 α
  refine ⟨fun a => d a - d a₀ / c a₀ * c a, fun s => ?_⟩
  rw [Finset.sum_erase _ (by
    show (d a₀ - d a₀ / c a₀ * c a₀) * q a₀ s = 0
    rw [div_mul_cancel₀ _ hca₀, sub_self, zero_mul])]
  have : ∑ a ∈ Ω, (d a - d a₀ / c a₀ * c a) * q a s =
      ∑ a ∈ Ω, d a * q a s - d a₀ / c a₀ * ∑ a ∈ Ω, c a * q a s := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun a _ => by ring)
  rw [this, hc s, hd s]
  ring

/-- Uniqueness of the vector `r` for a fiducial set. -/
lemma fiducial_dot_zero {A S : Type*} {q : A → S → ℝ} {Ω : Finset A} (hΩ : Fiducial q Ω)
    (v : Ω → ℝ) (hv : ∀ s, v ⬝ᵥ stateVec q Ω s = 0) : v = 0 := by
  classical
  have h0 := fiducial_zero hΩ (fun a => if h : a ∈ Ω then v ⟨a, h⟩ else 0) (fun s => by
    rw [← hv s, dotProduct, ← Finset.sum_coe_sort Ω]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    simp [stateVec, l.2])
  funext l
  have h := h0 l.1 l.2
  simpa [l.2] using h

/-- For a fiducial set `Ω` and `l ∈ Ω`, any vector representing the row `l` is the unit vector. -/
lemma fiducial_unit {A S : Type*} {q : A → S → ℝ} {Ω : Finset A} [DecidableEq Ω]
    (hΩ : Fiducial q Ω)
    (r : A → Ω → ℝ) (hr : ∀ α s, q α s = r α ⬝ᵥ stateVec q Ω s) (l : Ω) :
    r l.1 = Pi.single l 1 := by
  rw [← sub_eq_zero]
  apply fiducial_dot_zero hΩ
  intro s
  rw [sub_dotProduct, ← hr, single_one_dotProduct, stateVec, sub_self]

lemma causaloidProduct_single {ι₁ ι₂ κ : Type*} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁]
    [DecidableEq ι₂] (Λ : ι₁ → ι₂ → κ → ℝ) (l₁ : ι₁) (l₂ : ι₂) (k : κ) :
    causaloidProduct Λ (Pi.single l₁ 1) (Pi.single l₂ 1) k = Λ l₁ l₂ k := by
  simp [causaloidProduct, Pi.single_apply]

/-- Eq. (24) (the composite functional). -/
lemma eq24 {X : Type*} {Setting : X → Type*}
    {Outcome : (x : X) → Setting x → Type*} [DecidableEq X] (M : Model Setting Outcome)
    {O₁ O₂ : Finset X} (hO : Disjoint O₁ O₂)
    (Ω₁ : Finset (Lab Setting Outcome O₁)) (Ω₂ : Finset (Lab Setting Outcome O₂))
    (r₁ : Lab Setting Outcome O₁ → Ω₁ → ℝ) (r₂ : Lab Setting Outcome O₂ → Ω₂ → ℝ)
    (h₁ : ∀ α₁ s, regionTable M O₁ α₁ s = r₁ α₁ ⬝ᵥ stateVec (regionTable M O₁) Ω₁ s)
    (h₂ : ∀ α₂ s, regionTable M O₂ α₂ s = r₂ α₂ ⬝ᵥ stateVec (regionTable M O₂) Ω₂ s)
    (Ω₁₂ : Finset (Lab Setting Outcome (O₁ ∪ O₂)))
    (hΩ₁₂ : Fiducial (regionTable M (O₁ ∪ O₂)) Ω₁₂)
    (r₁₂ : Lab Setting Outcome (O₁ ∪ O₂) → Ω₁₂ → ℝ)
    (h₁₂ : ∀ α s, regionTable M (O₁ ∪ O₂) α s =
      r₁₂ α ⬝ᵥ stateVec (regionTable M (O₁ ∪ O₂)) Ω₁₂ s)
    (α₁ : Lab Setting Outcome O₁) (α₂ : Lab Setting Outcome O₂) :
    r₁₂ (joinLab α₁ α₂) =
      ∑ l₁ : Ω₁, ∑ l₂ : Ω₂, (r₁ α₁ l₁ * r₂ α₂ l₂) • r₁₂ (joinLab l₁.1 l₂.1) := by
  rw [← sub_eq_zero]
  apply fiducial_dot_zero hΩ₁₂
  intro s
  rw [sub_dotProduct, ← h₁₂, eq22 M hO Ω₁ Ω₂ r₁ r₂ h₁ h₂ α₁ α₂ s, sum_dotProduct, sub_eq_zero]
  refine Finset.sum_congr rfl (fun l₁ _ => ?_)
  rw [sum_dotProduct]
  refine Finset.sum_congr rfl (fun l₂ _ => ?_)
  rw [smul_dotProduct, ← h₁₂, smul_eq_mul]

end P2M_b8cb66cf

open P2M_b8cb66cf

theorem solution {X : Type*} {Setting : X → Type*}
    {Outcome : (x : X) → Setting x → Type*} [DecidableEq X] (M : Model Setting Outcome)
    {O₁ O₂ : Finset X} (hO : Disjoint O₁ O₂)
    (Ω₁ : Finset (Lab Setting Outcome O₁)) (Ω₂ : Finset (Lab Setting Outcome O₂))
    (hΩ₁ : Fiducial (regionTable M O₁) Ω₁) (hΩ₂ : Fiducial (regionTable M O₂) Ω₂)
    (r₁ : Lab Setting Outcome O₁ → Ω₁ → ℝ) (r₂ : Lab Setting Outcome O₂ → Ω₂ → ℝ)
    (h₁ : ∀ α₁ s, regionTable M O₁ α₁ s = r₁ α₁ ⬝ᵥ stateVec (regionTable M O₁) Ω₁ s)
    (h₂ : ∀ α₂ s, regionTable M O₂ α₂ s = r₂ α₂ ⬝ᵥ stateVec (regionTable M O₂) Ω₂ s)
    (Ω₁₂ : Finset (Lab Setting Outcome (O₁ ∪ O₂)))
    (hΩ₁₂ : Fiducial (regionTable M (O₁ ∪ O₂)) Ω₁₂)
    (r₁₂ : Lab Setting Outcome (O₁ ∪ O₂) → Ω₁₂ → ℝ)
    (h₁₂ : ∀ α s, regionTable M (O₁ ∪ O₂) α s =
      r₁₂ α ⬝ᵥ stateVec (regionTable M (O₁ ∪ O₂)) Ω₁₂ s)
    (Λ' : Ω₁ → Ω₂ → Ω₁₂ → ℝ) :
    (∀ α₁ α₂, r₁₂ (joinLab α₁ α₂) = causaloidProduct Λ' (r₁ α₁) (r₂ α₂)) ↔
      Λ' = fun l₁ l₂ k => r₁₂ (joinLab l₁.1 l₂.1) k := by
  classical
  constructor
  · intro h
    funext l₁ l₂ k
    show Λ' l₁ l₂ k = r₁₂ (joinLab l₁.1 l₂.1) k
    rw [h l₁.1 l₂.1, fiducial_unit hΩ₁ r₁ h₁ l₁, fiducial_unit hΩ₂ r₂ h₂ l₂,
      causaloidProduct_single]
  · intro h α₁ α₂
    subst h
    rw [eq24 M hO Ω₁ Ω₂ r₁ r₂ h₁ h₂ Ω₁₂ hΩ₁₂ r₁₂ h₁₂ α₁ α₂]
    funext k
    simp [causaloidProduct, Finset.sum_apply]

