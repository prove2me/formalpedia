-- Prove2me | solution 1 for OptDQI.lemma_IV_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:51:30.767526+00:00
-- url     : https://prove2.me/submissions/03463503-8120-4676-b4fd-458651318184

import Mathlib
import Definitions.hex_7a.hex_64.Def_OptDQI_Bent

open OptDQI

namespace IV1Aux

variable {j : ℕ}

lemma pi0_tensor (r : V j) (σ : ZMod 2 × ZMod 2) : pi0 (tensor r σ) = r := by
  simp [pi0, tensor]

lemma pi1_tensor (r : V j) (σ : ZMod 2 × ZMod 2) : pi1 (tensor r σ) = σ := by
  simp [pi1, tensor]

lemma tensor_pi (w : V (j + 1)) : tensor (pi0 w) (pi1 w) = w := by
  simp [pi0, pi1, tensor]

lemma ip_split (w : V (j + 1)) :
    ip w.1 w.2 = ip (pi0 w).1 (pi0 w).2 + (pi1 w).1 * (pi1 w).2 := by
  simp [ip, pi0, pi1, Fin.sum_univ_castSucc, Fin.init]

lemma prod_ne_one : ∀ σ : ZMod 2 × ZMod 2, σ ≠ ((1 : ZMod 2), (1 : ZMod 2)) → σ.1 * σ.2 = 0 := by
  decide

lemma zmod2_cases : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide

/-- Membership in `R_{j+1}` through the root and the suffix. -/
lemma memR_iff (w : V (j + 1)) :
    w ∈ Rset (j + 1) ↔
      (if pi1 w = ((1 : ZMod 2), (1 : ZMod 2)) then pi0 w ∈ Sset j else pi0 w ∈ Rset j) := by
  show ip w.1 w.2 = 0 ↔ _
  rw [ip_split]
  split_ifs with h
  · rw [h]
    show _ ↔ ip (pi0 w).1 (pi0 w).2 = 1
    rcases zmod2_cases (ip (pi0 w).1 (pi0 w).2) with h' | h' <;> rw [h'] <;> decide
  · rw [prod_ne_one _ h, add_zero]
    rfl

lemma memS_iff (w : V (j + 1)) :
    w ∈ Sset (j + 1) ↔
      (if pi1 w = ((1 : ZMod 2), (1 : ZMod 2)) then pi0 w ∈ Rset j else pi0 w ∈ Sset j) := by
  show ip w.1 w.2 = 1 ↔ _
  rw [ip_split]
  split_ifs with h
  · rw [h]
    show _ ↔ ip (pi0 w).1 (pi0 w).2 = 0
    rcases zmod2_cases (ip (pi0 w).1 (pi0 w).2) with h' | h' <;> rw [h'] <;> decide
  · rw [prod_ne_one _ h, add_zero]
    rfl

/-- The recursive structure formula for a general target. -/
lemma decomp (A : Set (V (j + 1))) (T : Set (V (j + 1))) (T₀ T₁ : Set (V j))
    (hT : ∀ w, w ∈ T ↔
      (if pi1 w = ((1 : ZMod 2), (1 : ZMod 2)) then pi0 w ∈ T₁ else pi0 w ∈ T₀)) :
    A ∩ T = ⋃ σ ∈ pi1 '' A, tensorSet
      (if σ = ((1 : ZMod 2), (1 : ZMod 2)) then aPrime A σ ∩ T₁ else aPrime A σ ∩ T₀) σ := by
  ext w
  simp only [Set.mem_inter_iff, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨hwA, hwT⟩
    refine ⟨pi1 w, ⟨w, hwA, rfl⟩, pi0 w, ?_, tensor_pi w⟩
    have hA' : pi0 w ∈ aPrime A (pi1 w) := ⟨w, ⟨hwA, rfl⟩, rfl⟩
    rw [hT] at hwT
    split_ifs with h
    · rw [if_pos h] at hwT; exact ⟨hA', hwT⟩
    · rw [if_neg h] at hwT; exact ⟨hA', hwT⟩
  · rintro ⟨σ, _, r, hr, rfl⟩
    have hrA : r ∈ aPrime A σ := by split_ifs at hr <;> exact hr.1
    obtain ⟨w', ⟨hw'A, hw'σ⟩, rfl⟩ := hrA
    have hw' : tensor (pi0 w') σ = w' := by
      rw [← (show pi1 w' = σ from hw'σ)]; exact tensor_pi w'
    refine ⟨?_, ?_⟩
    · show tensor (pi0 w') σ ∈ A
      rw [hw']; exact hw'A
    show tensor (pi0 w') σ ∈ T
    rw [hT, pi1_tensor, pi0_tensor]
    split_ifs with h
    · rw [if_pos h] at hr; exact hr.2
    · rw [if_neg h] at hr; exact hr.2

lemma pairwiseDisjoint_tensorSet (s : Set (ZMod 2 × ZMod 2)) (X : ZMod 2 × ZMod 2 → Set (V j)) :
    s.PairwiseDisjoint (fun σ => tensorSet (X σ) σ) := by
  intro σ _ σ' _ hne
  rw [Function.onFun, Set.disjoint_left]
  rintro w ⟨r, _, rfl⟩ ⟨r', _, h⟩
  apply hne
  have := congrArg pi1 h
  rw [pi1_tensor, pi1_tensor] at this
  exact this.symm

/-- `π₀` as a linear map. -/
def pi0L (j : ℕ) : V (j + 1) →ₗ[ZMod 2] V j where
  toFun := pi0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `π₁` as a linear map. -/
def pi1L (j : ℕ) : V (j + 1) →ₗ[ZMod 2] ZMod 2 × ZMod 2 where
  toFun := pi1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma eq_zero_of_pi (x : V (j + 1)) (h0 : pi0 x = 0) (h1 : pi1 x = 0) : x = 0 := by
  rw [← tensor_pi x, h0, h1]
  ext i <;> refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [tensor]

end IV1Aux

open IV1Aux in
theorem solution (j d : ℕ) (hj : 1 ≤ j) (hkd : j + 1 ≤ d)
    (A : AffineSubspace (ZMod 2) (V (j + 1))) (hA : (A : Set (V (j + 1))).Nonempty)
    (hdim : Module.finrank (ZMod 2) A.direction = d) :
    -- (15) and its disjointness
    ((A : Set (V (j + 1))) ∩ Rset (j + 1) =
        ⋃ σ ∈ pi1 '' (A : Set (V (j + 1))),
          tensorSet (if σ = ((1 : ZMod 2), (1 : ZMod 2)) then aPrime (A : Set (V (j + 1))) σ ∩ Sset j
            else aPrime (A : Set (V (j + 1))) σ ∩ Rset j) σ) ∧
    (pi1 '' (A : Set (V (j + 1)))).PairwiseDisjoint (fun σ =>
          tensorSet (if σ = ((1 : ZMod 2), (1 : ZMod 2)) then aPrime (A : Set (V (j + 1))) σ ∩ Sset j
            else aPrime (A : Set (V (j + 1))) σ ∩ Rset j) σ) ∧
    -- (16) and its disjointness
    ((A : Set (V (j + 1))) ∩ Sset (j + 1) =
        ⋃ σ ∈ pi1 '' (A : Set (V (j + 1))),
          tensorSet (if σ = ((1 : ZMod 2), (1 : ZMod 2)) then aPrime (A : Set (V (j + 1))) σ ∩ Rset j
            else aPrime (A : Set (V (j + 1))) σ ∩ Sset j) σ) ∧
    (pi1 '' (A : Set (V (j + 1)))).PairwiseDisjoint (fun σ =>
          tensorSet (if σ = ((1 : ZMod 2), (1 : ZMod 2)) then aPrime (A : Set (V (j + 1))) σ ∩ Rset j
            else aPrime (A : Set (V (j + 1))) σ ∩ Sset j) σ) ∧
    -- F is affine; the A'_σ are translates of one W' with dim W' = dim A - dim F
    (∃ F' : AffineSubspace (ZMod 2) (ZMod 2 × ZMod 2),
      (F' : Set (ZMod 2 × ZMod 2)) = pi1 '' (A : Set (V (j + 1))) ∧
      ∃ W' : Submodule (ZMod 2) (V j),
        Module.finrank (ZMod 2) W' + Module.finrank (ZMod 2) F'.direction = d ∧
        ∀ σ ∈ pi1 '' (A : Set (V (j + 1))),
          aPrime (A : Set (V (j + 1))) σ ⊆ pi0 '' (A : Set (V (j + 1))) ∧
          ∃ u : V j, aPrime (A : Set (V (j + 1))) σ = (fun w => u + w) '' (W' : Set (V j))) := by
  refine ⟨decomp _ _ _ _ memR_iff, pairwiseDisjoint_tensorSet _ _,
    decomp _ _ _ _ memS_iff, pairwiseDisjoint_tensorSet _ _, ?_⟩
  -- the affine image `F` and the common direction `W'`
  refine ⟨A.map (pi1L j).toAffineMap, ?_, ?_⟩
  · rw [AffineSubspace.coe_map]; rfl
  set W' : Submodule (ZMod 2) (V j) := (A.direction ⊓ LinearMap.ker (pi1L j)).map (pi0L j) with hW'
  refine ⟨W', ?_, ?_⟩
  · -- rank–nullity for `π₁` restricted to the direction of `A`
    set f := (pi1L j).domRestrict A.direction with hf
    have hrn := LinearMap.finrank_range_add_finrank_ker f
    have hrange : LinearMap.range f = A.direction.map (pi1L j) := LinearMap.range_domRestrict _ _
    let g : LinearMap.ker f →ₗ[ZMod 2] V j :=
      (pi0L j).comp (A.direction.subtype.comp (LinearMap.ker f).subtype)
    have hg : Function.Injective g := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      rintro ⟨⟨x, hxA⟩, hxk⟩ hx
      have h0 : pi0 x = 0 := hx
      have h1 : pi1 x = 0 := LinearMap.mem_ker.mp hxk
      have := eq_zero_of_pi x h0 h1
      subst this
      rfl
    have hgr : LinearMap.range g = W' := by
      ext r
      simp only [LinearMap.mem_range, hW', Submodule.mem_map, Submodule.mem_inf]
      constructor
      · rintro ⟨⟨⟨x, hxA⟩, hxk⟩, rfl⟩
        refine ⟨x, ⟨hxA, ?_⟩, rfl⟩
        have := LinearMap.mem_ker.mp hxk
        simpa [hf] using this
      · rintro ⟨x, ⟨hxA, hxk⟩, rfl⟩
        refine ⟨⟨⟨x, hxA⟩, ?_⟩, rfl⟩
        rw [LinearMap.mem_ker]
        simpa [hf] using hxk
    have hfr := LinearMap.finrank_range_of_inj hg
    rw [hgr] at hfr
    rw [AffineSubspace.map_direction, hfr, add_comm]
    rw [hrange] at hrn
    rw [← hdim, ← hrn]
    rfl
  · rintro σ ⟨w₀, hw₀A, hw₀σ⟩
    refine ⟨Set.image_mono Set.inter_subset_left, pi0 w₀, ?_⟩
    ext r
    constructor
    · rintro ⟨w, ⟨hwA, hwσ⟩, rfl⟩
      refine ⟨pi0 (w - w₀), ?_, ?_⟩
      · refine ⟨w - w₀, ⟨?_, ?_⟩, rfl⟩
        · have := AffineSubspace.vsub_mem_direction hwA hw₀A
          simpa [vsub_eq_sub] using this
        · rw [SetLike.mem_coe, LinearMap.mem_ker]
          show pi1 (w - w₀) = 0
          have hσ : pi1 w = σ := hwσ
          have : pi1 (w - w₀) = pi1 w - pi1 w₀ := rfl
          rw [this, hσ, hw₀σ, sub_self]
      · show pi0 w₀ + pi0 (w - w₀) = pi0 w
        have : pi0 (w - w₀) = pi0 w - pi0 w₀ := rfl
        rw [this]; abel
    · rintro ⟨x', ⟨x, ⟨hxA, hxk⟩, rfl⟩, rfl⟩
      have hx1 : pi1 x = 0 := LinearMap.mem_ker.mp hxk
      refine ⟨x + w₀, ⟨?_, ?_⟩, ?_⟩
      · have := AffineSubspace.vadd_mem_of_mem_direction hxA hw₀A
        simpa [vadd_eq_add] using this
      · show pi1 (x + w₀) = σ
        have : pi1 (x + w₀) = pi1 x + pi1 w₀ := rfl
        rw [this, hx1, hw₀σ, zero_add]
      · show pi0 (x + w₀) = pi0 w₀ + pi0 x
        have : pi0 (x + w₀) = pi0 x + pi0 w₀ := rfl
        rw [this, add_comm]
