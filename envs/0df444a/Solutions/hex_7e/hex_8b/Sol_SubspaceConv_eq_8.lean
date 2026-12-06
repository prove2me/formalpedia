-- Prove2me | solution 1 for SubspaceConv.eq_8
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T05:39:38.961571+00:00
-- url     : https://prove2.me/submissions/31a177d0-8115-4374-a23d-a46f4e9f14b1

import Mathlib
import Definitions.hex_4b.hex_11.Def_SubspaceConv_SubLE
import Definitions.hex_73.hex_e5.Def_SubspaceConv_zeta
import Definitions.hex_02.hex_0b.Def_SubspaceConv_crossSub
import Definitions.hex_c9.hex_d2.Def_SubspaceConv_cosetSum

namespace SubspaceConv

namespace E8L

variable {F : Type} [Field F] {n : ℕ}

theorem mem_hyp (v : Fin (n+1) → F) : v ∈ hyperplane F n ↔ v (Fin.last n) = 0 := by
  simp [hyperplane, LinearMap.mem_ker]

theorem mem_inside (B : Submodule F (Fin n → F)) (v : Fin (n+1) → F) :
    v ∈ insideSub B ↔ (fun i => v (Fin.castSucc i)) ∈ B ∧ v (Fin.last n) = 0 := by
  unfold insideSub
  rw [Submodule.mem_inf, Submodule.mem_comap, mem_hyp]
  rfl

theorem snoc_cs (x : Fin n → F) (c : F) : (fun i => (Fin.snoc x c : Fin (n+1) → F) (Fin.castSucc i)) = x := by
  funext i; simp

theorem snoc_last (x : Fin n → F) (c : F) : (Fin.snoc x c : Fin (n+1) → F) (Fin.last n) = c := by
  simp

theorem mem_cross (B : Submodule F (Fin n → F)) (x : Fin n → F) (v : Fin (n+1) → F) :
    v ∈ crossSub B x ↔ (fun i => v (Fin.castSucc i)) - v (Fin.last n) • x ∈ B := by
  unfold crossSub
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨u, hu, w, hw, rfl⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
    rw [mem_inside] at hu
    have e1 : (fun i => (u + c • (Fin.snoc x 1 : Fin (n+1) → F)) (Fin.castSucc i)) =
        (fun i => u (Fin.castSucc i)) + c • x := by
      funext i; simp
    have e2 : (u + c • (Fin.snoc x 1 : Fin (n+1) → F)) (Fin.last n) = c := by
      simp [hu.2]
    rw [e1, e2]
    simpa using hu.1
  · intro h
    refine ⟨v - v (Fin.last n) • (Fin.snoc x 1 : Fin (n+1) → F), ?_,
      v (Fin.last n) • (Fin.snoc x 1 : Fin (n+1) → F),
      Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _), by abel⟩
    rw [mem_inside]
    constructor
    · convert h using 1
      funext i; simp
    · simp

theorem part3 (B₁ B₂ : Submodule F (Fin n → F)) (x₁ x₂ : Fin n → F) :
    crossSub B₁ x₁ ≤ crossSub B₂ x₂ ↔ B₁ ≤ B₂ ∧ x₁ - x₂ ∈ B₂ := by
  constructor
  · intro h
    constructor
    · intro b hb
      have hm : (Fin.snoc b 0 : Fin (n+1) → F) ∈ crossSub B₁ x₁ := by
        rw [mem_cross, snoc_cs, snoc_last]; simpa using hb
      have := h hm
      rw [mem_cross, snoc_cs, snoc_last] at this
      simpa using this
    · have hm : (Fin.snoc x₁ 1 : Fin (n+1) → F) ∈ crossSub B₁ x₁ := by
        rw [mem_cross, snoc_cs, snoc_last]; simp
      have := h hm
      rw [mem_cross, snoc_cs, snoc_last] at this
      simpa using this
  · rintro ⟨hB, hx⟩ v hv
    rw [mem_cross] at hv ⊢
    have := B₂.add_mem (hB hv) (B₂.smul_mem (v (Fin.last n)) hx)
    convert this using 1
    rw [smul_sub]; abel

/-- The embedding `b ↦ (b, 0)`. -/
def emb : (Fin n → F) →ₗ[F] (Fin (n+1) → F) where
  toFun b := Fin.snoc b 0
  map_add' a b := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  map_smul' c b := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

theorem emb_inj : Function.Injective (emb : (Fin n → F) →ₗ[F] (Fin (n+1) → F)) := by
  intro a b h
  have := congrArg (fun v : Fin (n+1) → F => fun i => v (Fin.castSucc i)) h
  simpa [emb, snoc_cs] using this

theorem inside_eq_map (B : Submodule F (Fin n → F)) : insideSub B = B.map emb := by
  ext v
  rw [mem_inside, Submodule.mem_map]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨_, h1, ?_⟩
    show (Fin.snoc (fun i => v (Fin.castSucc i)) 0 : Fin (n+1) → F) = v
    rw [← h2]
    exact Fin.snoc_init_self v
  · rintro ⟨b, hb, rfl⟩
    show (fun i => (Fin.snoc b 0 : Fin (n+1) → F) (Fin.castSucc i)) ∈ B ∧
      (Fin.snoc b 0 : Fin (n+1) → F) (Fin.last n) = 0
    rw [snoc_cs, snoc_last]
    exact ⟨hb, rfl⟩

theorem part2 (B : Submodule F (Fin n → F)) (x : Fin n → F) :
    ¬ crossSub B x ≤ hyperplane F n ∧
      crossSub B x ⊓ hyperplane F n = insideSub B ∧
      Module.finrank F (crossSub B x) = Module.finrank F B + 1 := by
  have hw : (Fin.snoc x 1 : Fin (n+1) → F) ∈ crossSub B x := by
    rw [mem_cross, snoc_cs, snoc_last]; simp
  refine ⟨fun h => ?_, ?_, ?_⟩
  · have := h hw
    rw [mem_hyp, snoc_last] at this
    exact one_ne_zero this
  · ext v
    rw [Submodule.mem_inf, mem_cross, mem_hyp, mem_inside]
    constructor
    · rintro ⟨h1, h2⟩
      rw [h2, zero_smul, sub_zero] at h1
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by rw [h2, zero_smul, sub_zero]; exact h1, h2⟩
  · have hdisj : insideSub B ⊓ Submodule.span F {(Fin.snoc x 1 : Fin (n+1) → F)} = ⊥ := by
      rw [eq_bot_iff]
      intro v hv
      rw [Submodule.mem_inf] at hv
      obtain ⟨h1, h2⟩ := hv
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 h2
      rw [mem_inside] at h1
      have : c = 0 := by simpa using h1.2
      simp [this]
    have hne : (Fin.snoc x 1 : Fin (n+1) → F) ≠ 0 := by
      intro h
      have := congrFun h (Fin.last n)
      simp at this
    have key := Submodule.finrank_sup_add_finrank_inf_eq (insideSub B)
      (Submodule.span F {(Fin.snoc x 1 : Fin (n+1) → F)})
    rw [hdisj, finrank_bot, add_zero, finrank_span_singleton hne] at key
    have hB : Module.finrank F (insideSub B) = Module.finrank F B := by
      rw [inside_eq_map]
      exact ((Submodule.equivMapOfInjective _ emb_inj B).finrank_eq).symm
    unfold crossSub
    omega

theorem part1 (U : Submodule F (Fin (n+1) → F)) (hU : ¬ U ≤ hyperplane F n) :
    ∃ B : Submodule F (Fin n → F), ∃ x : Fin n → F, U = crossSub B x ∧
      ∀ (B' : Submodule F (Fin n → F)) (x' : Fin n → F),
        U = crossSub B' x' → B' = B ∧ x' - x ∈ B := by
  obtain ⟨u, huU, hu⟩ := Set.not_subset.1 hU
  rw [SetLike.mem_coe, mem_hyp] at hu
  set w := (u (Fin.last n))⁻¹ • u
  have hwU : w ∈ U := U.smul_mem _ huU
  have hwl : w (Fin.last n) = 1 := by simp [w, hu]
  set x : Fin n → F := fun i => w (Fin.castSucc i)
  have hwx : w = Fin.snoc x 1 := by
    rw [← hwl]; exact (Fin.snoc_init_self w).symm
  set B := U.comap emb
  have hUB : U = crossSub B x := by
    ext v
    rw [mem_cross]
    show v ∈ U ↔ (emb ((fun i => v (Fin.castSucc i)) - v (Fin.last n) • x)) ∈ U
    have : emb ((fun i => v (Fin.castSucc i)) - v (Fin.last n) • x) = v - v (Fin.last n) • w := by
      rw [hwx]
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [emb]
    rw [this]
    constructor
    · intro h; exact U.sub_mem h (U.smul_mem _ hwU)
    · intro h
      have := U.add_mem h (U.smul_mem (v (Fin.last n)) hwU)
      simpa using this
  refine ⟨B, x, hUB, fun B' x' h => ?_⟩
  have hBB : B' = B := by
    ext b
    have e1 : b ∈ B' ↔ emb b ∈ crossSub B' x' := by
      rw [mem_cross]; show _ ↔ (fun i => (Fin.snoc b 0 : Fin (n+1) → F) (Fin.castSucc i)) -
        (Fin.snoc b 0 : Fin (n+1) → F) (Fin.last n) • x' ∈ B'
      rw [snoc_cs, snoc_last]; simp
    rw [e1, ← h]
    rfl
  refine ⟨hBB, ?_⟩
  have := (part3 B' B x' x).1 (by rw [← h, ← hUB])
  rw [hBB] at this
  exact this.2

end E8L

set_option linter.unusedSectionVars false
namespace E8

open E8L

variable {F : Type} [Field F] {n : ℕ}

theorem fin_inside (B : Submodule F (Fin n → F)) :
    Module.finrank F (insideSub B) = Module.finrank F B := by
  rw [inside_eq_map]
  exact ((Submodule.equivMapOfInjective _ emb_inj B).finrank_eq).symm

theorem inside_le_iff (B₁ B₂ : Submodule F (Fin n → F)) :
    insideSub B₁ ≤ insideSub B₂ ↔ B₁ ≤ B₂ := by
  rw [inside_eq_map, inside_eq_map]
  exact Submodule.map_le_map_iff_of_injective emb_inj B₁ B₂

theorem le_inside (U : Submodule F (Fin (n+1) → F)) (D : Submodule F (Fin n → F))
    (h : U ≤ insideSub D) : U = insideSub (U.comap emb) := by
  rw [inside_eq_map, Submodule.map_comap_eq]
  refine (inf_eq_right.2 ?_).symm
  refine h.trans ?_
  rw [inside_eq_map]
  exact LinearMap.map_le_range

theorem inside_le_hyp (D : Submodule F (Fin n → F)) : insideSub D ≤ hyperplane F n := by
  intro v hv
  rw [mem_inside] at hv
  rw [mem_hyp]; exact hv.2

theorem cross_eq (B : Submodule F (Fin n → F)) (y₁ y₂ : Fin n → F) (h : y₁ - y₂ ∈ B) :
    crossSub B y₁ = crossSub B y₂ := by
  apply le_antisymm
  · exact (part3 _ _ _ _).2 ⟨le_rfl, h⟩
  · refine (part3 _ _ _ _).2 ⟨le_rfl, ?_⟩
    have := B.neg_mem h
    simpa using this

theorem pre_imp (B D : Submodule F (Fin n → F)) (y x : Fin n → F)
    (h : B.mkQ ⁻¹' {Submodule.Quotient.mk y} ⊆ D.mkQ ⁻¹' {Submodule.Quotient.mk x}) :
    y - x ∈ D := by
  have hy : y ∈ B.mkQ ⁻¹' {Submodule.Quotient.mk y} := rfl
  have := h hy
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Submodule.mkQ_apply] at this
  exact (Submodule.Quotient.eq D).1 this

theorem pre_of (B D : Submodule F (Fin n → F)) (y x : Fin n → F) (hB : B ≤ D) (h : y - x ∈ D) :
    B.mkQ ⁻¹' {Submodule.Quotient.mk y} ⊆ D.mkQ ⁻¹' {Submodule.Quotient.mk x} := by
  intro z hz
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Submodule.mkQ_apply] at hz ⊢
  have h1 := hB ((Submodule.Quotient.eq B).1 hz)
  refine (Submodule.Quotient.eq D).2 ?_
  have := D.add_mem h1 h
  simpa using this

theorem out_mk (B : Submodule F (Fin n → F)) (c : (Fin n → F) ⧸ B) :
    Submodule.Quotient.mk (Quotient.out c) = c := Quotient.out_eq c

open Classical in
theorem inside_sum [Fintype F] {k : ℕ} {A : Type*} [AddCommMonoid A] (f : SubLE F (n+1) k → A)
    (f₀ : SubLE F n k → A)
    (hf₀ : ∀ (B : SubLE F n k) (U : SubLE F (n+1) k), U.1 = insideSub B.1 → f₀ B = f U)
    (D : SubLE F n k) :
    (∑ U : SubLE F (n+1) k, if U.1 ≤ insideSub D.1 then f U else 0) = zeta f₀ D := by
  classical
  unfold zeta
  symm
  refine Finset.sum_bij_ne_zero
    (fun B _ _ => (⟨insideSub B.1, by rw [fin_inside]; exact B.2⟩ : SubLE F (n+1) k))
    (fun _ _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro B₁ _ _ B₂ _ _ h
    have h' : insideSub B₁.1 = insideSub B₂.1 := congrArg Subtype.val h
    apply Subtype.ext
    apply le_antisymm
    · exact (inside_le_iff _ _).1 h'.le
    · exact (inside_le_iff _ _).1 h'.ge
  · intro U _ hU
    have hle : U.1 ≤ insideSub D.1 := by
      by_contra hc; exact hU (if_neg hc)
    have hUe := le_inside U.1 D.1 hle
    have hdim : Module.finrank F (U.1.comap emb) ≤ k := by
      rw [← fin_inside, ← hUe]; exact U.2
    refine ⟨⟨U.1.comap emb, hdim⟩, Finset.mem_univ _, ?_, ?_⟩
    · have : U.1.comap emb ≤ D.1 := by
        rw [← inside_le_iff, ← hUe]; exact hle
      rw [if_pos this]
      rw [hf₀ ⟨U.1.comap emb, hdim⟩ U hUe]
      exact fun h0 => hU (by rw [if_pos hle]; exact h0)
    · exact Subtype.ext hUe.symm
  · intro B _ _
    have := hf₀ B ⟨insideSub B.1, by rw [fin_inside]; exact B.2⟩ rfl
    show (if B.1 ≤ D.1 then f₀ B else 0) = (if insideSub B.1 ≤ insideSub D.1 then f _ else 0)
    simp only [inside_le_iff, this]

end E8

namespace E8
open E8L

open Classical in
theorem cross_sum (F : Type) [Field F] [Fintype F] [DecidableEq F] (n k : ℕ) (hk : 1 ≤ k)
    {A : Type*} [AddCommMonoid A] (f : SubLE F (n+1) k → A)
    (f₁ : (B : SubLE F n (k - 1)) → (Fin n → F) ⧸ B.1 → A)
    (hf₁ : ∀ (B : SubLE F n (k - 1)) (x : Fin n → F) (U : SubLE F (n+1) k),
      U.1 = crossSub B.1 x → f₁ B (Submodule.Quotient.mk x) = f U)
    (D : SubLE F n (k - 1)) (x : Fin n → F) :
    (∑ U : SubLE F (n+1) k,
      if U.1 ≤ crossSub D.1 x ∧ ¬ U.1 ≤ hyperplane F n then f U else 0) =
      cosetSum f₁ D (Submodule.Quotient.mk x) := by
  have hdim : ∀ (B : SubLE F n (k - 1)) (y : Fin n → F),
      Module.finrank F (crossSub B.1 y) ≤ k := by
    intro B y
    rw [(part2 B.1 y).2.2]
    have := B.2; omega
  let i' : (Σ B : SubLE F n (k - 1), (Fin n → F) ⧸ B.1) → SubLE F (n+1) k :=
    fun p => ⟨crossSub p.1.1 (Quotient.out p.2), hdim _ _⟩
  let φ : (Σ B : SubLE F n (k - 1), (Fin n → F) ⧸ B.1) → A := fun p =>
    if p.1.1 ≤ D.1 then
      (if (p.1.1.mkQ ⁻¹' {p.2} ⊆ D.1.mkQ ⁻¹' {Submodule.Quotient.mk x}) then f₁ p.1 p.2 else 0)
    else 0
  let g : SubLE F (n+1) k → A := fun U =>
    if U.1 ≤ crossSub D.1 x ∧ ¬ U.1 ≤ hyperplane F n then f U else 0
  have hval : ∀ p, φ p = g (i' p) := by
    rintro ⟨B, c⟩
    set y := Quotient.out c with hy
    have hc : Submodule.Quotient.mk y = c := out_mk B.1 c
    have hnot : ¬ crossSub B.1 y ≤ hyperplane F n := (part2 B.1 y).1
    show (if B.1 ≤ D.1 then
      (if (B.1.mkQ ⁻¹' {c} ⊆ D.1.mkQ ⁻¹' {Submodule.Quotient.mk x}) then f₁ B c else 0)
      else 0) = (if crossSub B.1 y ≤ crossSub D.1 x ∧ ¬ crossSub B.1 y ≤ hyperplane F n
        then f ⟨crossSub B.1 y, hdim _ _⟩ else 0)
    rw [part3]
    by_cases hB : B.1 ≤ D.1
    · rw [if_pos hB]
      have hiff : (B.1.mkQ ⁻¹' {c} ⊆ D.1.mkQ ⁻¹' {Submodule.Quotient.mk x}) ↔ y - x ∈ D.1 := by
        rw [← hc]
        exact ⟨pre_imp _ _ _ _, pre_of _ _ _ _ hB⟩
      by_cases hyx : y - x ∈ D.1
      · rw [if_pos (hiff.2 hyx), if_pos ⟨⟨hB, hyx⟩, hnot⟩]
        rw [← hc]
        exact hf₁ B y _ rfl
      · rw [if_neg (fun h => hyx (hiff.1 h)), if_neg (fun h => hyx h.1.2)]
    · rw [if_neg hB, if_neg (fun h => hB h.1.1)]
  unfold cosetSum
  have e1 : (∑ B : SubLE F n (k - 1), if B.1 ≤ D.1 then
      ∑ c' : (Fin n → F) ⧸ B.1,
        (if (B.1.mkQ ⁻¹' {c'} ⊆ D.1.mkQ ⁻¹' {Submodule.Quotient.mk x}) then f₁ B c' else 0)
      else 0) = ∑ B : SubLE F n (k - 1), ∑ c' : (Fin n → F) ⧸ B.1, φ ⟨B, c'⟩ := by
    refine Finset.sum_congr rfl (fun B _ => ?_)
    by_cases hB : B.1 ≤ D.1
    · rw [if_pos hB]
      refine Finset.sum_congr rfl (fun c _ => ?_)
      show _ = if B.1 ≤ D.1 then _ else _
      rw [if_pos hB]
    · rw [if_neg hB]
      symm
      refine Finset.sum_eq_zero (fun c _ => ?_)
      show (if B.1 ≤ D.1 then _ else _) = _
      rw [if_neg hB]
  rw [e1, Finset.sum_sigma']
  symm
  refine Finset.sum_bij_ne_zero (fun p _ _ => i' p) (fun _ _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · rintro ⟨B₁, c₁⟩ _ _ ⟨B₂, c₂⟩ _ _ h
    have h' : crossSub B₁.1 (Quotient.out c₁) = crossSub B₂.1 (Quotient.out c₂) :=
      congrArg Subtype.val h
    have h12 := (part3 _ _ _ _).1 h'.le
    have h21 := (part3 _ _ _ _).1 h'.ge
    have hBB : B₁ = B₂ := Subtype.ext (le_antisymm h12.1 h21.1)
    subst hBB
    have : c₁ = c₂ := by
      rw [← out_mk B₁.1 c₁, ← out_mk B₁.1 c₂]
      exact (Submodule.Quotient.eq _).2 h12.2
    rw [this]
  · intro U _ hU
    have hg : U.1 ≤ crossSub D.1 x ∧ ¬ U.1 ≤ hyperplane F n := by
      by_contra hc; exact hU (if_neg hc)
    obtain ⟨B, y, hUe, -⟩ := part1 U.1 hg.2
    have hBd : Module.finrank F B ≤ k - 1 := by
      have h1 := U.2
      rw [hUe, (part2 B y).2.2] at h1
      omega
    let B' : SubLE F n (k - 1) := ⟨B, hBd⟩
    have hi : i' ⟨B', Submodule.Quotient.mk y⟩ = U := by
      apply Subtype.ext
      show crossSub B (Quotient.out (Submodule.Quotient.mk y : (Fin n → F) ⧸ B)) = U.1
      rw [hUe]
      apply cross_eq
      exact (Submodule.Quotient.eq B).1 (out_mk B _)
    refine ⟨⟨B', Submodule.Quotient.mk y⟩, Finset.mem_sigma.2 ⟨Finset.mem_univ _,
      Finset.mem_univ _⟩, ?_, hi⟩
    rw [hval, hi]; exact hU
  · intro p _ _
    exact hval p

end E8

end SubspaceConv

open SubspaceConv in
theorem solution (F : Type) [Field F] [Fintype F] [DecidableEq F] (n k : ℕ)
    {A : Type*} [AddCommMonoid A] (f : SubLE F (n+1) k → A)
    (f₀ : SubLE F n k → A)
    (hf₀ : ∀ (B : SubLE F n k) (U : SubLE F (n+1) k), U.1 = insideSub B.1 → f₀ B = f U)
    (f₁ : (B : SubLE F n (k - 1)) → (Fin n → F) ⧸ B.1 → A)
    (hf₁ : ∀ (B : SubLE F n (k - 1)) (x : Fin n → F) (U : SubLE F (n+1) k),
      U.1 = crossSub B.1 x → f₁ B (Submodule.Quotient.mk x) = f U) :
    (∀ (D : SubLE F n k) (W : SubLE F (n+1) k), W.1 = insideSub D.1 → zeta f W = zeta f₀ D) ∧
    (∀ (D : SubLE F n (k - 1)) (D' : SubLE F n k) (x : Fin n → F) (W : SubLE F (n+1) k),
      D'.1 = D.1 → W.1 = crossSub D.1 x →
        zeta f W = zeta f₀ D' + cosetSum f₁ D (Submodule.Quotient.mk x)) := by
  classical
  refine ⟨fun D W hW => ?_, fun D D' x W hD hW => ?_⟩
  · rw [← E8.inside_sum f f₀ hf₀ D]
    unfold zeta
    rw [hW]
  · have hk : 1 ≤ k := by
      by_contra h0
      have h1 := W.2
      rw [hW, (E8L.part2 D.1 x).2.2] at h1
      omega
    rw [← E8.inside_sum f f₀ hf₀ D', ← E8.cross_sum F n k hk f f₁ hf₁ D x, hD]
    unfold zeta
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun U _ => ?_)
    have hinf := (E8L.part2 D.1 x).2.1
    by_cases hH : U.1 ≤ hyperplane F n
    · have hiff : U.1 ≤ W.1 ↔ U.1 ≤ insideSub D.1 := by
        rw [hW, ← hinf]
        exact ⟨fun h => le_inf h hH, fun h => h.trans inf_le_left⟩
      by_cases hU : U.1 ≤ W.1
      · rw [if_pos hU, if_pos (hiff.1 hU), if_neg (fun h => h.2 hH), add_zero]
      · rw [if_neg hU, if_neg (fun h => hU (hiff.2 h)), if_neg (fun h => hU (hW ▸ h.1)), add_zero]
    · have hni : ¬ U.1 ≤ insideSub D.1 := fun h => hH (h.trans (E8.inside_le_hyp _))
      rw [if_neg hni, zero_add]
      by_cases hU : U.1 ≤ W.1
      · rw [if_pos hU, if_pos ⟨hW ▸ hU, hH⟩]
      · rw [if_neg hU, if_neg (fun h => hU (hW ▸ h.1))]

#print axioms solution
