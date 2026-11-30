-- Prove2me | solution 1 for LefebvreVariations.omega_jonsson_function_exists
-- status  : ACCEPTED   (prove)
-- author  : @teargosling
-- created : 2026-11-27T22:26:09.262302+00:00
-- url     : https://prove2.me/submissions/43067e3c-9836-4266-95e4-b105bf290a90

import Mathlib.SetTheory.Cardinal.Ordinal
import Mathlib.Data.Set.Card

set_option autoImplicit false

universe u

open scoped Classical

namespace ErdosHajnalOmegaJonsson

/-! ### Part 1: Countable-target `ω`-Jónsson function on any type -/

/-- Equivalence relation of finite symmetric difference on sets. -/
private def FinDiffEqv {α : Type u} (S T : Set α) : Prop :=
  (S \ T).Finite ∧ (T \ S).Finite

private def finDiffSetoid (α : Type u) : Setoid (Set α) where
  r := FinDiffEqv
  iseqv :=
    { refl := fun _ => ⟨by simp, by simp⟩
      symm := fun h => ⟨h.2, h.1⟩
      trans := fun {S T U} h1 h2 =>
        ⟨(h1.1.union h2.1).subset fun x hx => by
            by_cases hxt : x ∈ T
            · exact Or.inr ⟨hxt, hx.2⟩
            · exact Or.inl ⟨hx.1, hxt⟩,
          (h2.2.union h1.2).subset fun x hx => by
            by_cases hxt : x ∈ T
            · exact Or.inr ⟨hxt, hx.2⟩
            · exact Or.inl ⟨hx.1, hxt⟩⟩ }

/-- Canonical representative of each finite-difference equivalence class. -/
private noncomputable def finRep {α : Type u} (S : Set α) : Set α :=
  @Quotient.out _ (finDiffSetoid α) (@Quotient.mk _ (finDiffSetoid α) S)

private lemma finRep_eqv {α : Type u} (S : Set α) : FinDiffEqv S (finRep S) :=
  (finDiffSetoid α).symm (@Quotient.mk_out _ (finDiffSetoid α) S)

private lemma finRep_eq_of_eqv {α : Type u} {S T : Set α} (h : FinDiffEqv S T) :
    finRep S = finRep T := by
  unfold finRep
  congr 1
  exact @Quotient.sound _ (finDiffSetoid α) S T h

/-- Universal `ℕ`-valued `ω`-Jónsson function on any type `α`:
on every infinite subset `B ⊆ α`, `natJonsson` hits every `n : ℕ` on a countably infinite subset of `B`. -/
private noncomputable def natJonsson {α : Type u} (S : Set α) : ℕ :=
  (S \ finRep S).ncard

private lemma natJonsson_surj {α : Type u} {B : Set α} (hB : B.Infinite) (n : ℕ) :
    ∃ S : Set α, S ⊆ B ∧ S.Infinite ∧ S.Countable ∧ natJonsson S = n := by
  let ι : ℕ ↪ B := hB.natEmbedding
  let A₁ : Set α := Set.range (fun k : ℕ => (ι (2 * k)).val)
  have hA₁_sub : A₁ ⊆ B := by
    rintro _ ⟨k, rfl⟩; exact (ι (2 * k)).property
  have hA₁_inj : Function.Injective (fun k : ℕ => (ι (2 * k)).val) := fun k₁ k₂ h => by
    have := ι.injective (Subtype.ext h); omega
  have hA₁_inf : A₁.Infinite := Set.infinite_range_of_injective hA₁_inj
  have hA₁_cnt : A₁.Countable := Set.countable_range _
  have hBdiff_inf : (B \ A₁).Infinite := by
    have hodd_inj : Function.Injective (fun k : ℕ => (ι (2 * k + 1)).val) := fun k₁ k₂ h => by
      have := ι.injective (Subtype.ext h); omega
    refine (Set.infinite_range_of_injective hodd_inj).mono ?_
    rintro _ ⟨k, rfl⟩
    refine ⟨(ι (2 * k + 1)).property, ?_⟩
    rintro ⟨j, hj⟩
    have := ι.injective (Subtype.ext hj)
    omega
  let R₁ : Set α := finRep A₁
  have hR₁_eqv : FinDiffEqv A₁ R₁ := finRep_eqv A₁
  have hBminusR₁_inf : (B \ R₁).Infinite := by
    refine (hBdiff_inf.sdiff hR₁_eqv.2).mono ?_
    rintro x ⟨⟨hxB, hxA₁⟩, hxRA⟩
    exact ⟨hxB, fun hxR => hxRA ⟨hxR, hxA₁⟩⟩
  obtain ⟨u, hu_sub, hu_card⟩ := hBminusR₁_inf.exists_subset_card_eq n
  let S₀ : Set α := A₁ ∩ R₁
  have hS₀_eq : S₀ = A₁ \ (A₁ \ R₁) := by
    ext x; simp [S₀]
  have hS₀_inf : S₀.Infinite := hS₀_eq ▸ hA₁_inf.sdiff hR₁_eqv.1
  have hS₀_cnt : S₀.Countable := hA₁_cnt.mono Set.inter_subset_left
  let S : Set α := S₀ ∪ (u : Set α)
  have hS_sub : S ⊆ B := Set.union_subset (Set.inter_subset_left.trans hA₁_sub)
    (hu_sub.trans Set.sdiff_subset)
  have hS_inf : S.Infinite := hS₀_inf.mono Set.subset_union_left
  have hS_cnt : S.Countable := hS₀_cnt.union u.countable_toSet
  have hS_eqv_S₀ : FinDiffEqv S S₀ := by
    refine ⟨u.finite_toSet.subset ?_, Set.finite_empty.subset ?_⟩
    · intro x hx
      rcases hx.1 with h | h
      · exact absurd h hx.2
      · exact h
    · intro x hx
      exact absurd (Or.inl hx.1) hx.2
  have hS₀_eqv_A₁ : FinDiffEqv S₀ A₁ := by
    refine ⟨Set.finite_empty.subset ?_, hR₁_eqv.1.subset ?_⟩
    · intro x hx
      exact absurd hx.1.1 hx.2
    · intro x hx
      exact ⟨hx.1, fun hxR => hx.2 ⟨hx.1, hxR⟩⟩
  have hS_eqv_A₁ : FinDiffEqv S A₁ := (finDiffSetoid α).trans hS_eqv_S₀ hS₀_eqv_A₁
  have hrepS : finRep S = R₁ := finRep_eq_of_eqv hS_eqv_A₁
  have hdiff : S \ finRep S = (u : Set α) := by
    rw [hrepS]
    ext x
    constructor
    · rintro ⟨hxS₀ | hxu, hxR₁⟩
      · exact absurd hxS₀.2 hxR₁
      · exact hxu
    · intro hxu
      exact ⟨Or.inr hxu, (hu_sub hxu).2⟩
  refine ⟨S, hS_sub, hS_inf, hS_cnt, ?_⟩
  simp [natJonsson, hdiff, hu_card]

/-! ### Part 2: Tail equivalence and packing countably many functions on `ℕ ↪o α` -/

/-- Two strictly increasing `ω`-sequences have the same tail up to a finite shift. -/
private def TailEqv {α : Type u} [Preorder α] (s t : ℕ ↪o α) : Prop :=
  ∃ m k : ℕ, ∀ i : ℕ, s (m + i) = t (k + i)

private def tailSetoid (α : Type u) [Preorder α] : Setoid (ℕ ↪o α) where
  r := TailEqv
  iseqv :=
    { refl := fun _ => ⟨0, 0, fun _ => rfl⟩
      symm := fun ⟨m, k, h⟩ => ⟨k, m, fun i => (h i).symm⟩
      trans := fun {s t u} ⟨m₁, k₁, h₁⟩ ⟨m₂, k₂, h₂⟩ =>
        ⟨m₁ + (max k₁ m₂ - k₁), k₂ + (max k₁ m₂ - m₂), fun i => by
          have e1 : m₁ + (max k₁ m₂ - k₁) + i = m₁ + (max k₁ m₂ - k₁ + i) := by omega
          have e2 : k₁ + (max k₁ m₂ - k₁ + i) = max k₁ m₂ + i := by omega
          have e3 : m₂ + (max k₁ m₂ - m₂ + i) = max k₁ m₂ + i := by omega
          have e4 : k₂ + (max k₁ m₂ - m₂) + i = k₂ + (max k₁ m₂ - m₂ + i) := by omega
          rw [e1, h₁, e2, ← e3, h₂, e4]⟩ }

private noncomputable def tailRep {α : Type u} [Preorder α] (s : ℕ ↪o α) : ℕ ↪o α :=
  @Quotient.out _ (tailSetoid α) (@Quotient.mk _ (tailSetoid α) s)

private lemma tailRep_eqv {α : Type u} [Preorder α] (s : ℕ ↪o α) : TailEqv s (tailRep s) :=
  (tailSetoid α).symm (@Quotient.mk_out _ (tailSetoid α) s)

private lemma tailRep_eq_of_eqv {α : Type u} [Preorder α] {s t : ℕ ↪o α} (h : TailEqv s t) :
    tailRep s = tailRep t := by
  unfold tailRep
  congr 1
  exact @Quotient.sound _ (tailSetoid α) s t h

/-- Two order embeddings `ℕ ↪o α` with the same range are equal. -/
private lemma orderEmb_eq_of_range_eq {α : Type u} [LinearOrder α] {s t : ℕ ↪o α}
    (hr : Set.range s = Set.range t) : s = t := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have h1 : t n ≤ s n := by
      have hm : s n ∈ Set.range t := hr ▸ Set.mem_range_self n
      obtain ⟨k, hk⟩ := hm
      by_cases hkn : k < n
      · have heq := ih k hkn
        have hlt : s k < s n := s.strictMono hkn
        rw [heq, hk] at hlt
        exact absurd hlt (lt_irrefl _)
      · rw [← hk]
        exact t.monotone (by omega)
    have h2 : s n ≤ t n := by
      have hm : t n ∈ Set.range s := hr.symm ▸ Set.mem_range_self n
      obtain ⟨k, hk⟩ := hm
      by_cases hkn : k < n
      · have heq := ih k hkn
        have hlt : t k < t n := t.strictMono hkn
        rw [← heq, hk] at hlt
        exact absurd hlt (lt_irrefl _)
      · rw [← hk]
        exact s.monotone (by omega)
    exact le_antisymm h2 h1

/-- Elements of `S` that have only finitely many strictly smaller elements in `S`. -/
private def initPart {α : Type u} [LinearOrder α] (S : Set α) : Set α :=
  {x ∈ S | {y ∈ S | y < x}.Finite}

/-- For any infinite subset `C` of a well-ordered type, `initPart C` is a countably infinite
initial segment of `C` strictly below every element of `C \ initPart C`. -/
private lemma initPart_props {α : Type u} [LinearOrder α] [WellFoundedLT α]
    {C : Set α} (hC : C.Infinite) :
    initPart C ⊆ C ∧ (initPart C).Infinite ∧ (initPart C).Countable ∧
      (∀ x ∈ initPart C, ∀ y ∈ C \ initPart C, x < y) := by
  refine ⟨fun _ hx => hx.1, ?_, ?_, ?_⟩
  · -- `initPart C` is infinite
    intro hfin
    have hne : (C \ initPart C).Nonempty := (hC.sdiff hfin).nonempty
    let m := wellFounded_lt.min (C \ initPart C) hne
    have hm : m ∈ C \ initPart C := wellFounded_lt.min_mem (C \ initPart C) hne
    have hsub : {y ∈ C | y < m} ⊆ initPart C := by
      intro y ⟨hyC, hym⟩
      by_contra hyn
      exact wellFounded_lt.not_lt_min (C \ initPart C) ⟨hyC, hyn⟩ hym
    exact hm.2 ⟨hm.1, hfin.subset hsub⟩
  · -- `initPart C` is countable via the injection `x ↦ ({y ∈ C | y < x}).ncard`
    have hinj : Function.Injective (fun x : initPart C => ({y ∈ C | y < x.val}).ncard) := by
      intro x₁ x₂ h
      dsimp only at h
      by_contra hne
      have hne' : x₁.val ≠ x₂.val := fun heq => hne (Subtype.ext heq)
      rcases lt_or_gt_of_ne hne' with hlt | hlt
      · have hss : {y ∈ C | y < x₁.val} ⊂ {y ∈ C | y < x₂.val} :=
          ⟨fun y ⟨hyC, hy1⟩ => ⟨hyC, lt_trans hy1 hlt⟩,
            fun hsub => lt_irrefl x₁.val (hsub ⟨x₁.property.1, hlt⟩).2⟩
        have hlt_card := Set.ncard_lt_ncard hss x₂.property.2
        omega
      · have hss : {y ∈ C | y < x₂.val} ⊂ {y ∈ C | y < x₁.val} :=
          ⟨fun y ⟨hyC, hy2⟩ => ⟨hyC, lt_trans hy2 hlt⟩,
            fun hsub => lt_irrefl x₂.val (hsub ⟨x₂.property.1, hlt⟩).2⟩
        have hlt_card := Set.ncard_lt_ncard hss x₁.property.2
        omega
    exact Set.countable_iff_exists_injective.mpr ⟨_, hinj⟩
  · -- Every element of `initPart C` lies strictly below every element of `C \ initPart C`
    intro x hx y ⟨hyC, hyn⟩
    by_contra hle
    have hyx : y ≤ x := not_lt.mp hle
    have hfin : {z ∈ C | z < y}.Finite :=
      hx.2.subset fun z ⟨hzC, hzy⟩ => ⟨hzC, lt_of_lt_of_le hzy hyx⟩
    exact hyn ⟨hyC, hfin⟩

/-- Pack a countable family of functions `F : ℕ → (ℕ ↪o α) → α` into a single function `Set α → α`. -/
private noncomputable def packFun {α : Type u} [LinearOrder α] (d₀ : α)
    (F : ℕ → (ℕ ↪o α) → α) (S : Set α) : α :=
  if h : ∃ t : ℕ ↪o α, Set.range t = S \ initPart S then
    F (natJonsson (initPart S)) (Classical.choose h)
  else
    d₀

private lemma packFun_hits {α : Type u} [LinearOrder α] [WellFoundedLT α]
    (d₀ : α) (F : ℕ → (ℕ ↪o α) → α) {C : Set α} (hC : C.Infinite)
    (k : ℕ) (t : ℕ ↪o α) (ht : Set.range t ⊆ C \ initPart C) :
    ∃ S : Set α, S ⊆ C ∧ S.Infinite ∧ S.Countable ∧ packFun d₀ F S = F k t := by
  obtain ⟨hB₀_sub, hB₀_inf, _, hB₀_lt⟩ := initPart_props hC
  obtain ⟨u, hu_sub, hu_inf, hu_cnt, hu_val⟩ := natJonsson_surj hB₀_inf k
  let S : Set α := u ∪ Set.range t
  have hS_sub : S ⊆ C := Set.union_subset (hu_sub.trans hB₀_sub) (ht.trans Set.sdiff_subset)
  have hS_inf : S.Infinite := hu_inf.mono Set.subset_union_left
  have hS_cnt : S.Countable := hu_cnt.union (Set.countable_range t)
  have hinit : initPart S = u := by
    ext x
    constructor
    · intro ⟨hxS, hfin⟩
      rcases hxS with hxu | hxt
      · exact hxu
      · exfalso
        have hu_sub_lt : u ⊆ {y ∈ S | y < x} := fun y hyu =>
          ⟨Or.inl hyu, hB₀_lt y (hu_sub hyu) x (ht hxt)⟩
        exact hu_inf (hfin.subset hu_sub_lt)
    · intro hxu
      refine ⟨Or.inl hxu, (hu_sub hxu).2.subset ?_⟩
      intro y ⟨hyS, hyx⟩
      exact ⟨hS_sub hyS, hyx⟩
  have htail : S \ initPart S = Set.range t := by
    rw [hinit]
    ext x
    constructor
    · rintro ⟨hxu | hxt, hnxu⟩
      · exact absurd hxu hnxu
      · exact hxt
    · intro hxt
      exact ⟨Or.inr hxt, fun hxu => lt_irrefl x (hB₀_lt x (hu_sub hxu) x (ht hxt))⟩
  have hex : ∃ t' : ℕ ↪o α, Set.range t' = S \ initPart S := ⟨t, htail.symm⟩
  have hchoose : Classical.choose hex = t :=
    orderEmb_eq_of_range_eq ((Classical.choose_spec hex).trans htail)
  refine ⟨S, hS_sub, hS_inf, hS_cnt, ?_⟩
  rw [packFun, dif_pos hex, hchoose, hinit, hu_val]

/-! ### Part 3: Cardinality preservation under removing smaller sets -/

private lemma card_diff_lt {α : Type u} {A B : Set α}
    (hA_inf : Cardinal.aleph0 ≤ Cardinal.mk A) (hB_lt : Cardinal.mk B < Cardinal.mk A) :
    Cardinal.mk (A \ B : Set α) = Cardinal.mk A := by
  apply le_antisymm
  · exact Cardinal.mk_le_mk_of_subset Set.sdiff_subset
  · by_contra hlt
    have hlt' : Cardinal.mk (A \ B : Set α) < Cardinal.mk A := lt_of_not_ge hlt
    have hcov : A ⊆ (A \ B) ∪ B := fun x hx => by
      by_cases h : x ∈ B
      · exact Or.inr h
      · exact Or.inl ⟨hx, h⟩
    have hle : Cardinal.mk A ≤ Cardinal.mk (A \ B : Set α) + Cardinal.mk B :=
      (Cardinal.mk_le_mk_of_subset hcov).trans (Cardinal.mk_union_le _ _)
    exact not_lt_of_ge hle (Cardinal.add_lt_of_lt hA_inf hlt' hB_lt)

/-! ### Part 4: Erdős–Hajnal theorem on an uncountable type `κ` -/

private lemma omega_jonsson_uncountable (κ : Type u) [Infinite κ]
    (huncount : Cardinal.aleph0 < Cardinal.mk κ) :
    ∃ f : Set κ → κ, ∀ A : Set κ, Cardinal.mk A = Cardinal.mk κ → ∀ b : κ,
      ∃ S : Set κ, S ⊆ A ∧ S.Infinite ∧ S.Countable ∧ f S = b := by
  have hκ_inf : Cardinal.aleph0 ≤ Cardinal.mk κ := le_of_lt huncount
  -- Equip `κ` directly with an initial-ordinal well-ordering `r` (no universe bump!)
  obtain ⟨r, hwo, hord⟩ := Cardinal.exists_ord_eq κ
  let : IsWellOrder κ r := hwo
  let : LinearOrder κ := linearOrderOfSTO r
  have : WellFoundedLT κ := ⟨hwo.wf⟩
  have hlt_iff : ∀ x y : κ, x < y ↔ r x y := fun _ _ => Iff.rfl
  let d₀ : κ := Classical.arbitrary κ
  -- Sequence of tail-representative coordinate functions `F k s = (tailRep s) k`
  let F : ℕ → (ℕ ↪o κ) → κ := fun k s => tailRep s k
  let G : Set κ → κ := packFun d₀ F
  -- Suppose toward a contradiction that `κ` has no `ω`-Jónsson function
  by_contra hNoJ
  push Not at hNoJ
  -- One-step avoidance lemma: inside any `B ⊆ κ` of full cardinality, find `α ∈ B` and
  -- `B' ⊆ {x ∈ B | α < x}` of full cardinality avoiding `α` under every `F k`!
  have hstep : ∀ B : Set κ, Cardinal.mk B = Cardinal.mk κ →
      ∃ α : κ, ∃ B' : Set κ, α ∈ B ∧ B' ⊆ B ∧ (∀ x ∈ B', α < x) ∧
        Cardinal.mk B' = Cardinal.mk κ ∧
        ∀ (k : ℕ) (t : ℕ ↪o κ), Set.range t ⊆ B' → F k t ≠ α := by
    intro B hB_card
    let eB : B ≃ κ := Classical.choice (Cardinal.eq.mp hB_card)
    let bStar : B := eB.symm d₀
    let G_B : Set B → B := fun X =>
      if h : G (Subtype.val '' X) ∈ B then ⟨G (Subtype.val '' X), h⟩ else bStar
    let g : Set κ → κ := fun S => eB (G_B (eB.symm '' S))
    obtain ⟨A, hA_card, b, hb_miss⟩ := hNoJ g
    let φ : κ → κ := fun x => (eB.symm x).val
    have hφ_inj : Function.Injective φ := Subtype.val_injective.comp eB.symm.injective
    let C : Set κ := φ '' A
    have hC_sub : C ⊆ B := by
      rintro _ ⟨a, _, rfl⟩; exact (eB.symm a).property
    have hC_card : Cardinal.mk C = Cardinal.mk κ := by
      rw [Cardinal.mk_image_eq hφ_inj, hA_card]
    let α : κ := (eB.symm b).val
    have hαB : α ∈ B := (eB.symm b).property
    have hG_miss : ∀ S : Set κ, S ⊆ C → S.Infinite → S.Countable → G S ≠ α := by
      intro S hSC hS_inf hS_cnt hGeq
      let X : Set B := {x : B | x.val ∈ S}
      have hvalX : Subtype.val '' X = S := by
        ext z
        constructor
        · rintro ⟨x, hx, rfl⟩; exact hx
        · intro hzS; exact ⟨⟨z, hC_sub (hSC hzS)⟩, hzS, rfl⟩
      let SA : Set κ := eB '' X
      have hSA_sub : SA ⊆ A := by
        rintro _ ⟨x, hxX, rfl⟩
        obtain ⟨a, haA, hax⟩ := hSC hxX
        have hxa : x = eB.symm a := Subtype.ext hax.symm
        rw [hxa, eB.apply_symm_apply]
        exact haA
      have hX_inf : X.Infinite := by
        intro hfin
        exact hS_inf (hvalX ▸ hfin.image Subtype.val)
      have hX_cnt : X.Countable := hS_cnt.preimage Subtype.val_injective
      have hSA_inf : SA.Infinite := hX_inf.image eB.injective.injOn
      have hSA_cnt : SA.Countable := hX_cnt.image eB
      have hsymmSA : eB.symm '' SA = X := by
        ext x
        simp only [SA, Set.mem_image]
        constructor
        · rintro ⟨_, ⟨x', hx', rfl⟩, hx⟩
          rw [eB.symm_apply_apply] at hx
          exact hx ▸ hx'
        · intro hx
          exact ⟨eB x, ⟨x, hx, rfl⟩, eB.symm_apply_apply x⟩
      have hgb : g SA = b := by
        simp only [g, hsymmSA, G_B, hvalX, hGeq, dif_pos hαB]
        have hpair : (⟨α, hαB⟩ : B) = eB.symm b := Subtype.ext rfl
        rw [hpair, eB.apply_symm_apply]
      exact hb_miss SA hSA_sub hSA_inf hSA_cnt hgb
    have hC_inf : C.Infinite :=
      Set.infinite_coe_iff.mp (Cardinal.aleph0_le_mk_iff.mp (hC_card.symm ▸ hκ_inf))
    obtain ⟨_, _, hinit_cnt, _⟩ := initPart_props hC_inf
    let C' : Set κ := C \ initPart C
    have hinit_lt : Cardinal.mk (initPart C) < Cardinal.mk C := by
      rw [hC_card]
      exact lt_of_le_of_lt (Cardinal.mk_le_aleph0_iff.mpr hinit_cnt) huncount
    have hC'_card : Cardinal.mk C' = Cardinal.mk κ := by
      have h1 := card_diff_lt (hC_card.symm ▸ hκ_inf) hinit_lt
      exact h1.trans hC_card
    -- Restrict further to elements strictly greater than `α`
    let B' : Set κ := C' \ Set.Iic α
    have hIic_lt : Cardinal.mk (Set.Iic α : Set κ) < Cardinal.mk C' := by
      rw [hC'_card]
      have hIio_lt : Cardinal.mk (Set.Iio α : Set κ) < Cardinal.mk κ := by
        have hlt_ord : (Ordinal.typein r).toRelEmbedding α < (Cardinal.mk κ).ord := by
          rw [hord]
          exact Ordinal.typein_lt_type r α
        have hcard_lt : ((Ordinal.typein r).toRelEmbedding α).card < Cardinal.mk κ :=
          Cardinal.lt_ord.mp hlt_ord
        rw [Ordinal.card_typein] at hcard_lt
        have heq : Cardinal.mk (Set.Iio α : Set κ) = Cardinal.mk {y : κ // r y α} := by
          refine Cardinal.mk_congr
            { toFun := fun x => ⟨x.val, (hlt_iff x.val α).mp x.property⟩
              invFun := fun y => ⟨y.val, (hlt_iff y.val α).mpr y.property⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
        exact heq ▸ hcard_lt
      have hcov : (Set.Iic α : Set κ) ⊆ Set.Iio α ∪ {α} := fun x hx => by
        rcases lt_or_eq_of_le (Set.mem_Iic.mp hx) with h | rfl
        · exact Or.inl h
        · exact Or.inr rfl
      have hle : Cardinal.mk (Set.Iic α : Set κ) ≤
          Cardinal.mk (Set.Iio α : Set κ) + Cardinal.mk ({α} : Set κ) :=
        (Cardinal.mk_le_mk_of_subset hcov).trans (Cardinal.mk_union_le _ _)
      have hsing_lt : Cardinal.mk ({α} : Set κ) < Cardinal.mk κ := by
        rw [Cardinal.mk_singleton]
        exact lt_trans Cardinal.one_lt_aleph0 huncount
      exact lt_of_le_of_lt hle (Cardinal.add_lt_of_lt hκ_inf hIio_lt hsing_lt)
    have hB'_card : Cardinal.mk B' = Cardinal.mk κ := by
      have h1 := card_diff_lt (hC'_card.symm ▸ hκ_inf) hIic_lt
      exact h1.trans hC'_card
    refine ⟨α, B', hαB, Set.sdiff_subset.trans (Set.sdiff_subset.trans hC_sub),
      fun x hx => lt_of_not_ge hx.2, hB'_card, fun k t ht => ?_⟩
    obtain ⟨S, hSC, hS_inf, hS_cnt, hGS⟩ :=
      packFun_hits d₀ F hC_inf k t (ht.trans Set.sdiff_subset)
    rw [← hGS]
    exact hG_miss S hSC hS_inf hS_cnt
  -- Build a descending chain `A_0 ⊇ A_1 ⊇ ...` of full-cardinality sets with `α_n ∈ A_n`, `α_n < A_{n+1}`,
  -- and `α_n` missed by every `F k` on `A_{n+1}`!
  let State : Type u := {A : Set κ // Cardinal.mk A = Cardinal.mk κ}
  let initState : State := ⟨Set.univ, Cardinal.mk_univ⟩
  let nextAlpha (st : State) : κ := Classical.choose (hstep st.val st.property)
  let nextState (st : State) : State :=
    let h1 := Classical.choose_spec (hstep st.val st.property)
    ⟨Classical.choose h1, (Classical.choose_spec h1).2.2.2.1⟩
  let chain : ℕ → State := fun n => Nat.rec initState (fun _ st => nextState st) n
  let αseq : ℕ → κ := fun n => nextAlpha (chain n)
  have hchain_spec : ∀ n : ℕ,
      αseq n ∈ (chain n).val ∧
      (chain (n + 1)).val ⊆ (chain n).val ∧
      (∀ x ∈ (chain (n + 1)).val, αseq n < x) ∧
      ∀ (k : ℕ) (t : ℕ ↪o κ), Set.range t ⊆ (chain (n + 1)).val → F k t ≠ αseq n := by
    intro n
    have h1 := Classical.choose_spec (hstep (chain n).val (chain n).property)
    have h2 := Classical.choose_spec h1
    exact ⟨h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.2⟩
  have hchain_anti : ∀ {m n : ℕ}, m ≤ n → (chain n).val ⊆ (chain m).val := by
    intro m n hmn
    induction hmn with
    | refl => exact Set.Subset.rfl
    | @step k _ ih => exact (hchain_spec k).2.1.trans ih
  have hα_strict : StrictMono αseq := strictMono_nat_of_lt_succ fun n =>
    (hchain_spec n).2.2.1 (αseq (n + 1)) (hchain_spec (n + 1)).1
  let y : ℕ ↪o κ := OrderEmbedding.ofStrictMono αseq hα_strict
  obtain ⟨m, k, hmk⟩ := tailRep_eqv y
  -- Shifted tail `t(j) = y(m + 1 + j)` lies entirely inside `chain (m + 1)` and has the same tail as `y`!
  let t : ℕ ↪o κ :=
    OrderEmbedding.ofStrictMono (fun j : ℕ => αseq (m + 1 + j))
      (fun j₁ j₂ hj => hα_strict (by omega))
  have ht_sub : Set.range t ⊆ (chain (m + 1)).val := by
    rintro _ ⟨j, rfl⟩
    exact hchain_anti (by omega : m + 1 ≤ m + 1 + j) (hchain_spec (m + 1 + j)).1
  have ht_eqv : TailEqv t y := ⟨0, m + 1, fun i => by
    change αseq (m + 1 + (0 + i)) = αseq (m + 1 + i)
    congr 1; omega⟩
  have hrep_eq : tailRep t = tailRep y := tailRep_eq_of_eqv ht_eqv
  have hhit : F k t = αseq m := by
    change tailRep t k = αseq m
    rw [hrep_eq]
    have h0 := hmk 0
    simpa [y] using h0.symm
  exact (hchain_spec m).2.2.2 k t ht_sub hhit

/-! ### Part 5: Main theorem for every infinite type `κ : Type u` -/

private lemma omega_jonsson_main (κ : Type u) [Infinite κ] :
    ∃ f : Set κ → κ, ∀ A : Set κ, Cardinal.mk A = Cardinal.mk κ → ∀ b : κ,
      ∃ S : Set κ, S ⊆ A ∧ S.Infinite ∧ S.Countable ∧ f S = b := by
  have hinf : Cardinal.aleph0 ≤ Cardinal.mk κ := Cardinal.aleph0_le_mk κ
  rcases eq_or_lt_of_le hinf with hcnt | huncount
  · -- Countably infinite case: `#κ = ℵ₀`
    have hmk_ulift : Cardinal.mk (ULift.{u} ℕ) = Cardinal.aleph0 := by
      rw [Cardinal.mk_uLift, Cardinal.mk_nat, Cardinal.lift_aleph0]
    let e : κ ≃ ULift.{u} ℕ := Classical.choice (Cardinal.eq.mp (hcnt.symm.trans hmk_ulift.symm))
    refine ⟨fun S => e.symm (ULift.up (natJonsson S)), fun A hA b => ?_⟩
    have hA_inf : A.Infinite :=
      Set.infinite_coe_iff.mp (Cardinal.aleph0_le_mk_iff.mp (hA.symm ▸ hinf))
    obtain ⟨S, hSA, hS_inf, hS_cnt, hval⟩ := natJonsson_surj hA_inf (e b).down
    exact ⟨S, hSA, hS_inf, hS_cnt, by dsimp only; rw [hval]; exact e.symm_apply_apply b⟩
  · exact omega_jonsson_uncountable κ huncount

end ErdosHajnalOmegaJonsson

theorem solution (κ : Type u) [Infinite κ] :
    ∃ f : Set κ → κ, ∀ A : Set κ, Cardinal.mk A = Cardinal.mk κ → ∀ b : κ,
      ∃ S : Set κ, S ⊆ A ∧ S.Infinite ∧ S.Countable ∧ f S = b :=
  ErdosHajnalOmegaJonsson.omega_jonsson_main κ
