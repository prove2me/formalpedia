-- Prove2me | solution 1 for MegaQuOpDecoder.static_tanner_graph
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-12T07:21:52.489178+00:00
-- url     : https://prove2.me/submissions/f9d3edf0-aa1d-440e-8947-b2d12684f725

import Mathlib
import Definitions.hex_3a.hex_6c.Def_MegaQuOpDecoder_DEM

set_option autoImplicit false

open Finset MegaQuOpDecoder

private lemma pComb_mem_Icc {a b : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) :
    0 ≤ pComb a b ∧ pComb a b ≤ 1 := by
  unfold pComb
  constructor
  · nlinarith
  · nlinarith

private lemma fold_pComb_mem_Icc {F : Type*} [DecidableEq F] (S : Finset F)
    (b : ℝ) (hb : 0 ≤ b ∧ b ≤ 1) (q : F → ℝ) (hq : ∀ f, 0 ≤ q f ∧ q f ≤ 1) :
    0 ≤ S.fold pComb b q ∧ S.fold pComb b q ≤ 1 := by
  induction S using Finset.induction_on with
  | empty => simpa using hb
  | insert a s ha ih =>
    rw [Finset.fold_insert ha]
    exact pComb_mem_Icc (hq a) ih

private lemma one_sub_two_pComb (a b : ℝ) :
    1 - 2 * pComb a b = (1 - 2 * a) * (1 - 2 * b) := by
  unfold pComb
  ring

private lemma one_sub_two_fold_pComb {F : Type*} [DecidableEq F] (S : Finset F)
    (b : ℝ) (q : F → ℝ) :
    1 - 2 * S.fold pComb b q = (1 - 2 * b) * ∏ f ∈ S, (1 - 2 * q f) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.fold_insert ha, Finset.prod_insert ha, one_sub_two_pComb, ih]
    ring

private lemma zmod2_cases (b : ZMod 2) : b = 0 ∨ b = 1 := by
  fin_cases b
  · left; rfl
  · right; rfl

private lemma syndromeLaw_congr {D E₁ E₂ : Type*} [Fintype D] [DecidableEq D]
    [Fintype E₁] [DecidableEq E₁] [Fintype E₂] [DecidableEq E₂]
    (M₁ : DEM D E₁) (M₂ : DEM D E₂) (e : E₁ ≃ E₂)
    (hcheck : ∀ d x, M₂.check d (e x) = M₁.check d x)
    (hprior : ∀ x, M₂.prior (e x) = M₁.prior x)
    (s : D → ZMod 2) :
    M₁.syndromeLaw s = M₂.syndromeLaw s := by
  unfold DEM.syndromeLaw
  refine Finset.sum_nbij (fun x => x ∘ e.symm) ?_ ?_ ?_ ?_
  · intro x hx
    rw [mem_filter] at hx ⊢
    refine ⟨mem_univ _, ?_⟩
    funext d
    have hmul : M₂.check.mulVec (x ∘ e.symm) d = M₁.check.mulVec x d := by
      simp only [Matrix.mulVec, dotProduct, Function.comp_apply]
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [hcheck d i, Equiv.symm_apply_apply]
    rw [hmul, hx.2]
  · intro x₁ _ x₂ _ h
    funext i
    have := congr_fun h (e i)
    simpa [Function.comp_apply] using this
  · intro y hy
    rw [mem_coe, mem_filter] at hy
    refine ⟨y ∘ e, mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, ?_⟩), ?_⟩
    · funext d
      have hmul : M₁.check.mulVec (y ∘ e) d = M₂.check.mulVec y d := by
        simp only [Matrix.mulVec, dotProduct, Function.comp_apply]
        rw [← Equiv.sum_comp e]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [hcheck d i]
      rw [hmul, hy.2]
    · funext j; simp
  · intro x _
    unfold configProb
    rw [← Equiv.prod_comp e]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    simp [hprior i]

private lemma syndromeLaw_add_one {D E : Type*} [Fintype D] [DecidableEq D]
    [Fintype E] [DecidableEq E]
    (M : DEM D E) (e₀ : E) (r : ℝ) (s : D → ZMod 2) :
    (M.addMechanisms (fun d (_ : Unit) => M.check d e₀) (fun _ => r)).syndromeLaw s =
      (M.withPriors (Function.update M.prior e₀ (pComb (M.prior e₀) r))).syndromeLaw s := by
  let M₁ := M.addMechanisms (fun d (_ : Unit) => M.check d e₀) (fun _ => r)
  let M₂ := M.withPriors (Function.update M.prior e₀ (pComb (M.prior e₀) r))
  let π : (E ⊕ Unit → ZMod 2) → (E → ZMod 2) :=
    fun z e => if e = e₀ then z (Sum.inl e₀) + z (Sum.inr ()) else z (Sum.inl e)
  let lift : (E → ZMod 2) → ZMod 2 → (E ⊕ Unit → ZMod 2) :=
    fun y b => Sum.elim (fun e => if e = e₀ then y e₀ + b else y e) (fun _ => b)
  have hmul : ∀ z : E ⊕ Unit → ZMod 2, M₂.check.mulVec (π z) = M₁.check.mulVec z := by
    intro z
    funext d
    simp only [Matrix.mulVec, dotProduct, M₁, M₂, DEM.addMechanisms, DEM.withPriors,
      Fintype.sum_sum_type, Matrix.fromCols, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr,
      Fintype.sum_unique]
    rw [← Finset.add_sum_erase univ (fun e => M.check d e * π z e) (mem_univ e₀)]
    rw [← Finset.add_sum_erase univ (fun e => M.check d e * z (Sum.inl e)) (mem_univ e₀)]
    have hrest :
        ∑ e ∈ univ.erase e₀, M.check d e * π z e =
          ∑ e ∈ univ.erase e₀, M.check d e * z (Sum.inl e) := by
      refine Finset.sum_congr rfl (fun e he => ?_)
      simp [π, (mem_erase.mp he).1]
    rw [hrest]
    simp only [π, ↓reduceIte]
    ring
  have hπ_lift : ∀ y b, π (lift y b) = y := by
    intro y b
    funext e
    by_cases he : e = e₀
    · subst he
      simp only [π, lift, ↓reduceIte, Sum.elim_inl, Sum.elim_inr]
      rw [add_assoc, CharTwo.add_self_eq_zero b, add_zero]
    · simp [π, lift, he]
  have hlift_ne : ∀ y, lift y 0 ≠ lift y 1 := by
    intro y h
    have := congr_fun h (Sum.inr ())
    simp [lift] at this
  have hfiber : ∀ y : E → ZMod 2, M₂.check.mulVec y = s →
      (univ.filter (fun z => M₁.check.mulVec z = s)).filter (fun z => π z = y) =
        {lift y 0, lift y 1} := by
    intro y hys
    ext z
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · rintro ⟨_, rfl⟩
      rcases zmod2_cases (z (Sum.inr ())) with hb | hb
      · left
        funext x
        cases x with
        | inl e =>
          by_cases he : e = e₀
          · subst he; simp [lift, π, hb]
          · simp [lift, π, he]
        | inr u =>
          cases u; simp [lift, hb]
      · right
        funext x
        cases x with
        | inl e =>
          by_cases he : e = e₀
          · subst he
            simp only [lift, π, ↓reduceIte, Sum.elim_inl, hb]
            rw [add_assoc, CharTwo.add_self_eq_zero (1 : ZMod 2), add_zero]
          · simp [lift, π, he]
        | inr u =>
          cases u; simp [lift, hb]
    · rintro (rfl | rfl)
      · exact ⟨by rw [← hmul, hπ_lift, hys], hπ_lift y 0⟩
      · exact ⟨by rw [← hmul, hπ_lift, hys], hπ_lift y 1⟩
  have hsum_fiber : ∀ y : E → ZMod 2,
      configProb M₁.prior (lift y 0) + configProb M₁.prior (lift y 1) = configProb M₂.prior y := by
    intro y
    have hcp : ∀ b : ZMod 2,
        configProb M₁.prior (lift y b) =
          (if y e₀ + b = 1 then M.prior e₀ else 1 - M.prior e₀) *
          (if b = 1 then r else 1 - r) *
          ∏ e ∈ univ.erase e₀, (if y e = 1 then M.prior e else 1 - M.prior e) := by
      intro b
      unfold configProb
      simp only [M₁, DEM.addMechanisms, Fintype.prod_sum_type, Fintype.prod_unique]
      rw [← Finset.mul_prod_erase univ _ (mem_univ e₀)]
      have hrest :
          ∏ e ∈ univ.erase e₀,
              (if lift y b (Sum.inl e) = 1 then Sum.elim M.prior (fun (_ : Unit) => r) (Sum.inl e)
               else 1 - Sum.elim M.prior (fun (_ : Unit) => r) (Sum.inl e)) =
            ∏ e ∈ univ.erase e₀, (if y e = 1 then M.prior e else 1 - M.prior e) := by
        refine Finset.prod_congr rfl (fun e he => ?_)
        simp [lift, (mem_erase.mp he).1]
      rw [hrest]
      simp only [lift, Sum.elim_inl, Sum.elim_inr, ↓reduceIte]
      by_cases h1 : y e₀ + b = 1 <;> by_cases h2 : b = 1 <;> simp [h1, h2, mul_right_comm]
    have hcp2 :
        configProb M₂.prior y =
          (if y e₀ = 1 then pComb (M.prior e₀) r else 1 - pComb (M.prior e₀) r) *
          ∏ e ∈ univ.erase e₀, (if y e = 1 then M.prior e else 1 - M.prior e) := by
      unfold configProb
      rw [← Finset.mul_prod_erase univ _ (mem_univ e₀)]
      congr 1
      · simp [M₂, DEM.withPriors]
      · refine Finset.prod_congr rfl (fun e he => ?_)
        simp [M₂, DEM.withPriors, Function.update_of_ne (mem_erase.mp he).1]
    rw [hcp 0, hcp 1, hcp2]
    rcases zmod2_cases (y e₀) with hy0 | hy0
    · rw [hy0]
      simp only [zero_add, zero_ne_one, ↓reduceIte, pComb]
      ring
    · rw [hy0]
      have h11 : (1 : ZMod 2) + 1 = 0 := CharTwo.add_self_eq_zero 1
      rw [add_zero, h11]
      simp only [↓reduceIte, zero_ne_one, pComb]
      ring
  change M₁.syndromeLaw s = M₂.syndromeLaw s
  unfold DEM.syndromeLaw
  rw [← Finset.sum_fiberwise_of_maps_to (g := π)
    (t := univ.filter (fun y : E → ZMod 2 => M₂.check.mulVec y = s))
    (fun z hz => by
      rw [mem_filter] at hz ⊢
      exact ⟨mem_univ _, by rw [hmul, hz.2]⟩)]
  refine Finset.sum_congr rfl (fun y hy => ?_)
  rw [hfiber y (mem_filter.mp hy).2, Finset.sum_pair (hlift_ne y), hsum_fiber y]

private lemma syndromeLaw_addSet {D E F : Type*} [Fintype D] [DecidableEq D]
    [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]
    (M : DEM D E) (G : Matrix D F (ZMod 2)) (q : F → ℝ)
    (ι : F → E) (hι : ∀ d f, G d f = M.check d (ι f)) (S : Finset F) (s : D → ZMod 2) :
    (M.addMechanisms (G.submatrix id (Subtype.val : {f // f ∈ S} → F))
      (fun f : {f // f ∈ S} => q f.1)).syndromeLaw s =
      (M.withPriors (fun e => (S.filter (fun f => ι f = e)).fold pComb (M.prior e) q)).syndromeLaw s := by
  induction S using Finset.induction_on generalizing M with
  | empty =>
    let he : (E ⊕ {f // f ∈ (∅ : Finset F)}) ≃ E :=
      { toFun := Sum.elim id (fun f => False.elim (notMem_empty f.1 f.2))
        invFun := Sum.inl
        left_inv := fun x => by cases x with | inl e => rfl | inr f => exact False.elim (notMem_empty f.1 f.2)
        right_inv := fun _ => rfl }
    have h1 := syndromeLaw_congr
      (M.addMechanisms (G.submatrix id (Subtype.val : {f // f ∈ (∅ : Finset F)} → F))
        (fun f => q f.1))
      (M.withPriors (fun e => ((∅ : Finset F).filter (fun f => ι f = e)).fold pComb (M.prior e) q))
      he
      (fun d x => by
        cases x with
        | inl e => rfl
        | inr f => exact False.elim (notMem_empty f.1 f.2))
      (fun x => by
        cases x with
        | inl e => simp [DEM.addMechanisms, DEM.withPriors]; rfl
        | inr f => exact False.elim (notMem_empty f.1 f.2))
      s
    exact h1
  | insert a t ha ih =>
    let M_step := M.withPriors (Function.update M.prior (ι a) (pComb (M.prior (ι a)) (q a)))
    -- Equiv: E ⊕ {f // f ∈ insert a t} ≃ (E ⊕ Unit) ⊕ {f // f ∈ t}
    let e_split : (E ⊕ {f // f ∈ insert a t}) ≃ ((E ⊕ Unit) ⊕ {f // f ∈ t}) :=
      { toFun := fun x => match x with
          | Sum.inl e => Sum.inl (Sum.inl e)
          | Sum.inr ⟨f, hf⟩ =>
            if hfa : f = a then Sum.inl (Sum.inr ())
            else Sum.inr ⟨f, (mem_insert.mp hf).resolve_left hfa⟩
        invFun := fun x => match x with
          | Sum.inl (Sum.inl e) => Sum.inl e
          | Sum.inl (Sum.inr ()) => Sum.inr ⟨a, mem_insert_self a t⟩
          | Sum.inr ⟨f, hf⟩ => Sum.inr ⟨f, mem_insert_of_mem hf⟩
        left_inv := fun x => by
          cases x with
          | inl e => rfl
          | inr f =>
            rcases f with ⟨f, hf⟩
            by_cases hfa : f = a
            · subst hfa; simp
            · simp [hfa]
        right_inv := fun x => by
          cases x with
          | inl y =>
            cases y with
            | inl e => rfl
            | inr u => cases u; simp
          | inr f =>
            rcases f with ⟨f, hf⟩
            have hfa : f ≠ a := fun h => ha (h ▸ hf)
            simp [hfa] }
    -- Also equiv: (E ⊕ Unit) ⊕ {f // f ∈ t} ≃ (E ⊕ {f // f ∈ t}) ⊕ Unit
    let e_swap : ((E ⊕ Unit) ⊕ {f // f ∈ t}) ≃ ((E ⊕ {f // f ∈ t}) ⊕ Unit) :=
      { toFun := fun x => match x with
          | Sum.inl (Sum.inl e) => Sum.inl (Sum.inl e)
          | Sum.inl (Sum.inr u) => Sum.inr u
          | Sum.inr f => Sum.inl (Sum.inr f)
        invFun := fun x => match x with
          | Sum.inl (Sum.inl e) => Sum.inl (Sum.inl e)
          | Sum.inl (Sum.inr f) => Sum.inr f
          | Sum.inr u => Sum.inl (Sum.inr u)
        left_inv := fun x => by rcases x with (e | u) | f <;> rfl
        right_inv := fun x => by rcases x with (e | f) | u <;> rfl }
    let e_tot := e_split.trans e_swap
    let M_t := M.addMechanisms (G.submatrix id (Subtype.val : {f // f ∈ t} → F)) (fun f => q f.1)
    let M_t_plus := M_t.addMechanisms (fun d (_ : Unit) => M_t.check d (Sum.inl (ι a))) (fun _ => q a)
    have h1 :
        (M.addMechanisms (G.submatrix id (Subtype.val : {f // f ∈ insert a t} → F))
          (fun f => q f.1)).syndromeLaw s = M_t_plus.syndromeLaw s := by
      refine syndromeLaw_congr _ _ e_tot ?_ ?_ s
      · intro d x
        cases x with
        | inl e =>
          simp [M_t_plus, M_t, DEM.addMechanisms, e_tot, e_split, e_swap, Matrix.fromCols]
        | inr f =>
          rcases f with ⟨f, hf⟩
          by_cases hfa : f = a
          · subst hfa
            simp [M_t_plus, M_t, DEM.addMechanisms, e_tot, e_split, e_swap, Matrix.fromCols, hι d f]
          · simp [M_t_plus, M_t, DEM.addMechanisms, e_tot, e_split, e_swap, Matrix.fromCols, hfa]
      · intro x
        cases x with
        | inl e => simp [M_t_plus, M_t, DEM.addMechanisms, e_tot, e_split, e_swap]
        | inr f =>
          rcases f with ⟨f, hf⟩
          by_cases hfa : f = a
          · subst hfa
            simp [M_t_plus, M_t, DEM.addMechanisms, e_tot, e_split, e_swap]
          · simp [M_t_plus, M_t, DEM.addMechanisms, e_tot, e_split, e_swap, hfa]
    have h2 : M_t_plus.syndromeLaw s =
        (M_t.withPriors (Function.update M_t.prior (Sum.inl (ι a)) (pComb (M_t.prior (Sum.inl (ι a))) (q a)))).syndromeLaw s :=
      syndromeLaw_add_one M_t (Sum.inl (ι a)) (q a) s
    have h3 :
        M_t.withPriors (Function.update M_t.prior (Sum.inl (ι a)) (pComb (M_t.prior (Sum.inl (ι a))) (q a))) =
          M_step.addMechanisms (G.submatrix id (Subtype.val : {f // f ∈ t} → F)) (fun f => q f.1) := by
      cases M
      simp only [M_t, M_step, DEM.addMechanisms, DEM.withPriors, DEM.mk.injEq, true_and]
      funext x
      cases x with
      | inl e =>
        by_cases he : e = ι a
        · subst he; simp
        · simp [Function.update_of_ne he]
      | inr f =>
        simp
    have h4 :
        (M_step.addMechanisms (G.submatrix id (Subtype.val : {f // f ∈ t} → F))
          (fun f => q f.1)).syndromeLaw s =
          (M_step.withPriors (fun e => (t.filter (fun f => ι f = e)).fold pComb (M_step.prior e) q)).syndromeLaw s :=
      ih M_step (fun d f => hι d f)
    have h5 :
        M_step.withPriors (fun e => (t.filter (fun f => ι f = e)).fold pComb (M_step.prior e) q) =
          M.withPriors (fun e => ((insert a t).filter (fun f => ι f = e)).fold pComb (M.prior e) q) := by
      simp only [M_step, DEM.withPriors, DEM.mk.injEq, true_and]
      funext e
      by_cases he : ι a = e
      · subst he
        rw [Finset.filter_insert, if_pos rfl]
        have ha_not : a ∉ t.filter (fun f => ι f = ι a) := fun h => ha (mem_filter.mp h).1
        rw [Finset.fold_insert ha_not]
        simp only [Function.update_self]
        -- Need: fold pComb (pComb (M.prior (ι a)) (q a)) q S = pComb (q a) (fold pComb (M.prior (ι a)) q S)
        have hfold_comm : ∀ (U : Finset F) (x y : ℝ),
            U.fold pComb (pComb x y) q = pComb y (U.fold pComb x q) := by
          intro U x y
          induction U using Finset.induction_on with
          | empty => simp [Std.Commutative.comm]
          | insert u U' hu ihU =>
            rw [Finset.fold_insert hu, Finset.fold_insert hu, ihU]
            unfold pComb; ring
        exact hfold_comm _ _ _
      · rw [Finset.filter_insert, if_neg he]
        simp [Function.update_of_ne (Ne.symm he)]
    rw [h1, h2, h3, h4, h5]

theorem solution {D E F : Type*} [Fintype D] [DecidableEq D] [Fintype E]
    [DecidableEq E] [Fintype F] [DecidableEq F] (M : DEM D E) (hM : M.IsValid)
    (G : Matrix D F (ZMod 2)) (q : F → ℝ) (hq : ∀ f, 0 ≤ q f ∧ q f ≤ 1)
    (ι : F → E) (hι : ∀ d f, G d f = M.check d (ι f)) :
    (∀ s : D → ZMod 2,
        (M.addMechanisms G q).syndromeLaw s =
          (M.withPriors (updatedPrior M.prior q ι)).syndromeLaw s) ∧
    (∀ e, 0 ≤ updatedPrior M.prior q ι e ∧ updatedPrior M.prior q ι e ≤ 1) ∧
    (∀ e, updatedPrior M.prior q ι e =
        (1 - (1 - 2 * M.prior e) * ∏ f ∈ univ.filter (fun f => ι f = e), (1 - 2 * q f)) / 2) ∧
    (∀ (ι₀ : Empty → E) (q₀ : Empty → ℝ), updatedPrior M.prior q₀ ι₀ = M.prior) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s
    let e_univ : (E ⊕ F) ≃ (E ⊕ {f // f ∈ (univ : Finset F)}) :=
      Equiv.sumCongr (Equiv.refl E)
        { toFun := fun f => ⟨f, mem_univ f⟩
          invFun := Subtype.val
          left_inv := fun _ => rfl
          right_inv := fun ⟨_, _⟩ => rfl }
    have h1 :
        (M.addMechanisms G q).syndromeLaw s =
          (M.addMechanisms (G.submatrix id (Subtype.val : {f // f ∈ (univ : Finset F)} → F))
            (fun f => q f.1)).syndromeLaw s := by
      refine syndromeLaw_congr _ _ e_univ ?_ ?_ s
      · intro d x; cases x <;> simp [DEM.addMechanisms, e_univ]
      · intro x; cases x <;> simp [DEM.addMechanisms, e_univ]
    rw [h1]
    exact syndromeLaw_addSet M G q ι hι univ s
  · intro e
    exact fold_pComb_mem_Icc _ (M.prior e) (hM e) q hq
  · intro e
    have h := one_sub_two_fold_pComb (univ.filter (fun f => ι f = e)) (M.prior e) q
    unfold updatedPrior
    linarith
  · intro ι₀ q₀
    funext e
    simp [updatedPrior]
