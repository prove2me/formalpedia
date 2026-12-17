-- Prove2me | solution 1 for QCEquivAnd.claim_4_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:41:35.543492+00:00
-- url     : https://prove2.me/submissions/4c20bffc-5cfd-49db-b4db-e0b5436d3fcb

import Mathlib
import Definitions.hex_61.hex_dd.Def_QCEquivAnd_Lift

open QCEquivAnd
open Finset

namespace C41

section moebius

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma moeb_inner (T X : Finset ι) (hTX : T ⊆ X) :
    ∑ S ∈ X.powerset.filter (fun S => T ⊆ S), (-1 : ℝ) ^ (S.card - T.card) =
      if T = X then 1 else 0 := by
  have himg : X.powerset.filter (fun S => T ⊆ S) = (X \ T).powerset.image (fun U => U ∪ T) := by
    ext S
    simp only [mem_filter, mem_powerset, mem_image]
    constructor
    · rintro ⟨hSX, hTS⟩
      exact ⟨S \ T, sdiff_subset_sdiff hSX le_rfl, sdiff_union_of_subset hTS⟩
    · rintro ⟨U, hU, rfl⟩
      exact ⟨union_subset (hU.trans sdiff_subset) hTX, subset_union_right⟩
  have hinj : Set.InjOn (fun U => U ∪ T) ((X \ T).powerset : Set (Finset ι)) := by
    intro U hU U' hU' h
    simp only [coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, coe_subset] at hU hU'
    have hd : Disjoint U T := disjoint_of_subset_left hU sdiff_disjoint
    have hd' : Disjoint U' T := disjoint_of_subset_left hU' sdiff_disjoint
    have h2 := congrArg (· \ T) h
    simp only [union_sdiff_right] at h2
    rwa [hd.sdiff_eq_left, hd'.sdiff_eq_left] at h2
  rw [himg, sum_image hinj]
  have hcard : ∀ U ∈ (X \ T).powerset, (-1 : ℝ) ^ ((U ∪ T).card - T.card) = (-1 : ℝ) ^ U.card := by
    intro U hU
    rw [mem_powerset] at hU
    have hd : Disjoint U T := disjoint_of_subset_left hU sdiff_disjoint
    rw [card_union_of_disjoint hd, Nat.add_sub_cancel]
  rw [sum_congr rfl hcard]
  have h := Finset.sum_powerset_neg_one_pow_card (x := X \ T)
  have h' : ∑ m ∈ (X \ T).powerset, (-1 : ℝ) ^ m.card = if X \ T = ∅ then 1 else 0 := by
    have := congrArg (Int.cast : ℤ → ℝ) h
    push_cast at this
    simpa using this
  rw [h']
  have hiff : (X \ T = ∅) ↔ (T = X) := by
    rw [sdiff_eq_empty_iff_subset]
    constructor
    · intro hXT; exact subset_antisymm hTX hXT
    · rintro rfl; exact le_rfl
  by_cases hc : T = X
  · rw [if_pos (hiff.mpr hc), if_pos hc]
  · rw [if_neg (fun h => hc (hiff.mp h)), if_neg hc]

/-- Möbius inversion: the multilinear polynomial `toPoly h` evaluates to `h`. -/
lemma toPoly_eval (h : Cube ι → ℝ) (x : Cube ι) : (toPoly h).eval x = h x := by
  set X := univ.filter (fun i => x i = true) with hX
  have hx : indicator X = x := by
    funext i
    simp only [indicator, X, mem_filter, mem_univ, true_and]
    cases x i <;> simp
  have hprod : ∀ S : Finset ι, ∏ i ∈ S, bit (x i) = if S ⊆ X then 1 else 0 := by
    intro S
    simp only [bit]
    rw [Finset.prod_boole]
    congr 1
    apply propext
    constructor
    · intro h i hi; simp [X, h i hi]
    · intro h i hi; have := h hi; simpa [X] using this
  unfold MLPoly.eval
  simp only [hprod, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  have hpow : univ.filter (fun S : Finset ι => S ⊆ X) = X.powerset := by ext S; simp
  rw [hpow]
  unfold toPoly
  rw [Finset.sum_comm' (t' := X.powerset) (s' := fun T => X.powerset.filter (fun S => T ⊆ S))]
  · simp_rw [← Finset.sum_mul]
    rw [Finset.sum_congr rfl (fun T hT => by rw [moeb_inner T X (mem_powerset.mp hT)])]
    simp only [ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq' X.powerset X]
    simp [hx]
  · intro S T
    simp only [mem_powerset, mem_filter]
    constructor
    · rintro ⟨hSX, hTS⟩; exact ⟨⟨hSX, hTS⟩, hTS.trans hSX⟩
    · rintro ⟨⟨hSX, hTS⟩, -⟩; exact ⟨hSX, hTS⟩

end moebius

/-! ### Dummy variables do not change the degree -/

section dummy

variable {n : ℕ}

def projX (z : Cube (Fin n ⊕ Fin n)) : Cube (Fin n) := fun i => z (Sum.inl i)

lemma toPoly_projX_inr (h : Cube (Fin n) → ℝ) (S : Finset (Fin n ⊕ Fin n)) (j : Fin n)
    (hj : Sum.inr j ∈ S) : toPoly (h ∘ projX) S = 0 := by
  unfold toPoly
  have hnot : Sum.inr j ∉ S.erase (Sum.inr j) := Finset.notMem_erase _ _
  rw [← insert_erase hj, sum_powerset_insert hnot, ← sum_add_distrib]
  apply sum_eq_zero
  intro T hT
  rw [mem_powerset] at hT
  have hTj : Sum.inr j ∉ T := fun h => hnot (hT h)
  have hproj : projX (indicator (insert (Sum.inr j) T)) = projX (indicator T) := by
    funext i
    simp [projX, indicator]
  have hc1 : (insert (Sum.inr j) (S.erase (Sum.inr j))).card = (S.erase (Sum.inr j)).card + 1 :=
    card_insert_of_notMem hnot
  have hc2 : (insert (Sum.inr j) T).card = T.card + 1 := card_insert_of_notMem hTj
  have hTc : T.card ≤ (S.erase (Sum.inr j)).card := card_le_card hT
  simp only [Function.comp_apply, hproj, hc1, hc2]
  have e : (S.erase (Sum.inr j)).card + 1 - T.card = ((S.erase (Sum.inr j)).card - T.card) + 1 := by
    omega
  rw [e, Nat.add_sub_add_right, pow_succ]
  ring

lemma toPoly_projX_inl (h : Cube (Fin n) → ℝ) (S' : Finset (Fin n)) :
    toPoly (h ∘ projX) (S'.map Function.Embedding.inl) = toPoly h S' := by
  unfold toPoly
  have hpow : (S'.map Function.Embedding.inl).powerset =
      S'.powerset.map (Finset.mapEmbedding (Function.Embedding.inl : Fin n ↪ Fin n ⊕ Fin n)).toEmbedding := by
    ext T
    simp only [mem_powerset, mem_map, RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply]
    constructor
    · intro hT
      refine ⟨T.preimage Sum.inl (Sum.inl_injective.injOn), ?_, ?_⟩
      · intro i hi
        rw [mem_preimage] at hi
        have := hT hi
        simpa using this
      · ext v
        cases v with
        | inl i => simp
        | inr k =>
          simp only [mem_map, mem_preimage, Function.Embedding.inl_apply]
          constructor
          · rintro ⟨a, -, ha⟩; exact absurd ha (by simp)
          · intro hk
            have := hT hk
            simp at this
    · rintro ⟨T', hT', rfl⟩
      exact map_subset_map.mpr hT'
  rw [hpow, sum_map]
  apply sum_congr rfl
  intro T' _
  simp only [RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply, card_map, Function.comp_apply]
  congr 2
  funext i
  simp [projX, indicator]

lemma deg_projX (h : Cube (Fin n) → ℝ) : (toPoly (h ∘ projX)).deg = (toPoly h).deg := by
  unfold MLPoly.deg MLPoly.support
  apply le_antisymm
  · apply Finset.sup_le
    intro S hS
    simp only [mem_filter, mem_univ, true_and] at hS
    have hno : ∀ j, Sum.inr j ∉ S := fun j hj => hS (toPoly_projX_inr h S j hj)
    set S' := S.preimage Sum.inl (Sum.inl_injective.injOn) with hS'def
    have hSS' : S'.map Function.Embedding.inl = S := by
      ext v
      cases v with
      | inl i => simp [S']
      | inr k =>
        simp only [mem_map, Function.Embedding.inl_apply]
        constructor
        · rintro ⟨a, -, ha⟩; exact absurd ha (by simp)
        · intro hk; exact absurd hk (hno k)
    rw [← hSS', toPoly_projX_inl] at hS
    calc S.card = S'.card := by rw [← hSS', card_map]
      _ ≤ _ := Finset.le_sup (f := card) (by simp [hS])
  · apply Finset.sup_le
    intro S' hS'
    simp only [mem_filter, mem_univ, true_and] at hS'
    calc S'.card = (S'.map Function.Embedding.inl).card := (card_map _).symm
      _ ≤ _ := Finset.le_sup (f := card) (by simp [toPoly_projX_inl, hS'])

end dummy

end C41

open C41 in
theorem solution {n d : ℕ} (f : Cube (Fin n) → Bool) (D : Finset (Restriction (Fin n)))
    (hD : IsSemiAdaptiveTree d D) (hmax : IsMaxDegTree (toPoly (boolFn f)) D)
    (ρ : LRestriction (Fin n ⊕ Fin n)) (hρ : ρ ∈ liftFamily D) :
    (∀ z z' : Cube (Fin n ⊕ Fin n), (∀ v, v ∉ ρ.masked → z v = z' v) →
        restrictL ρ (boolFn (andFunCube f)) z = restrictL ρ (boolFn (andFunCube f)) z') ∧
    fnDeg (expectOver ρ.masked (restrictL ρ (boolFn (andFunCube f)))) =
        fnDeg (restrictL ρ (boolFn (andFunCube f))) ∧
    fnDeg (restrictL ρ (boolFn (andFunCube f))) = ρ.stars.card := by
  classical
  obtain ⟨ρf, hρfD, rfl⟩ := Finset.mem_image.mp hρ
  obtain ⟨hcard, V, hVcard, hout, huniq⟩ := hD
  -- the core variables are `V`
  have hcore : ∀ i, i ∈ coreVars D ↔ i ∈ V := by
    intro i
    simp only [coreVars, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨σ, hσD, hσi⟩
      by_contra hi
      exact hout σ hσD i hi hσi
    · intro hi
      obtain ⟨σ, ⟨hσD, hσV⟩, -⟩ := huniq V subset_rfl
      refine ⟨σ, hσD, ?_⟩
      rw [hσV i hi]
      simp [starAssign, hi]
  -- on `V`, every member of the tree is `∗` or `0`
  have hval : ∀ i ∈ V, ρf i = none ∨ ρf i = some false := by
    set D' := D.filter (fun σ => ∀ i ∈ V, σ i = none ∨ σ i = some false) with hD'
    have hsurj : V.powerset.card ≤ D'.card := by
      apply Finset.card_le_card_of_surjOn (fun σ => V.filter (fun i => σ i = none))
      intro A hA
      rw [coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, coe_subset] at hA
      obtain ⟨σ, ⟨hσD, hσV⟩, -⟩ := huniq A hA
      refine ⟨σ, ?_, ?_⟩
      · rw [coe_filter, Set.mem_setOf_eq]
        refine ⟨hσD, fun i hi => ?_⟩
        rw [hσV i hi]
        unfold starAssign
        split_ifs
        · exact Or.inl rfl
        · exact Or.inr rfl
      · ext i
        simp only [mem_filter]
        constructor
        · rintro ⟨hi, hσi⟩
          rw [hσV i hi] at hσi
          unfold starAssign at hσi
          split_ifs at hσi with hiA
          · exact hiA
        · intro hiA
          refine ⟨hA hiA, ?_⟩
          rw [hσV i (hA hiA)]
          simp [starAssign, hiA]
    have hsub : D' ⊆ D := filter_subset _ _
    have hcardle : D.card ≤ D'.card := by
      rw [hcard, ← hVcard, ← card_powerset]
      exact hsurj
    have heq : D' = D := eq_of_subset_of_card_le hsub hcardle
    have hmem : ρf ∈ D' := by rw [heq]; exact hρfD
    rw [hD', mem_filter] at hmem
    exact hmem.2
  have hρinl : ∀ i, liftR D ρf (Sum.inl i) =
      if i ∈ coreVars D then (if ρf i = none then LSym.star else LSym.mask) else LSym.one :=
    fun i => rfl
  have hρinr : ∀ i, liftR D ρf (Sum.inr i) =
      if i ∈ coreVars D then (if ρf i = none then LSym.one else LSym.zero)
      else (if ρf i = some true then LSym.one else LSym.zero) := fun i => rfl
  -- values of the filled point
  have hfill_inl : ∀ (z : Cube (Fin n ⊕ Fin n)) (i : Fin n),
      (liftR D ρf).toRestr.fill z (Sum.inl i) = if i ∈ V then z (Sum.inl i) else true := by
    intro z i
    simp only [Restriction.fill, LRestriction.toRestr, liftR, hcore]
    split_ifs <;> rfl
  have hfill_inr : ∀ (z : Cube (Fin n ⊕ Fin n)) (i : Fin n),
      (liftR D ρf).toRestr.fill z (Sum.inr i) =
        if i ∈ V then decide (ρf i = none) else decide (ρf i = some true) := by
    intro z i
    simp only [Restriction.fill, LRestriction.toRestr, liftR, hcore]
    split_ifs <;> simp_all
  -- part (1)
  have part1 : ∀ z z' : Cube (Fin n ⊕ Fin n), (∀ v, v ∉ (liftR D ρf).masked → z v = z' v) →
      restrictL (liftR D ρf) (boolFn (andFunCube f)) z =
        restrictL (liftR D ρf) (boolFn (andFunCube f)) z' := by
    intro z z' hzz'
    unfold restrictL restrictFn boolFn andFunCube andFun
    congr 2
    funext i
    dsimp only
    rw [hfill_inl, hfill_inl, hfill_inr, hfill_inr]
    by_cases hi : i ∈ V
    · rw [if_pos hi, if_pos hi, if_pos hi]
      by_cases hn : ρf i = none
      · have hnm : Sum.inl i ∉ (liftR D ρf).masked := by
          simp only [LRestriction.masked, mem_filter, mem_univ, true_and]
          rw [hρinl, if_pos ((hcore i).mpr hi), if_pos hn]
          intro h; cases h
        rw [hzz' _ hnm]
      · simp [hn]
    · rw [if_neg hi, if_neg hi, if_neg hi]
  refine ⟨part1, ?_, ?_⟩
  · -- part (2): averaging over the masked variables does nothing
    congr 1
    funext x
    unfold expectOver
    have hconst : ∀ T ∈ (liftR D ρf).masked.powerset,
        restrictL (liftR D ρf) (boolFn (andFunCube f))
            (fun i => if i ∈ (liftR D ρf).masked then decide (i ∈ T) else x i) =
          restrictL (liftR D ρf) (boolFn (andFunCube f)) x := by
      intro T _
      apply part1
      intro v hv
      simp [hv]
    rw [sum_congr rfl hconst, sum_const, card_powerset, nsmul_eq_mul]
    push_cast
    field_simp
  · -- part (3)
    have hfun : restrictL (liftR D ρf) (boolFn (andFunCube f)) =
        (restrictFn ρf (boolFn f)) ∘ projX := by
      funext z
      unfold restrictL restrictFn boolFn andFunCube andFun
      simp only [Function.comp_apply]
      congr 2
      funext i
      rw [hfill_inl, hfill_inr]
      simp only [Restriction.fill, projX]
      by_cases hi : i ∈ V
      · rw [if_pos hi, if_pos hi]
        rcases hval i hi with hn | hn
        · simp [hn]
        · simp [hn]
      · rw [if_neg hi, if_neg hi]
        have hne : ρf i ≠ none := hout ρf hρfD i hi
        obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hne
        rw [hb]
        cases b <;> simp
    have hQ : (toPoly (boolFn f)).eval = boolFn f := funext (toPoly_eval (boolFn f))
    have hm := hmax ρf hρfD
    unfold IsMaxDegree MLPoly.restrict at hm
    rw [hQ] at hm
    unfold fnDeg
    rw [hfun, deg_projX, hm]
    -- the stars are the free variables of `ρf`
    have hstars : (liftR D ρf).stars = ρf.free.map Function.Embedding.inl := by
      ext v
      cases v with
      | inl i =>
        simp only [LRestriction.stars, mem_filter, mem_univ, true_and, mem_map,
          Function.Embedding.inl_apply, Sum.inl.injEq, exists_eq_right, Restriction.free]
        rw [hρinl]
        by_cases hi : i ∈ coreVars D
        · rw [if_pos hi]
          by_cases hn : ρf i = none
          · simp [hn]
          · simp only [hn, if_false]
            constructor
            · intro h; cases h
            · intro h; exact h.elim
        · rw [if_neg hi]
          constructor
          · intro h; cases h
          · intro hn
            exfalso
            apply hi
            simp only [coreVars, mem_filter, mem_univ, true_and]
            exact ⟨ρf, hρfD, hn⟩
      | inr i =>
        simp only [LRestriction.stars, mem_filter, mem_univ, true_and, mem_map,
          Function.Embedding.inl_apply]
        rw [hρinr]
        constructor
        · intro h
          exfalso
          split_ifs at h <;> cases h
        · rintro ⟨a, -, ha⟩
          exact absurd ha (by simp)
    rw [hstars, card_map]
