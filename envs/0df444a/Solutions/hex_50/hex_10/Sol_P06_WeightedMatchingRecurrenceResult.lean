-- Prove2me | solution 1 for P06_WeightedMatchingRecurrenceResult
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T11:57:23.418088+00:00
-- url     : https://prove2.me/submissions/9413de58-f13d-41fa-80a0-78683cfac469

import Definitions.hex_8c.hex_01.Def_P06_WeightedMatchingLeastVertexRecurrence

namespace P06WeightedMatching

def unmatchedRestrictionEquiv {α : Type} [DecidableEq α]
    (S : Finset α) (a : α) (ha : a ∈ S) :
    MatchingOn (S.erase a) ≃ {m : MatchingOn S // m.1.mate a = none} where
  toFun m :=
    ⟨⟨m.1, by
      intro x hx
      by_cases hxa : x = a
      · subst x
        exact m.2 a (by simp)
      · apply m.2 x
        intro hxErase
        exact hx ((Finset.mem_erase.mp hxErase).2)⟩,
      m.2 a (by simp)⟩
  invFun m :=
    ⟨m.1.1, by
      intro x hx
      by_cases hxa : x = a
      · subst x
        exact m.2
      · apply m.1.2 x
        intro hxS
        exact hx (Finset.mem_erase.mpr ⟨hxa, hxS⟩)⟩
  left_inv := by
    intro m
    apply Subtype.ext
    rfl
  right_inv := by
    intro m
    apply Subtype.ext
    apply Subtype.ext
    rfl

theorem matchingWeightOn_unmatched_factor {α R : Type} [Fintype α] [DecidableEq α]
    [CommSemiring R] (diag : α → R) (M : α → α → R)
    (S : Finset α) (a : α) (ha : a ∈ S) (m : MatchingOn (S.erase a)) :
    matchingWeightOn diag M S ((unmatchedRestrictionEquiv S a ha) m) =
      diag a * matchingWeightOn diag M (S.erase a) m := by
  let n := unmatchedRestrictionEquiv S a ha m
  let f : α → R := fun x =>
    match n.1.1.mate x with
    | none => diag x
    | some y => M x y
  let g : α → R := fun x =>
    match m.1.mate x with
    | none => diag x
    | some y => M x y
  change (∏ x ∈ S, f x) = diag a * ∏ x ∈ S.erase a, g x
  have haNone : n.1.1.mate a = none := n.2
  have hfa : f a = diag a := by simp [f, haNone]
  have hfg : ∀ x ∈ S.erase a, f x = g x := by
    intro x hx
    rfl
  rw [← Finset.prod_erase_mul (s := S) (f := f) ha, hfa]
  rw [Finset.prod_congr rfl hfg]
  exact mul_comm (∏ x ∈ S.erase a, g x) (diag a)

theorem matchingSum_unmatched_case {α R : Type} [Fintype α] [DecidableEq α]
    [CommSemiring R] (diag : α → R) (M : α → α → R)
    (S : Finset α) (a : α) (ha : a ∈ S)
    [Fintype (MatchingOn (S.erase a))]
    [Fintype {m : MatchingOn S // m.1.mate a = none}] :
    (∑ m : {m : MatchingOn S // m.1.mate a = none},
      matchingWeightOn diag M S m.1) =
      diag a * ∑ m : MatchingOn (S.erase a), matchingWeightOn diag M (S.erase a) m := by
  classical
  let e := unmatchedRestrictionEquiv S a ha
  calc
    (∑ m : {m : MatchingOn S // m.1.mate a = none},
        matchingWeightOn diag M S m.1) =
      ∑ m : MatchingOn (S.erase a), matchingWeightOn diag M S (e m).1 :=
        (Equiv.sum_comp e (fun m => matchingWeightOn diag M S m.1)).symm
    _ = diag a * ∑ m : MatchingOn (S.erase a), matchingWeightOn diag M (S.erase a) m := by
      calc
        (∑ m : MatchingOn (S.erase a),
            matchingWeightOn diag M S (e m).1) =
            ∑ m : MatchingOn (S.erase a),
              diag a * matchingWeightOn diag M (S.erase a) m := by
                apply Finset.sum_congr rfl
                intro m hm
                change matchingWeightOn diag M S
                    ((unmatchedRestrictionEquiv S a ha) m).1 = _
                exact matchingWeightOn_unmatched_factor diag M S a ha m
        _ = diag a * ∑ m : MatchingOn (S.erase a),
              matchingWeightOn diag M (S.erase a) m := by
                rw [Finset.mul_sum]

def extendPairMatching {α : Type} [DecidableEq α] (m : FiniteMatching α)
    (a b : α) (hab : a ≠ b)
    (ha0 : m.mate a = none) (hb0 : m.mate b = none) : FiniteMatching α where
  mate x := if x = a then some b else if x = b then some a else m.mate x
  mate_symm := by
    intro x y hxy
    by_cases hxa : x = a
    · subst x
      simp at hxy
      subst y
      simp [hab]
    · by_cases hxb : x = b
      · subst x
        simp [hxa] at hxy
        subst y
        simp [hab]
      · have hxy' : m.mate x = some y := by
          simpa [hxa, hxb] using hxy
        have hyx := m.mate_symm x y hxy'
        by_cases hya : y = a
        · subst y
          rw [ha0] at hyx
          cases hyx
        · by_cases hyb : y = b
          · subst y
            rw [hb0] at hyx
            cases hyx
          · simpa [hxa, hxb, hya, hyb] using hyx
  mate_ne := by
    intro x y hxy
    by_cases hxa : x = a
    · subst x
      simp at hxy
      subst y
      exact hab
    · by_cases hxb : x = b
      · subst x
        simp [hxa] at hxy
        subst y
        exact hab.symm
      · have hxy' : m.mate x = some y := by
          simpa [hxa, hxb] using hxy
        exact m.mate_ne x y hxy'

def extendPairMatchingOn {α : Type} [DecidableEq α]
    (S : Finset α) (a b : α) (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b)
    (m : matchingOnErasePair S a b) :
    {n : MatchingOn S // n.1.mate a = some b} := by
  have haR : a ∉ (S.erase a).erase b := by simp
  have hbR : b ∉ (S.erase a).erase b := by simp [hab]
  let t := extendPairMatching m.1 a b hab (m.2 a haR) (m.2 b hbR)
  refine ⟨⟨t, ?_⟩, ?_⟩
  · intro x hxS
    have hxa : x ≠ a := by
      intro h
      subst x
      exact hxS ha
    have hxb : x ≠ b := by
      intro h
      subst x
      exact hxS hb
    have hxR : x ∉ (S.erase a).erase b := by
      intro hxR
      exact hxS ((Finset.mem_erase.mp (Finset.mem_erase.mp hxR).2).2)
    simpa [t, extendPairMatching, hxa, hxb] using m.2 x hxR
  · simp [t, extendPairMatching, hab]

theorem FiniteMatching.ext {α : Type} {m n : FiniteMatching α}
    (h : m.mate = n.mate) : m = n := by
  cases m with
  | mk mate hsym hne =>
    cases n with
    | mk mate' hsym' hne' =>
      dsimp at h
      subst mate'
      congr

def removePairMatching {α : Type} [DecidableEq α] (m : FiniteMatching α)
    (a b : α) (hab : a ≠ b)
    (ha : m.mate a = some b) (hb : m.mate b = some a) : FiniteMatching α where
  mate x := if x = a then none else if x = b then none else m.mate x
  mate_symm := by
    intro x y hxy
    by_cases hxa : x = a
    · subst x
      simp at hxy
    · by_cases hxb : x = b
      · subst x
        simp [hxa] at hxy
      · have hxy' : m.mate x = some y := by
          simpa [hxa, hxb] using hxy
        have hyx := m.mate_symm x y hxy'
        by_cases hya : y = a
        · subst y
          have hxb' : x = b := Option.some.inj (hyx.symm.trans ha)
          exact (hxb hxb').elim
        · by_cases hyb : y = b
          · subst y
            have hxa' : x = a := Option.some.inj (hyx.symm.trans hb)
            exact (hxa hxa').elim
          · simpa [hxa, hxb, hya, hyb] using hyx
  mate_ne := by
    intro x y hxy
    by_cases hxa : x = a
    · subst x
      simp at hxy
    · by_cases hxb : x = b
      · subst x
        simp [hxa] at hxy
      · have hxy' : m.mate x = some y := by
          simpa [hxa, hxb] using hxy
        exact m.mate_ne x y hxy'

def restrictPairMatchingOn {α : Type} [DecidableEq α]
    (S : Finset α) (a b : α) (haS : a ∈ S) (hbS : b ∈ S) (hab : a ≠ b)
    (m : MatchingOn S) (hpair : m.1.mate a = some b) :
    matchingOnErasePair S a b := by
  have hbPair : m.1.mate b = some a := m.1.mate_symm a b hpair
  let t := removePairMatching m.1 a b hab hpair hbPair
  refine ⟨t, ?_⟩
  intro x hxR
  by_cases hxa : x = a
  · subst x
    simp [t, removePairMatching]
  · by_cases hxb : x = b
    · subst x
      simp [t, removePairMatching, hab]
    · have hxS : x ∉ S := by
        intro hxS
        exact hxR (Finset.mem_erase.mpr ⟨hxb, Finset.mem_erase.mpr ⟨hxa, hxS⟩⟩)
      have hnone := m.2 x hxS
      simp [t, removePairMatching, hxa, hxb, hnone]

theorem restrict_extend_pair {α : Type} [DecidableEq α]
    (S : Finset α) (a b : α) (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b)
    (m : matchingOnErasePair S a b) :
    restrictPairMatchingOn S a b ha hb hab
      (extendPairMatchingOn S a b ha hb hab m).1
      (extendPairMatchingOn S a b ha hb hab m).2 = m := by
  apply Subtype.ext
  apply FiniteMatching.ext
  funext x
  by_cases hxa : x = a
  · subst x
    have haR : a ∉ (S.erase a).erase b := by simp
    simp only [extendPairMatchingOn, restrictPairMatchingOn, removePairMatching,
      extendPairMatching, if_pos rfl]
    exact (m.2 a haR).symm
  · by_cases hxb : x = b
    · subst x
      have hbR : b ∉ (S.erase a).erase b := by simp [hab]
      simp only [extendPairMatchingOn, restrictPairMatchingOn, removePairMatching,
        extendPairMatching, if_neg hab.symm, if_pos rfl]
      exact (m.2 b hbR).symm
    · simp [extendPairMatchingOn, restrictPairMatchingOn, removePairMatching,
        extendPairMatching, hxa, hxb]

theorem extend_restrict_pair {α : Type} [DecidableEq α]
    (S : Finset α) (a b : α) (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b)
    (m : MatchingOn S) (hpair : m.1.mate a = some b) :
    extendPairMatchingOn S a b ha hb hab
      (restrictPairMatchingOn S a b ha hb hab m hpair) = ⟨m, hpair⟩ := by
  apply Subtype.ext
  apply Subtype.ext
  apply FiniteMatching.ext
  funext x
  by_cases hxa : x = a
  · subst x
    simp only [extendPairMatchingOn, restrictPairMatchingOn, removePairMatching,
      extendPairMatching, if_pos rfl]
    exact hpair.symm
  · by_cases hxb : x = b
    · subst x
      have hbPair := m.1.mate_symm a b hpair
      simp only [extendPairMatchingOn, restrictPairMatchingOn, removePairMatching,
        extendPairMatching, if_neg hab.symm, if_pos rfl]
      exact hbPair.symm
    · simp [extendPairMatchingOn, restrictPairMatchingOn, removePairMatching,
        extendPairMatching, hxa, hxb]

def pairedRestrictionEquiv {α : Type} [DecidableEq α]
    (S : Finset α) (a b : α) (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) :
    matchingOnErasePair S a b ≃ {m : MatchingOn S // m.1.mate a = some b} where
  toFun := extendPairMatchingOn S a b ha hb hab
  invFun p := restrictPairMatchingOn S a b ha hb hab p.1 p.2
  left_inv := fun m => restrict_extend_pair S a b ha hb hab m
  right_inv := fun p => extend_restrict_pair S a b ha hb hab p.1 p.2

theorem matchingWeightOn_paired_factor {α R : Type} [Fintype α] [DecidableEq α]
    [CommSemiring R] (diag : α → R) (M : α → α → R)
    (S : Finset α) (a b : α) (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b)
    (m : matchingOnErasePair S a b) :
    matchingWeightOn diag M S
        ((pairedRestrictionEquiv S a b ha hb hab) m).1 =
      M a b * M b a * matchingWeightOn diag M ((S.erase a).erase b) m := by
  let n := pairedRestrictionEquiv S a b ha hb hab m
  let f : α → R := fun x =>
    match n.1.1.mate x with
    | none => diag x
    | some y => M x y
  let g : α → R := fun x =>
    match m.1.mate x with
    | none => diag x
    | some y => M x y
  have haVal : f a = M a b := by
    simp [f, n, pairedRestrictionEquiv, extendPairMatchingOn, extendPairMatching]
  have hbVal : f b = M b a := by
    simp [f, n, pairedRestrictionEquiv, extendPairMatchingOn, extendPairMatching, hab.symm]
  have hfg : ∀ x ∈ (S.erase a).erase b, f x = g x := by
    intro x hx
    have hxa : x ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
    have hxb : x ≠ b := (Finset.mem_erase.mp hx).1
    simp [f, g, n, pairedRestrictionEquiv, extendPairMatchingOn,
      extendPairMatching, hxa, hxb]
  change (∏ x ∈ S, f x) =
    M a b * M b a * ∏ x ∈ (S.erase a).erase b, g x
  have hbErase : b ∈ S.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
  rw [← Finset.prod_erase_mul (s := S) (f := f) ha, haVal]
  rw [← Finset.prod_erase_mul (s := S.erase a) (f := f) hbErase, hbVal]
  rw [Finset.prod_congr rfl hfg]
  ac_rfl

theorem matchingSum_paired_case_fixed {α R : Type} [Fintype α] [DecidableEq α]
    [CommSemiring R] (diag : α → R) (M : α → α → R)
    (S : Finset α) (a b : α) (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b)
    [Fintype (matchingOnErasePair S a b)]
    [Fintype {m : MatchingOn S // m.1.mate a = some b}] :
    (∑ m : {m : MatchingOn S // m.1.mate a = some b},
      matchingWeightOn diag M S m.1) =
      M a b * M b a *
        ∑ m : matchingOnErasePair S a b,
          matchingWeightOn diag M ((S.erase a).erase b) m := by
  classical
  letI : Fintype (MatchingOn ((S.erase a).erase b)) :=
    (inferInstance : Fintype (matchingOnErasePair S a b))
  let e := pairedRestrictionEquiv S a b ha hb hab
  calc
    (∑ m : {m : MatchingOn S // m.1.mate a = some b},
        matchingWeightOn diag M S m.1) =
      ∑ m : matchingOnErasePair S a b, matchingWeightOn diag M S (e m).1 :=
        (Equiv.sum_comp e (fun m => matchingWeightOn diag M S m.1)).symm
    _ = M a b * M b a *
        ∑ m : matchingOnErasePair S a b,
          matchingWeightOn diag M ((S.erase a).erase b) m := by
      calc
        (∑ m : matchingOnErasePair S a b,
            matchingWeightOn diag M S (e m).1) =
          ∑ m : matchingOnErasePair S a b,
            M a b * M b a *
              matchingWeightOn diag M ((S.erase a).erase b) m := by
                apply Finset.sum_congr rfl
                intro m hm
                exact matchingWeightOn_paired_factor diag M S a b ha hb hab m
        _ = M a b * M b a *
            ∑ m : matchingOnErasePair S a b,
              matchingWeightOn diag M ((S.erase a).erase b) m := by
                change
                  (∑ m : MatchingOn ((S.erase a).erase b),
                    (M a b * M b a) *
                      matchingWeightOn diag M ((S.erase a).erase b) m) =
                    (M a b * M b a) *
                      ∑ m : MatchingOn ((S.erase a).erase b),
                        matchingWeightOn diag M ((S.erase a).erase b) m
                rw [Finset.mul_sum]

theorem matchingOn_mate_mem {α : Type} [DecidableEq α] {S : Finset α}
    (m : MatchingOn S) {a b : α} (ha : a ∈ S) (hab : m.1.mate a = some b) :
    b ∈ S := by
  by_contra hb
  have hnone := m.2 b hb
  have hback := m.1.mate_symm a b hab
  rw [hnone] at hback
  cases hback

def unmatchedFiber {α : Type} [DecidableEq α] (S : Finset α) (a : α) :=
  {m : MatchingOn S // m.1.mate a = none}

def pairedFiber {α : Type} [DecidableEq α] (S : Finset α) (a b : α) :=
  {m : MatchingOn S // m.1.mate a = some b}
instance finiteUnmatchedFiber {α : Type} [Finite α] [DecidableEq α]
    (S : Finset α) (a : α) : Finite (unmatchedFiber S a) :=
  Finite.of_injective Subtype.val Subtype.val_injective

instance finitePairedFiber {α : Type} [Finite α] [DecidableEq α]
    (S : Finset α) (a b : α) : Finite (pairedFiber S a b) :=
  Finite.of_injective Subtype.val Subtype.val_injective

noncomputable instance fintypeUnmatchedFiber {α : Type} [Finite α] [DecidableEq α]
    (S : Finset α) (a : α) : Fintype (unmatchedFiber S a) := Fintype.ofFinite _

noncomputable instance fintypePairedFiber {α : Type} [Finite α] [DecidableEq α]
    (S : Finset α) (a b : α) : Fintype (pairedFiber S a b) := Fintype.ofFinite _

theorem matchingSum_split_by_mate {α R : Type} [Fintype α] [DecidableEq α]
    [CommSemiring R]
    (diag : α → R) (M : α → α → R) (S : Finset α) (a : α)
    [Fintype (MatchingOn S)] :
    (∑ m : MatchingOn S, matchingWeightOn diag M S m) =
      (∑ m : unmatchedFiber S a, matchingWeightOn diag M S m.1) +
        ∑ b : α, ∑ m : pairedFiber S a b,
          matchingWeightOn diag M S m.1 := by
  classical
  let f : MatchingOn S → R := fun m => matchingWeightOn diag M S m
  let g : MatchingOn S → Option α := fun m => m.1.mate a
  calc
    (∑ m : MatchingOn S, f m) =
        ∑ o : Option α, ∑ m : {m : MatchingOn S // g m = o}, f m.1 :=
      (Fintype.sum_fiberwise g f).symm
    _ = (∑ m : unmatchedFiber S a, f m.1) +
        ∑ b : α, ∑ m : pairedFiber S a b, f m.1 := by
      rw [Fintype.sum_option]
      apply congrArg₂ HAdd.hAdd
      · exact @Fintype.sum_equiv
          {m : MatchingOn S // g m = none} (unmatchedFiber S a) R
          (Subtype.fintype fun m => g m = none) (fintypeUnmatchedFiber S a)
          inferInstance (Equiv.refl _) (fun m => f m.1) (fun m => f m.1)
          (by intro m; rfl)
      · apply Finset.sum_congr rfl
        intro b hb
        exact @Fintype.sum_equiv
          {m : MatchingOn S // g m = some b} (pairedFiber S a b) R
          (Subtype.fintype fun m => g m = some b) (fintypePairedFiber S a b)
          inferInstance (Equiv.refl _) (fun m => f m.1) (fun m => f m.1)
          (by intro m; rfl)

theorem pairedFiber_sum_eq_zero_of_not_mem {α R : Type} [Fintype α] [DecidableEq α]
    [CommSemiring R] (diag : α → R) (M : α → α → R)
    (S : Finset α) (a b : α) (ha : a ∈ S) (hb : b ∉ S.erase a)
    [Fintype {m : MatchingOn S // m.1.mate a = some b}] :
    (∑ m : {m : MatchingOn S // m.1.mate a = some b},
      matchingWeightOn diag M S m.1) = 0 := by
  apply Finset.sum_eq_zero
  intro m hm
  have hbS := matchingOn_mate_mem m.1 ha m.2
  have hba := m.1.1.mate_ne a b m.2
  have hbErase : b ∈ S.erase a := Finset.mem_erase.mpr ⟨hba.symm, hbS⟩
  exact (hb hbErase).elim

end P06WeightedMatching

open P06WeightedMatching

theorem solution {α R : Type} [Fintype α]
    [DecidableEq α] [LinearOrder α] [CommSemiring R]
    (diag : α → R) (M : α → α → R) (S : Finset α) (a : α)
    (ha : a ∈ S) (hleast : ∀ x ∈ S, a ≤ x)
    [Fintype (MatchingOn S)] :
    (∑ m : MatchingOn S, matchingWeightOn diag M S m) =
      diag a * ∑ m : MatchingOn (S.erase a),
        matchingWeightOn diag M (S.erase a) m +
      ∑ b : α, if hb : b ∈ S.erase a then
        if hlt : a < b then
          M a b * M b a *
            ∑ m : matchingOnErasePair S a b,
              matchingWeightOn diag M ((S.erase a).erase b) m
        else 0
      else 0 := by
  classical
  have hsplit := matchingSum_split_by_mate diag M S a
  have hun := matchingSum_unmatched_case diag M S a ha
  have hun' :
      (∑ m : unmatchedFiber S a, matchingWeightOn diag M S m.1) =
        diag a * ∑ m : MatchingOn (S.erase a),
          matchingWeightOn diag M (S.erase a) m := by
    calc
      (∑ m : unmatchedFiber S a, matchingWeightOn diag M S m.1) =
          ∑ m : {m : MatchingOn S // m.1.mate a = none},
            matchingWeightOn diag M S m.1 := by
        let e : {m : MatchingOn S // m.1.mate a = none} ≃
            unmatchedFiber S a := Equiv.refl _
        exact (@Fintype.sum_equiv
          {m : MatchingOn S // m.1.mate a = none} (unmatchedFiber S a) R
          (Subtype.fintype fun (m : MatchingOn S) => m.1.mate a = none)
          (fintypeUnmatchedFiber S a) inferInstance e
          (fun m : {m : MatchingOn S // m.1.mate a = none} =>
            matchingWeightOn diag M S m.1)
          (fun m : unmatchedFiber S a => matchingWeightOn diag M S m.1)
          (by intro m; rfl)).symm
      _ = diag a * ∑ m : MatchingOn (S.erase a),
            matchingWeightOn diag M (S.erase a) m := hun
  calc
    (∑ m : MatchingOn S, matchingWeightOn diag M S m) =
        (∑ m : unmatchedFiber S a, matchingWeightOn diag M S m.1) +
          ∑ b : α, ∑ m : pairedFiber S a b,
            matchingWeightOn diag M S m.1 := hsplit
    _ = diag a * ∑ m : MatchingOn (S.erase a),
          matchingWeightOn diag M (S.erase a) m +
        ∑ b : α, if hb : b ∈ S.erase a then
          if hlt : a < b then
            M a b * M b a *
              ∑ m : matchingOnErasePair S a b,
                matchingWeightOn diag M ((S.erase a).erase b) m
          else 0
        else 0 := by
      rw [hun']
      congr 1
      apply Finset.sum_congr rfl
      intro b hb
      by_cases hbe : b ∈ S.erase a
      · have hbS : b ∈ S := (Finset.mem_erase.mp hbe).2
        have hab : a ≠ b := (Finset.mem_erase.mp hbe).1.symm
        have hlt : a < b := lt_of_le_of_ne (hleast b hbS) hab
        have hpair := matchingSum_paired_case_fixed diag M S a b ha hbS hab
        calc
          (∑ m : pairedFiber S a b, matchingWeightOn diag M S m.1) =
              ∑ m : {m : MatchingOn S // m.1.mate a = some b},
                matchingWeightOn diag M S m.1 := by
            let e : {m : MatchingOn S // m.1.mate a = some b} ≃
                pairedFiber S a b := Equiv.refl _
            exact (@Fintype.sum_equiv
              {m : MatchingOn S // m.1.mate a = some b} (pairedFiber S a b) R
              (Subtype.fintype fun (m : MatchingOn S) => m.1.mate a = some b)
              (fintypePairedFiber S a b) inferInstance e
              (fun m : {m : MatchingOn S // m.1.mate a = some b} =>
                matchingWeightOn diag M S m.1)
              (fun m : pairedFiber S a b => matchingWeightOn diag M S m.1)
              (by intro m; rfl)).symm
          _ = M a b * M b a *
                ∑ m : matchingOnErasePair S a b,
                  matchingWeightOn diag M ((S.erase a).erase b) m := hpair
          _ = if hb : b ∈ S.erase a then
                if hlt : a < b then
                  M a b * M b a *
                    ∑ m : matchingOnErasePair S a b,
                      matchingWeightOn diag M ((S.erase a).erase b) m
                else 0
              else 0 := by simp [hbe, hlt]
      · have hzero := pairedFiber_sum_eq_zero_of_not_mem
          diag M S a b ha hbe
        calc
          (∑ m : pairedFiber S a b, matchingWeightOn diag M S m.1) =
              ∑ m : {m : MatchingOn S // m.1.mate a = some b},
                matchingWeightOn diag M S m.1 := by
            let e : {m : MatchingOn S // m.1.mate a = some b} ≃
                pairedFiber S a b := Equiv.refl _
            exact (@Fintype.sum_equiv
              {m : MatchingOn S // m.1.mate a = some b} (pairedFiber S a b) R
              (Subtype.fintype fun (m : MatchingOn S) => m.1.mate a = some b)
              (fintypePairedFiber S a b) inferInstance e
              (fun m : {m : MatchingOn S // m.1.mate a = some b} =>
                matchingWeightOn diag M S m.1)
              (fun m : pairedFiber S a b => matchingWeightOn diag M S m.1)
              (by intro m; rfl)).symm
          _ = 0 := hzero
          _ = if hb : b ∈ S.erase a then
                if hlt : a < b then
                  M a b * M b a *
                    ∑ m : matchingOnErasePair S a b,
                      matchingWeightOn diag M ((S.erase a).erase b) m
                else 0
              else 0 := by simp [hbe]

#print axioms solution
