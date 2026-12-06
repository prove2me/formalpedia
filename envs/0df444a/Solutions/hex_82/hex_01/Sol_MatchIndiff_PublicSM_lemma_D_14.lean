-- Prove2me | solution 1 for MatchIndiff.PublicSM.lemma_D_14
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T00:05:50.984594+00:00
-- url     : https://prove2.me/submissions/87ae7a10-4bbd-47ee-b0a2-39a02289f99c

import Mathlib
import Definitions.hex_2c.hex_4f.Def_MatchIndiff_PublicSM_Model

namespace MatchIndiff.PublicSM

theorem holder_spec {n m : ℕ} (μ : Matching n m) {h : Fin m} {d : Fin n}
    (hd : μ.holder h = some d) : μ.toFun d = some h := by
  have := List.find?_some hd
  simpa using this

theorem holder_eq_none_iff {n m : ℕ} (μ : Matching n m) (h : Fin m) :
    μ.holder h = none ↔ ∀ d, μ.toFun d ≠ some h := by
  unfold Matching.holder
  rw [List.find?_eq_none]
  simp

theorem holder_eq_some_iff {n m : ℕ} (μ : Matching n m) (h : Fin m) (d : Fin n) :
    μ.holder h = some d ↔ μ.toFun d = some h := by
  refine ⟨holder_spec μ, fun hd => ?_⟩
  cases hx : μ.holder h with
  | none => exact absurd hd ((holder_eq_none_iff μ h).1 hx d)
  | some x => rw [μ.inj x d h (holder_spec μ hx) hd]

theorem row_le {k : ℕ} {r : Fin k → ℕ} (hr : IsRow r) (a : Fin k) : r a ≤ k := by
  have key : ∀ j, ∀ a, r a = j → ∀ v, 1 ≤ v → v ≤ j → ∃ b, r b = v := by
    intro j
    induction j with
    | zero => intro a _ v h1 h2; omega
    | succ j ih =>
      intro a ha v h1 h2
      rcases Nat.lt_or_ge v (j + 1) with hv | hv
      · obtain ⟨b, hb⟩ := hr a (by omega)
        exact ih b (by omega) v h1 (by omega)
      · exact ⟨a, by omega⟩
  have hsub : Finset.Icc 1 (r a) ⊆ Finset.univ.image r := by
    intro v hv
    rw [Finset.mem_Icc] at hv
    obtain ⟨b, hb⟩ := key _ a rfl v hv.1 hv.2
    exact Finset.mem_image.2 ⟨b, Finset.mem_univ _, hb⟩
  have := Finset.card_le_card hsub
  rw [Nat.card_Icc] at this
  have h2 := Finset.card_image_le (s := (Finset.univ : Finset (Fin k))) (f := r)
  simp at h2
  omega

theorem rk_none {k : ℕ} (r : Fin k → ℕ) : rk r none = k + 1 := rfl

/-- An acceptable partner has rank equal to its row value, in `[1, k]`. -/
theorem rk_some_of_ne_zero {k : ℕ} {r : Fin k → ℕ} (hr : IsRow r) {a : Fin k} (ha : r a ≠ 0) :
    rk r (some a) = r a ∧ 1 ≤ r a ∧ r a ≤ k := by
  refine ⟨by simp [rk, ha], by omega, row_le hr a⟩

theorem stable_strong_of_super {n m : ℕ} {P : Fin n → Fin m → ℕ} {Q : Fin m → Fin n → ℕ}
    {μ : Matching n m} (hμ : IsStable StabKind.super P Q μ) : IsStable StabKind.strong P Q μ := by
  refine ⟨hμ.1, fun i h hb => hμ.2 i h ?_⟩
  obtain ⟨hne, h1, h2, _⟩ := hb
  exact ⟨hne, h1, h2⟩

/-- Under an IR matching with valid rows, a student's rank is at most `m` if matched and `m + 1`
otherwise. -/
theorem rk_student_le {n m : ℕ} {P : Fin n → Fin m → ℕ} {Q : Fin m → Fin n → ℕ}
    (hP : ∀ i, IsRow (P i)) {μ : Matching n m} (hIR : IsIR P Q μ) (i : Fin n) :
    rk (P i) (μ.toFun i) ≤ m + 1 ∧ ((μ.toFun i).isSome → rk (P i) (μ.toFun i) ≤ m) := by
  cases hx : μ.toFun i with
  | none => simp [rk]
  | some h =>
    have := rk_some_of_ne_zero (hP i) (hIR i h hx).1
    simp only [Option.isSome_some, forall_const]
    omega

theorem rk_school_le {n m : ℕ} {P : Fin n → Fin m → ℕ} {Q : Fin m → Fin n → ℕ}
    (hQ : ∀ h, IsRow (Q h)) {μ : Matching n m} (hIR : IsIR P Q μ) (h : Fin m) :
    rk (Q h) (μ.holder h) ≤ n + 1 ∧ ((μ.holder h).isSome → rk (Q h) (μ.holder h) ≤ n) := by
  cases hx : μ.holder h with
  | none => simp [rk]
  | some d =>
    have := rk_some_of_ne_zero (hQ h) (hIR d h (holder_spec μ hx)).2
    simp only [Option.isSome_some, forall_const]
    omega

/-- Rural-hospitals core: if `μ, ν` are strongly stable, every student strictly preferring `μ`
receives in `ν` the `μ`-school of some student strictly preferring `μ`. -/
theorem strong_core {n m : ℕ} (P : Fin n → Fin m → ℕ) (Q : Fin m → Fin n → ℕ)
    (hP : ∀ i, IsRow (P i)) (hQ : ∀ h, IsRow (Q h)) {μ ν : Matching n m}
    (hμ : IsStable StabKind.strong P Q μ) (hν : IsStable StabKind.strong P Q ν) (d : Fin n)
    (hd : rk (P d) (μ.toFun d) < rk (P d) (ν.toFun d)) :
    ∃ d₀, rk (P d₀) (μ.toFun d₀) < rk (P d₀) (ν.toFun d₀) ∧ (μ.toFun d₀).isSome ∧
      ν.toFun d = μ.toFun d₀ := by
  classical
  let A : Finset (Fin n) := Finset.univ.filter fun d => rk (P d) (μ.toFun d) < rk (P d) (ν.toFun d)
  -- each `d ∈ A` is matched in `μ` to `h`, and `h` holds some `d' ∈ A` in `ν`
  have step : ∀ d ∈ A, ∃ d', d' ∈ A ∧ ν.toFun d' = μ.toFun d ∧ (μ.toFun d).isSome := by
    intro d hdA
    have hd : rk (P d) (μ.toFun d) < rk (P d) (ν.toFun d) := (Finset.mem_filter.1 hdA).2
    have hνd := rk_student_le hP hν.1 d
    cases hμd : μ.toFun d with
    | none =>
      exfalso
      rw [hμd, rk_none] at hd
      omega
    | some h =>
      rw [hμd] at hd
      have hQd := rk_some_of_ne_zero (hQ h) (hμ.1 d h hμd).2
      have hne : ν.toFun d ≠ some h := by intro e; rw [e] at hd; omega
      have hnb := hν.2 d h
      simp only [Blocks, not_and, not_or] at hnb
      have hlt : rk (Q h) (ν.holder h) < rk (Q h) (some d) := by
        by_contra hc
        exact (hnb hne hd.le (not_lt.1 hc)).1 hd
      have hνh := rk_school_le hQ hν.1 h
      cases hhold : ν.holder h with
      | none => rw [hhold, rk_none] at hlt; omega
      | some d' =>
        rw [hhold] at hlt
        have hν' : ν.toFun d' = some h := holder_spec ν hhold
        refine ⟨d', ?_, hν', rfl⟩
        have hdd : d' ≠ d := by rintro rfl; exact hne hν'
        have hμne : μ.toFun d' ≠ some h := fun e => hdd (μ.inj d' d h e hμd)
        have hμhold : μ.holder h = some d := (holder_eq_some_iff μ h d).2 hμd
        have hnb' := hμ.2 d' h
        simp only [Blocks, not_and, not_or, hμhold] at hnb'
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        rw [hν']
        by_contra hc
        exact (hnb' hμne (not_lt.1 hc) hlt.le).2 hlt
  have : Nonempty (Fin n) := ⟨d⟩
  choose! f hfA hf hs using step
  have hmaps : Set.MapsTo f A A := fun x hx => hfA x hx
  have hinj : Set.InjOn f A := by
    intro x hx y hy hxy
    have e : μ.toFun x = μ.toFun y := by rw [← hf x hx, ← hf y hy, hxy]
    obtain ⟨h, hh⟩ := Option.isSome_iff_exists.1 (hs x hx)
    exact μ.inj x y h hh (e ▸ hh)
  have hsurj : Set.SurjOn f A A := Finset.surjOn_of_injOn_of_card_le f hmaps hinj le_rfl
  obtain ⟨d₀, hd₀A, hd₀⟩ := hsurj (Finset.mem_filter.2 ⟨Finset.mem_univ _, hd⟩)
  refine ⟨d₀, (Finset.mem_filter.1 hd₀A).2, hs d₀ hd₀A, ?_⟩
  rw [← hd₀, hf d₀ hd₀A]

/-- Strongly stable matchings match the same students and the same schools. -/
theorem strong_same_matched {n m : ℕ} (P : Fin n → Fin m → ℕ) (Q : Fin m → Fin n → ℕ)
    (hP : ∀ i, IsRow (P i)) (hQ : ∀ h, IsRow (Q h)) {μ ν : Matching n m}
    (hμ : IsStable StabKind.strong P Q μ) (hν : IsStable StabKind.strong P Q ν) :
    (∀ i, (μ.toFun i).isSome = (ν.toFun i).isSome) ∧
      ∀ h, (μ.holder h).isSome = (ν.holder h).isSome := by
  -- students matched in `μ` are matched in `ν`, for either order
  have stu : ∀ {μ ν : Matching n m}, IsStable StabKind.strong P Q μ →
      IsStable StabKind.strong P Q ν → ∀ i, (μ.toFun i).isSome → (ν.toFun i).isSome := by
    intro μ ν hμ hν i hi
    by_contra hc
    have hn : ν.toFun i = none := Option.not_isSome_iff_eq_none.1 hc
    have h1 := (rk_student_le hP hμ.1 i).2 hi
    have hlt : rk (P i) (μ.toFun i) < rk (P i) (ν.toFun i) := by rw [hn, rk_none]; omega
    obtain ⟨d₀, -, hs, he⟩ := strong_core P Q hP hQ hμ hν i hlt
    rw [hn] at he
    rw [← he] at hs
    exact absurd hs (by simp)
  have sch : ∀ {μ ν : Matching n m}, IsStable StabKind.strong P Q μ →
      IsStable StabKind.strong P Q ν → ∀ h, (μ.holder h).isSome → (ν.holder h).isSome := by
    intro μ ν hμ hν h hh
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 hh
    have hμd : μ.toFun d = some h := holder_spec μ hd
    by_contra hc
    have hn : ν.holder h = none := Option.not_isSome_iff_eq_none.1 hc
    have hne : ν.toFun d ≠ some h := (holder_eq_none_iff ν h).1 hn d
    have hQd := rk_some_of_ne_zero (hQ h) (hμ.1 d h hμd).2
    have hnb := hν.2 d h
    simp only [Blocks, not_and, not_or, hn] at hnb
    have hlt : rk (P d) (ν.toFun d) < rk (P d) (μ.toFun d) := by
      rw [hμd]
      by_contra hc'
      exact (hnb hne (not_lt.1 hc') (by rw [rk_none]; omega)).2 (by rw [rk_none]; omega)
    obtain ⟨d₀, -, -, he⟩ := strong_core P Q hP hQ hν hμ d hlt
    rw [hμd] at he
    exact (holder_eq_none_iff ν h).1 hn d₀ he.symm
  exact ⟨fun i => Bool.eq_iff_iff.2 ⟨stu hμ hν i, stu hν hμ i⟩,
    fun h => Bool.eq_iff_iff.2 ⟨sch hμ hν h, sch hν hμ h⟩⟩

/-- Lemma D.3: strongly (hence super-) stable matchings match the same students and schools. -/
theorem lemma_D_3_proof {n m : ℕ} (P : Fin n → Fin m → ℕ) (Q : Fin m → Fin n → ℕ)
    (hP : ∀ i, IsRow (P i)) (hQ : ∀ h, IsRow (Q h)) (μ ν : Matching n m) :
    (IsStable StabKind.strong P Q μ → IsStable StabKind.strong P Q ν →
      (∀ i, (μ.toFun i).isSome = (ν.toFun i).isSome) ∧
        ∀ h, (μ.holder h).isSome = (ν.holder h).isSome) ∧
    (IsStable StabKind.super P Q μ → IsStable StabKind.super P Q ν →
      (∀ i, (μ.toFun i).isSome = (ν.toFun i).isSome) ∧
        ∀ h, (μ.holder h).isSome = (ν.holder h).isSome) :=
  ⟨fun hμ hν => strong_same_matched P Q hP hQ hμ hν,
    fun hμ hν => strong_same_matched P Q hP hQ (stable_strong_of_super hμ)
      (stable_strong_of_super hν)⟩

/-- If `μ(d) = h`, `d` is not at `h` in strongly stable `ν` and ranks `ν(d)` no better than `h`,
then `h` weakly prefers its `ν`-holder to `d`. -/
theorem holder_le_of_strong {n m : ℕ} {P : Fin n → Fin m → ℕ} {Q : Fin m → Fin n → ℕ}
    {ν : Matching n m} (hν : IsStable StabKind.strong P Q ν) {d : Fin n} {h : Fin m}
    (hne : ν.toFun d ≠ some h) (hd : rk (P d) (some h) = rk (P d) (ν.toFun d)) :
    rk (Q h) (ν.holder h) ≤ rk (Q h) (some d) := by
  by_contra hc
  exact hν.2 d h ⟨hne, hd.le, (not_le.1 hc).le, Or.inr (not_le.1 hc)⟩

/-- Strongly stable matchings with equal student ranks have tied holders at every school matched
in `μ`. -/
theorem strong_holder_tied {n m : ℕ} (P : Fin n → Fin m → ℕ) (Q : Fin m → Fin n → ℕ)
    (hP : ∀ i, IsRow (P i)) (hQ : ∀ h, IsRow (Q h)) {μ ν : Matching n m}
    (hμ : IsStable StabKind.strong P Q μ) (hν : IsStable StabKind.strong P Q ν)
    (hr : ∀ i, rk (P i) (μ.toFun i) = rk (P i) (ν.toFun i)) (h : Fin m)
    (hs : (μ.holder h).isSome) : rk (Q h) (μ.holder h) = rk (Q h) (ν.holder h) := by
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 hs
  have hs' : (ν.holder h).isSome := ((strong_same_matched P Q hP hQ hμ hν).2 h) ▸ hs
  obtain ⟨d', hd'⟩ := Option.isSome_iff_exists.1 hs'
  have hμd := holder_spec μ hd
  have hνd' := holder_spec ν hd'
  rw [hd, hd']
  by_cases e : d = d'
  · rw [e]
  have h1 : ν.toFun d ≠ some h := fun x => e (ν.inj d d' h x hνd')
  have h2 : μ.toFun d' ≠ some h := fun x => e (μ.inj d d' h hμd x)
  have a := holder_le_of_strong hν h1 (by rw [← hμd, hr])
  have b := holder_le_of_strong hμ h2 (by rw [← hνd', hr])
  rw [hd'] at a
  rw [hd] at b
  omega

/-- Super-stable matchings with equal student ranks are equal. -/
theorem super_eq_of_rk {n m : ℕ} (P : Fin n → Fin m → ℕ) (Q : Fin m → Fin n → ℕ)
    (hP : ∀ i, IsRow (P i)) (hQ : ∀ h, IsRow (Q h)) {μ ν : Matching n m}
    (hμ : IsStable StabKind.super P Q μ) (hν : IsStable StabKind.super P Q ν)
    (hr : ∀ i, rk (P i) (μ.toFun i) = rk (P i) (ν.toFun i)) : μ = ν := by
  have sμ := stable_strong_of_super hμ
  have sν := stable_strong_of_super hν
  have hm := (strong_same_matched P Q hP hQ sμ sν).1
  ext1
  funext d
  cases hx : μ.toFun d with
  | none =>
    have := hm d
    rw [hx] at this
    exact (Option.not_isSome_iff_eq_none.1 (by simpa using this.symm)).symm
  | some h =>
    by_contra hne
    have hne' : ν.toFun d ≠ some h := fun x => hne x.symm
    have hhold : μ.holder h = some d := (holder_eq_some_iff μ h d).2 hx
    have ht := strong_holder_tied P Q hP hQ sμ sν hr h (by rw [hhold]; rfl)
    rw [hhold] at ht
    exact hν.2 d h ⟨hne', by rw [← hx, hr], ht.le⟩

end MatchIndiff.PublicSM

open MatchIndiff.PublicSM in
theorem solution {n m : ℕ} (P : Fin n → Fin m → ℕ) (Q : Fin m → Fin n → ℕ)
    (hP : ∀ i, IsRow (P i)) (hQ : ∀ h, IsRow (Q h)) (μ ν : Matching n m) :
    (IsStable StabKind.strong P Q μ → IsStable StabKind.strong P Q ν →
      (∀ i, rk (P i) (μ.toFun i) = rk (P i) (ν.toFun i)) →
      ((∀ i, (μ.toFun i).isSome = (ν.toFun i).isSome) ∧
        (∀ h, (μ.holder h).isSome = (ν.holder h).isSome) ∧
        ∀ h, (μ.holder h).isSome → rk (Q h) (μ.holder h) = rk (Q h) (ν.holder h))) ∧
    (IsStable StabKind.super P Q μ → IsStable StabKind.super P Q ν →
      (∀ i, rk (P i) (μ.toFun i) = rk (P i) (ν.toFun i)) → μ = ν) :=
  ⟨fun hμ hν hr => ⟨(strong_same_matched P Q hP hQ hμ hν).1,
      (strong_same_matched P Q hP hQ hμ hν).2, strong_holder_tied P Q hP hQ hμ hν hr⟩,
    fun hμ hν hr => super_eq_of_rk P Q hP hQ hμ hν hr⟩
