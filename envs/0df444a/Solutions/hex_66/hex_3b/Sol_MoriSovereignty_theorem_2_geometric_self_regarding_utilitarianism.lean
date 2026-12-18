-- Prove2me | solution 1 for MoriSovereignty.theorem_2_geometric_self_regarding_utilitarianism
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:24:14.739438+00:00
-- url     : https://prove2.me/submissions/b78e5b06-6064-410b-bd0c-5dc6ee270d1c

import Mathlib
import Definitions.hex_cd.hex_ef.Def_MoriSovereignty_SWF
import Definitions.hex_d9.hex_29.Def_MoriSovereignty_Outcomes
import Definitions.hex_b8.hex_62.Def_MoriSovereignty_Lottery

namespace MoriSovereignty
namespace Lottery

variable {Ω Ω' : Type*}

theorem expect_eq_sum (u : Ω → ℝ) (P : Lottery Ω) (s : Finset Ω) (hs : P.1.support ⊆ ↑s) :
    expect u P = ∑ ω ∈ s, (P.1 ω).toReal * u ω := by
  unfold expect
  apply Finset.sum_subset
  · intro ω hω
    simp only [Set.Finite.mem_toFinset] at hω
    exact hs hω
  · intro ω _ hω
    simp only [Set.Finite.mem_toFinset, PMF.mem_support_iff, not_not] at hω
    simp [hω]

theorem mass_sum (P : Lottery Ω) : ∑ ω ∈ P.2.toFinset, (P.1 ω).toReal = 1 := by
  rw [← ENNReal.toReal_sum (fun ω _ => PMF.apply_ne_top P.1 ω)]
  have h := P.1.tsum_coe
  rw [tsum_eq_sum (s := P.2.toFinset)] at h
  · rw [h]; simp
  · intro ω hω
    simpa [Set.Finite.mem_toFinset, PMF.mem_support_iff] using hω

theorem expect_const (c : ℝ) (P : Lottery Ω) : expect (fun _ => c) P = c := by
  unfold expect
  rw [← Finset.sum_mul, mass_sum, one_mul]

theorem expect_add (u v : Ω → ℝ) (P : Lottery Ω) :
    expect (fun ω => u ω + v ω) P = expect u P + expect v P := by
  simp [expect, mul_add, Finset.sum_add_distrib]

theorem expect_sub (u v : Ω → ℝ) (P : Lottery Ω) :
    expect (fun ω => u ω - v ω) P = expect u P - expect v P := by
  simp [expect, mul_sub, Finset.sum_sub_distrib]

theorem expect_const_mul (c : ℝ) (u : Ω → ℝ) (P : Lottery Ω) :
    expect (fun ω => c * u ω) P = c * expect u P := by
  simp only [expect, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  ring

theorem expect_sum {κ : Type*} (s : Finset κ) (u : κ → Ω → ℝ) (P : Lottery Ω) :
    expect (fun ω => ∑ k ∈ s, u k ω) P = ∑ k ∈ s, expect (u k) P := by
  simp only [expect, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem expect_congr {u v : Ω → ℝ} (h : ∀ ω, u ω = v ω) (P : Lottery Ω) :
    expect u P = expect v P := by
  rw [show u = v from funext h]

theorem expect_pure (u : Ω → ℝ) (ω : Ω) : expect u (pure ω) = u ω := by
  rw [expect_eq_sum u (pure ω) {ω} (by simp [pure, PMF.support_pure])]
  simp [pure]

theorem mix_apply (a : unitInterval) (P Q : Lottery Ω) (ω : Ω) :
    (mix a P Q).1 ω = ENNReal.ofReal a * P.1 ω + ENNReal.ofReal (1 - a) * Q.1 ω := by
  simp [mix, PMF.bind_apply, tsum_fintype, coin, PMF.ofFintype_apply]

theorem expect_mix (u : Ω → ℝ) (a : unitInterval) (P Q : Lottery Ω) :
    expect u (mix a P Q) = a * expect u P + (1 - a) * expect u Q := by
  classical
  set s := P.2.toFinset ∪ Q.2.toFinset
  have hP : P.1.support ⊆ ↑s := fun x hx => by simp [s, hx]
  have hQ : Q.1.support ⊆ ↑s := fun x hx => by simp [s, hx]
  have hM : (mix a P Q).1.support ⊆ ↑s := by
    intro x hx
    rw [PMF.mem_support_iff, mix_apply] at hx
    by_contra h
    simp only [s, Finset.coe_union, Set.mem_union, Finset.mem_coe, Set.Finite.mem_toFinset,
      PMF.mem_support_iff, not_or, not_not] at h
    apply hx
    rw [h.1, h.2]
    simp
  rw [expect_eq_sum _ _ s hM, expect_eq_sum _ _ s hP, expect_eq_sum _ _ s hQ, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h1 : (0 : ℝ) ≤ 1 - (a : ℝ) := by linarith [a.2.2]
  rw [mix_apply, ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (PMF.apply_ne_top _ _))
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (PMF.apply_ne_top _ _)), ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal a.2.1, ENNReal.toReal_ofReal h1]
  ring

theorem map_pure (f : Ω → Ω') (ω : Ω) : (pure ω).map f = pure (f ω) :=
  Subtype.ext (PMF.pure_map _ _)

theorem map_mix (f : Ω → Ω') (a : unitInterval) (P Q : Lottery Ω) :
    (mix a P Q).map f = mix a (P.map f) (Q.map f) := by
  apply Subtype.ext
  simp only [map, mix]
  rw [PMF.map_bind]
  congr 1
  funext b
  cases b <;> rfl

theorem expect_map (h : Ω' → ℝ) (f : Ω → Ω') (P : Lottery Ω) :
    expect h (P.map f) = expect (fun ω => h (f ω)) P := by
  classical
  set s := P.2.toFinset
  have hs : P.1.support ⊆ ↑s := fun x hx => by simp [s, hx]
  have hs' : (P.map f).1.support ⊆ ↑(s.image f) := by
    intro y hy
    simp only [map, PMF.support_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    simp only [Finset.coe_image]
    exact ⟨x, by simp [s, hx], rfl⟩
  rw [expect_eq_sum _ _ _ hs', expect_eq_sum _ _ _ hs]
  have key : ∀ y, ((P.map f).1 y).toReal = ∑ x ∈ s, if y = f x then (P.1 x).toReal else 0 := by
    intro y
    rw [show (P.map f).1 = P.1.map f from rfl, PMF.map_apply, tsum_eq_sum (s := s)]
    · rw [ENNReal.toReal_sum]
      · refine Finset.sum_congr rfl fun x _ => ?_
        split_ifs <;> simp
      · intro x _
        split_ifs <;> simp [PMF.apply_ne_top]
    · intro x hx
      have : P.1 x = 0 := by simpa [s, Set.Finite.mem_toFinset, PMF.mem_support_iff] using hx
      simp [this]
  simp_rw [key, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x hx => ?_
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_ite_eq' (s.image f) (f x)]
  simp [Finset.mem_image_of_mem f hx]

/-- equal marginals give equal expectations of functions of the marginal -/
theorem expect_comp_eq {g : Ω → Ω'} {P Q : Lottery Ω} (hPQ : P.map g = Q.map g) (h : Ω' → ℝ) :
    expect (fun ω => h (g ω)) P = expect (fun ω => h (g ω)) Q := by
  rw [← expect_map h g P, ← expect_map h g Q, hPQ]

end Lottery

open Lottery

theorem rep_pure_iff {Ω : Type*} {r : Pref Ω} {u : Ω → ℝ} (h : Represents r u) (x y : Ω) :
    r (pure x) (pure y) ↔ u y ≤ u x := by
  rw [h, expect_pure, expect_pure]

/-- Abstract ratio lemma: proportional differences. -/
theorem ratio_lemma {T : Type*} (d D : T → ℝ)
    (hsign : ∀ t, (0 ≤ d t ↔ 0 ≤ D t) ∧ (d t ≤ 0 ↔ D t ≤ 0))
    (hneg : ∀ t, ∃ t', d t' = -d t ∧ D t' = -D t)
    (hmix : ∀ t t', 0 < d t → 0 < d t' → ∀ a : ℝ, 0 < a → a < 1 →
      a * d t = (1 - a) * d t' → a * D t = (1 - a) * D t') :
    ∃ b : ℝ, 0 < b ∧ ∀ t, D t = b * d t := by
  have pos : ∀ t, 0 < d t → 0 < D t := by
    intro t ht
    by_contra h
    push Not at h
    have := ((hsign t).2.mpr h)
    linarith
  have zero : ∀ t, d t = 0 → D t = 0 := by
    intro t ht
    have h1 := (hsign t).1.mp (le_of_eq ht.symm)
    have h2 := (hsign t).2.mp (le_of_eq ht)
    linarith
  have posgen : ∀ b, 0 < b → (∀ t, 0 < d t → D t = b * d t) → ∀ t, D t = b * d t := by
    intro b _ hb t
    rcases lt_trichotomy (d t) 0 with h | h | h
    · obtain ⟨t', h1, h2⟩ := hneg t
      have := hb t' (by linarith)
      rw [h1, h2] at this
      linarith
    · rw [zero t h, h]; ring
    · exact hb t h
  by_cases hex : ∃ t0, 0 < d t0
  · obtain ⟨t0, ht0⟩ := hex
    have hD0 := pos t0 ht0
    refine ⟨D t0 / d t0, div_pos hD0 ht0, posgen _ (div_pos hD0 ht0) ?_⟩
    intro t ht
    have hs : 0 < d t + d t0 := by linarith
    have key := hmix t t0 ht ht0 (d t0 / (d t + d t0)) (div_pos ht0 hs)
      (by rw [div_lt_one hs]; linarith) (by field_simp; ring)
    field_simp at key ⊢
    linarith
  · push Not at hex
    refine ⟨1, one_pos, posgen 1 one_pos ?_⟩
    intro t ht
    linarith [hex t]

/-- **Agreement on a marginal-preserving class gives proportional differences.** If `r` and `r'`
(represented by `u`, `u'`) agree on every pair of lotteries with the same `g`-marginal, then
`u' x - u' y = a (u x - u y)` with a common `a > 0` whenever `g x = g y`. -/
theorem agree_pairs {Ω Ω' : Type*} (g : Ω → Ω') (r r' : Pref Ω) (u u' : Ω → ℝ)
    (hu : Represents r u) (hu' : Represents r' u')
    (hag : ∀ P Q : Lottery Ω, P.map g = Q.map g → (r P Q ↔ r' P Q)) :
    ∃ a : ℝ, 0 < a ∧ ∀ x y, g x = g y → u' x - u' y = a * (u x - u y) := by
  let T := {p : Ω × Ω // g p.1 = g p.2}
  have hpure : ∀ t : T, (r (pure t.1.1) (pure t.1.2) ↔ r' (pure t.1.1) (pure t.1.2)) ∧
      (r (pure t.1.2) (pure t.1.1) ↔ r' (pure t.1.2) (pure t.1.1)) := by
    intro t
    exact ⟨hag _ _ (by rw [map_pure, map_pure, t.2]), hag _ _ (by rw [map_pure, map_pure, t.2])⟩
  obtain ⟨b, hb, hall⟩ := ratio_lemma (T := T) (fun t => u t.1.1 - u t.1.2)
    (fun t => u' t.1.1 - u' t.1.2)
    (by
      intro t
      have h := hpure t
      rw [rep_pure_iff hu, rep_pure_iff hu', rep_pure_iff hu, rep_pure_iff hu'] at h
      constructor
      · constructor <;> intro hh
        · have := h.1.mp (by linarith); linarith
        · have := h.1.mpr (by linarith); linarith
      · constructor <;> intro hh
        · have := h.2.mp (by linarith); linarith
        · have := h.2.mpr (by linarith); linarith)
    (by
      intro t
      exact ⟨⟨(t.1.2, t.1.1), t.2.symm⟩, by ring, by ring⟩)
    (by
      intro t t' _ _ a ha0 ha1 heq
      let A : unitInterval := ⟨a, le_of_lt ha0, le_of_lt ha1⟩
      have hmap : (mix A (pure t.1.1) (pure t'.1.2)).map g =
          (mix A (pure t.1.2) (pure t'.1.1)).map g := by
        rw [map_mix, map_mix, map_pure, map_pure, map_pure, map_pure, t.2, t'.2]
      have h1 := hag _ _ hmap
      have h2 := hag _ _ hmap.symm
      rw [hu, hu'] at h1 h2
      simp only [expect_mix, expect_pure, A] at h1 h2
      have e1 : a * u t.1.2 + (1 - a) * u t'.1.1 ≤ a * u t.1.1 + (1 - a) * u t'.1.2 := by
        linarith
      have e2 : a * u t.1.1 + (1 - a) * u t'.1.2 ≤ a * u t.1.2 + (1 - a) * u t'.1.1 := by
        linarith
      have f1 := h1.mp e1
      have f2 := h2.mp e2
      linarith)
  exact ⟨b, hb, fun x y hxy => hall ⟨(x, y), hxy⟩⟩

/-- Converse: if `u' = a u + h ∘ g` with `a > 0`, then `r` and `r'` agree on pairs with equal
`g`-marginals. -/
theorem agree_of_factor {Ω Ω' : Type*} (g : Ω → Ω') (r r' : Pref Ω) (u u' : Ω → ℝ)
    (hu : Represents r u) (hu' : Represents r' u') (a : ℝ) (ha : 0 < a) (h : Ω' → ℝ)
    (hf : ∀ x, u' x = a * u x + h (g x)) :
    ∀ P Q : Lottery Ω, P.map g = Q.map g → (r P Q ↔ r' P Q) := by
  intro P Q hPQ
  have e : ∀ R : Lottery Ω, expect u' R = a * expect u R + expect (fun ω => h (g ω)) R := by
    intro R
    rw [expect_congr hf, expect_add, expect_const_mul]
  rw [hu, hu', e P, e Q, expect_comp_eq hPQ h]
  constructor <;> intro hh
  · nlinarith
  · nlinarith

theorem projOthers_update {ι : Type*} [DecidableEq ι] {X : ι → Type*} (x : ∀ j, X j) (i : ι)
    (s : X i) : projOthers i (Function.update x i s) = projOthers i x := by
  funext j
  simp [projOthers, Function.update_of_ne j.2]

theorem sum_update_sub {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*}
    (f : ∀ j, X j → ℝ) (x : ∀ j, X j) (i : ι) (s : X i) :
    ∑ j, f j (Function.update x i s j) - ∑ j, f j (x j) = f i s - f i (x i) := by
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Function.update_of_ne hj]
  · simp

/-- A function on a product invariant under single-coordinate changes is constant. -/
theorem const_of_update_invariant {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*}
    (F : (∀ j, X j) → ℝ) (hF : ∀ x i (s : X i), F (Function.update x i s) = F x)
    (x y : ∀ j, X j) : F y = F x := by
  have key : ∀ s : Finset ι, F (fun j => if j ∈ s then y j else x j) = F x := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have : (fun j => if j ∈ insert a s then y j else x j) =
          Function.update (fun j => if j ∈ s then y j else x j) a (y a) := by
        funext j
        by_cases hj : j = a
        · subst hj; simp
        · simp [hj]
      rw [this, hF, ih]
  have := key Finset.univ
  simpa using this

theorem joinAt_self {ι : Type*} [DecidableEq ι] {X : ι → Type*} (i : ι) (xi : X i)
    (xo : Others X i) : joinAt i xi xo i = xi := by
  simp [joinAt]

theorem projOthers_joinAt {ι : Type*} [DecidableEq ι] {X : ι → Type*} (i : ι) (xi : X i)
    (xo : Others X i) : projOthers i (joinAt i xi xo) = xo := by
  funext j
  simp [projOthers, joinAt, j.2]

theorem eq_of_projOthers_eq {ι : Type*} {X : ι → Type*} {x y : ∀ j, X j} {j : ι}
    (h : projOthers j x = projOthers j y) (i : ι) (hi : i ≠ j) : x i = y i :=
  congrFun h ⟨i, hi⟩

end MoriSovereignty

namespace MoriSovereignty
namespace T2

open Lottery

variable {ι : Type*} [Fintype ι] {X : ι → Type*}

theorem rep_unique {Ω : Type*} {r r' : Pref Ω} {u : Ω → ℝ} (h : Represents r u)
    (h' : Represents r' u) : r = r' := by
  funext P Q
  exact propext ((h P Q).trans (h' P Q).symm)

theorem rep_affine {Ω : Type*} {r : Pref Ω} {u : Ω → ℝ} (h : Represents r u) {a : ℝ}
    (ha : 0 < a) (c : ℝ) : Represents r (fun x => a * u x + c) := by
  intro P Q
  have e : ∀ R : Lottery Ω, expect (fun x => a * u x + c) R = a * expect u R + c := by
    intro R
    rw [expect_add, expect_const_mul, expect_const]
  rw [h P Q, e P, e Q]
  constructor <;> intro hh <;> nlinarith

theorem rep_congr {Ω : Type*} {r : Pref Ω} {u u' : Ω → ℝ} (h : Represents r u)
    (he : ∀ x, u x = u' x) : Represents r u' := by
  rw [show u' = u from funext fun x => (he x).symm]
  exact h

theorem agreeOn_refl (J : Set ι) (r : Pref (∀ j, X j)) : AgreeOn J r r :=
  fun _ _ _ => Iff.rfl

theorem agreeOn_trans {J : Set ι} {r r' r'' : Pref (∀ j, X j)} (h : AgreeOn J r r')
    (h' : AgreeOn J r' r'') : AgreeOn J r r'' :=
  fun P Q hPQ => (h P Q hPQ).trans (h' P Q hPQ)

theorem agreeOn_symm {J : Set ι} {r r' : Pref (∀ j, X j)} (h : AgreeOn J r r') :
    AgreeOn J r' r :=
  fun P Q hPQ => (h P Q hPQ).symm

theorem eq_of_update_invariant_on [DecidableEq ι] (J : Set ι) (F : (∀ j, X j) → ℝ)
    (hF : ∀ x, ∀ i ∈ J, ∀ s : X i, F (Function.update x i s) = F x)
    (x y : ∀ j, X j) (hxy : ∀ i, i ∉ J → x i = y i) : F y = F x := by
  classical
  have key : ∀ s : Finset ι, (∀ i ∈ s, i ∈ J) →
      F (fun j => if j ∈ s then y j else x j) = F x := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | insert a s ha ih =>
      intro hs
      have : (fun j => if j ∈ insert a s then y j else x j) =
          Function.update (fun j => if j ∈ s then y j else x j) a (y a) := by
        funext j
        by_cases hj : j = a
        · subst hj; simp
        · simp [hj]
      rw [this, hF _ a (hs a (Finset.mem_insert_self a s)),
        ih (fun i hi => hs i (Finset.mem_insert_of_mem hi))]
  have := key (Finset.univ.filter (· ∈ J)) (by intro i hi; simpa using hi)
  convert this using 2
  funext j
  by_cases hj : j ∈ J
  · simp [hj]
  · simp [hj, hxy j hj]

theorem agreeOn_of_inv [DecidableEq ι] [∀ i, Nonempty (X i)] (J : Set ι)
    {r r' : Pref (∀ j, X j)} {u u' : (∀ j, X j) → ℝ}
    (hu : Represents r u) (hu' : Represents r' u') {a : ℝ} (ha : 0 < a)
    (hinv : ∀ x, ∀ j ∈ J, ∀ s : X j,
      (u' (Function.update x j s) - u' x) - a * (u (Function.update x j s) - u x) = 0) :
    AgreeOn J r r' := by
  classical
  let z : ∀ j, X j := fun j => Classical.choice inferInstance
  let glue : Outside X J → ∀ j, X j := fun o j => if hj : j ∈ J then z j else o ⟨j, hj⟩
  let F : (∀ j, X j) → ℝ := fun x => u' x - a * u x
  have hF : ∀ x, ∀ i ∈ J, ∀ s : X i, F (Function.update x i s) = F x := by
    intro x i hi s
    have := hinv x i hi s
    simp only [F]
    linarith
  have hfac : ∀ x, u' x = a * u x + F (glue (projOutside J x)) := by
    intro x
    have := eq_of_update_invariant_on J F hF x (glue (projOutside J x)) (by
      intro i hi; simp [glue, hi, projOutside])
    simp only [F] at this ⊢
    linarith
  intro P Q hPQ
  exact agree_of_factor (projOutside J) r r' u u' hu hu' a ha (fun o => F (glue o)) hfac P Q hPQ

theorem update_coeff_of_agreeOn [DecidableEq ι] (J : Set ι) {r r' : Pref (∀ j, X j)}
    {u u' : (∀ j, X j) → ℝ} (hu : Represents r u) (hu' : Represents r' u')
    (hag : AgreeOn J r r') :
    ∃ a : ℝ, 0 < a ∧ ∀ x, ∀ j ∈ J, ∀ s : X j,
      u' (Function.update x j s) - u' x = a * (u (Function.update x j s) - u x) := by
  obtain ⟨a, ha, h⟩ := agree_pairs (projOutside J) r r' u u' hu hu' hag
  refine ⟨a, ha, fun x j hj s => h _ _ ?_⟩
  funext i
  have hij : i.1 ≠ j := fun h => i.2 (by rw [h]; exact hj)
  show Function.update x j s i.1 = x i.1
  exact Function.update_of_ne hij _ _

theorem lin_update [DecidableEq ι] (c : ℝ) (β : ι → ℝ) (v : ∀ j, X j → ℝ) (x : ∀ j, X j) (j : ι)
    (s : X j) :
    (c + ∑ m, β m * v m (Function.update x j s m)) - (c + ∑ m, β m * v m (x m)) =
      β j * (v j s - v j (x j)) := by
  have := sum_update_sub (fun m (t : X m) => β m * v m t) x j s
  linarith

/-- coefficientwise proportionality from agreement on `S_J` -/
theorem coeff_prop [DecidableEq ι] [∀ i, Nonempty (X i)] (J : Set ι) {r r' : Pref (∀ j, X j)}
    {v v' : ∀ j, X j → ℝ} {c c' : ℝ} {ω ω' : ι → ℝ}
    (h : Represents r (fun x => c + ∑ j, ω j * v j (x j)))
    (h' : Represents r' (fun x => c' + ∑ j, ω' j * v' j (x j)))
    (hag : AgreeOn J r r') :
    ∃ a, 0 < a ∧ ∀ j ∈ J, ∀ s t : X j,
      ω' j * (v' j s - v' j t) = a * (ω j * (v j s - v j t)) := by
  classical
  obtain ⟨a, ha, hh⟩ := update_coeff_of_agreeOn J h h' hag
  refine ⟨a, ha, fun j hj s t => ?_⟩
  let z : ∀ j, X j := fun j => Classical.choice inferInstance
  have e := hh (Function.update z j t) j hj s
  rw [Function.update_idem] at e
  have e1 := lin_update c' ω' v' (Function.update z j t) j s
  have e2 := lin_update c ω v (Function.update z j t) j s
  rw [Function.update_idem, Function.update_self] at e1 e2
  rw [← e1, ← e2]
  exact e

/-- **Functional equation** (proof of Theorem 2, Step 2, p. 27): a positive, multiplicative,
idempotent and symmetric function of `n` positive reals is the geometric mean. -/
theorem geom_of_mult [DecidableEq ι] [Nonempty ι] (F : (ι → ℝ) → ℝ)
    (hpos : ∀ a, (∀ i, 0 < a i) → 0 < F a)
    (hmul : ∀ a b, (∀ i, 0 < a i) → (∀ i, 0 < b i) → F (a * b) = F a * F b)
    (hidem : ∀ c, 0 < c → F (fun _ => c) = c)
    (hsymm : ∀ a, (∀ i, 0 < a i) → ∀ σ : Equiv.Perm ι, F (fun i => a (σ i)) = F a) :
    ∀ a, (∀ i, 0 < a i) → F a = (∏ i, a i) ^ ((1 : ℝ) / (Fintype.card ι : ℝ)) := by
  classical
  obtain ⟨i0⟩ := ‹Nonempty ι›
  let e : ι → ℝ → ι → ℝ := fun i c => Function.update (fun _ => (1 : ℝ)) i c
  have epos : ∀ i c, 0 < c → ∀ m, 0 < e i c m := by
    intro i c hc m
    by_cases h : m = i
    · subst h; simp [e, hc]
    · simp [e, h]
  have prodform : ∀ a : ι → ℝ, (∀ i, 0 < a i) → ∀ s : Finset ι,
      F (fun m => if m ∈ s then a m else 1) = ∏ i ∈ s, F (e i (a i)) := by
    intro a ha s
    induction s using Finset.induction_on with
    | empty => simpa using hidem 1 one_pos
    | insert i s hi ih =>
      have : (fun m => if m ∈ insert i s then a m else 1) =
          (fun m => if m ∈ s then a m else 1) * e i (a i) := by
        funext m
        by_cases hm : m = i
        · subst hm; simp [e, hi]
        · simp [e, hm]
      rw [this, hmul _ _ (fun m => by split_ifs; exacts [ha m, one_pos]) (epos i (a i) (ha i)),
        ih, Finset.prod_insert hi, mul_comm]
  let g : ℝ → ℝ := fun c => F (e i0 c)
  have hg : ∀ i c, 0 < c → F (e i c) = g c := by
    intro i c hc
    have h1 := hsymm (e i0 c) (epos i0 c hc) (Equiv.swap i i0)
    have h2 : (fun m => e i0 c (Equiv.swap i i0 m)) = e i c := by
      funext m
      simp only [e, Function.update_apply, Equiv.swap_apply_eq_iff, Equiv.swap_apply_right]
    rw [h2] at h1
    exact h1
  have hn : (Fintype.card ι) ≠ 0 := Fintype.card_ne_zero
  have hgval : ∀ c, 0 < c → g c = c ^ ((1 : ℝ) / (Fintype.card ι : ℝ)) := by
    intro c hc
    have h1 := prodform (fun _ => c) (fun _ => hc) Finset.univ
    simp only [Finset.mem_univ, if_true] at h1
    rw [hidem c hc, Finset.prod_congr rfl (fun i _ => hg i c hc), Finset.prod_const,
      Finset.card_univ] at h1
    have hgpos : 0 < g c := hpos _ (epos i0 c hc)
    calc g c = (g c ^ Fintype.card ι) ^ ((1 : ℝ) / (Fintype.card ι : ℝ)) := by
          rw [one_div, Real.pow_rpow_inv_natCast hgpos.le hn]
      _ = c ^ ((1 : ℝ) / (Fintype.card ι : ℝ)) := by rw [← h1]
  intro a ha
  have h1 := prodform a ha Finset.univ
  simp only [Finset.mem_univ, if_true] at h1
  rw [show (fun m => a m) = a from rfl] at h1
  rw [h1, Finset.prod_congr rfl (fun i _ => (hg i (a i) (ha i)).trans (hgval (a i) (ha i))),
    Real.finsetProd_rpow _ _ (fun i _ => (ha i).le)]

end T2
end MoriSovereignty

open MoriSovereignty MoriSovereignty.Lottery MoriSovereignty.T2

namespace MoriSovereignty.T2

variable {ι : Type*} [Fintype ι] {X : ι → Type*}

/-- the index `u_i = Σ_j α_{i,j} v_j` -/
noncomputable def U (v : ∀ j, X j → ℝ) (α : ι → ι → ℝ) (i : ι) : (∀ j, X j) → ℝ :=
  fun x => ∑ j, α i j * v j (x j)

/-- the profile represented by the indices `U v α i` -/
def prof (v : ∀ j, X j → ℝ) (α : ι → ι → ℝ) : ι → Pref (∀ j, X j) :=
  fun i P Q => expect (U v α i) Q ≤ expect (U v α i) P

theorem prof_rep (v : ∀ j, X j → ℝ) (α : ι → ι → ℝ) (i : ι) :
    Represents (prof v α i) (U v α i) := fun _ _ => Iff.rfl

def Bdd (v : ∀ j, X j → ℝ) : Prop := ∀ j, ∃ M, ∀ t, |v j t| ≤ M

def NC (v : ∀ j, X j → ℝ) (j : ι) : Prop := ∃ s t : X j, v j s ≠ v j t

/-- geometric weight `(Π_i α_{i,j})^{1/n}` -/
noncomputable def G (α : ι → ι → ℝ) (j : ι) : ℝ :=
  (∏ i, α i j) ^ ((1 : ℝ) / (Fintype.card ι : ℝ))

theorem G_pos {α : ι → ι → ℝ} (hα : ∀ i j, 0 < α i j) (j : ι) : 0 < G α j :=
  Real.rpow_pos_of_pos (Finset.prod_pos fun i _ => hα i j) _

theorem bdd_sum (v : ∀ j, X j → ℝ) (hv : Bdd v) (β : ι → ℝ) :
    ∃ M, ∀ x : ∀ j, X j, |∑ j, β j * v j (x j)| ≤ M := by
  choose M hM using hv
  refine ⟨∑ j, |β j| * M j, fun x => ?_⟩
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hM j (x j)) (abs_nonneg _)

theorem prof_SRU (v : ∀ j, X j → ℝ) (hv : Bdd v) (α : ι → ι → ℝ) (hα : ∀ i j, 0 < α i j) :
    IsSRUProfile (prof v α) :=
  ⟨v, α, hα, fun i => ⟨bdd_sum v hv (α i), prof_rep v α i⟩⟩

theorem U_update [DecidableEq ι] (v : ∀ j, X j → ℝ) (α : ι → ι → ℝ) (i : ι) (x : ∀ j, X j)
    (j : ι) (s : X j) :
    U v α i (Function.update x j s) - U v α i x = α i j * (v j s - v j (x j)) := by
  have := lin_update 0 (α i) v x j s
  simp only [zero_add] at this
  exact this

theorem bdd_of_index [DecidableEq ι] [∀ i, Nonempty (X i)] (v : ∀ j, X j → ℝ) (β : ι → ℝ)
    (hβ : ∀ j, 0 < β j) (hb : ∃ M, ∀ x : ∀ j, X j, |∑ j, β j * v j (x j)| ≤ M) : Bdd v := by
  obtain ⟨M, hM⟩ := hb
  intro j
  let z : ∀ j, X j := fun j => Classical.choice inferInstance
  refine ⟨(2 * M + β j * |v j (z j)|) / β j, fun t => ?_⟩
  have e := lin_update 0 β v z j t
  simp only [zero_add] at e
  have h1 := hM (Function.update z j t)
  have h2 := hM z
  rw [le_div_iff₀ (hβ j)]
  have : β j * v j t = (∑ m, β m * v m (Function.update z j t m)) - (∑ m, β m * v m (z m))
      + β j * v j (z j) := by linarith
  rw [show |v j t| * β j = |β j * v j t| by rw [abs_mul, abs_of_pos (hβ j)]; ring, this]
  rw [abs_le] at h1 h2 ⊢
  have hb0 := (hβ j).le
  have h4 : β j * v j (z j) ≤ β j * |v j (z j)| := mul_le_mul_of_nonneg_left (le_abs_self _) hb0
  have h5 : -(β j * |v j (z j)|) ≤ β j * v j (z j) := by
    have := mul_le_mul_of_nonneg_left (neg_abs_le (v j (z j))) hb0
    linarith
  constructor <;> linarith

/-- **Individual sovereignty** for `Φ` (proof of Theorem 2, first paragraph, p. 26), together
with Theorem 1's conclusion: the social preference at a profile in `D` is represented by a
positive linear combination of the self-regarding utilities. -/
theorem social_rep [DecidableEq ι] [∀ i, Nonempty (X i)] [Nonempty ι]
    (Φ : (ι → Pref (∀ j, X j)) → Pref (∀ j, X j))
    (hΦ : ∀ p, IsSRUProfile p → VNMRational (Φ p)) (hI : IndepOutsideConcerns Φ)
    (hU : Unanimous Φ) (v : ∀ j, X j → ℝ) (hv : Bdd v) (α : ι → ι → ℝ)
    (hα : ∀ i j, 0 < α i j) :
    ∃ (c : ℝ) (ω : ι → ℝ), (∀ j, 0 < ω j) ∧
      Represents (Φ (prof v α)) (fun x => c + ∑ j, ω j * v j (x j)) := by
  obtain ⟨u0, -, hrep0⟩ := hΦ _ (prof_SRU v hv α hα)
  obtain ⟨i0⟩ := ‹Nonempty ι›
  let one : ι → ι → ℝ := fun _ _ => 1
  have hone : ∀ i j, 0 < one i j := fun _ _ => one_pos
  have hconst : prof v one = fun _ => prof v one i0 := rfl
  have hUn : Φ (prof v one) = prof v one i0 := by
    rw [hconst]
    exact hU _ (hconst ▸ prof_SRU v hv one hone)
  -- agreement of each `≿_k` with `≿*` on `S_{i}`
  have hag : ∀ i k, AgreeOn ({i} : Set ι) (prof v α k) (prof v one k) := by
    intro i k
    refine agreeOn_of_inv {i} (prof_rep v α k) (prof_rep v one k) (inv_pos.2 (hα k i)) ?_
    intro x j hj s
    rw [Set.mem_singleton_iff] at hj
    subst hj
    rw [U_update, U_update, inv_mul_cancel_left₀ (ne_of_gt (hα k j))]
    simp [one]
  have hsov : ∀ i, AgreeOn ({i} : Set ι) (prof v α i) (Φ (prof v α)) := by
    intro i
    have h1 := hI (prof v α) (prof v one) (prof_SRU v hv α hα) (prof_SRU v hv one hone) {i}
      ⟨i, rfl⟩ (hag i)
    rw [hUn] at h1
    exact agreeOn_trans (hag i i) (agreeOn_symm h1)
  have hb : ∀ i, ∃ b : ℝ, 0 < b ∧ ∀ x, ∀ s : X i,
      u0 (Function.update x i s) - u0 x = b * (U v α i (Function.update x i s) - U v α i x) := by
    intro i
    obtain ⟨b, hb, h⟩ := update_coeff_of_agreeOn {i} (prof_rep v α i) hrep0 (hsov i)
    exact ⟨b, hb, fun x s => h x i rfl s⟩
  choose b hb hbu using hb
  let ω : ι → ℝ := fun i => b i * α i i
  let F : (∀ j, X j) → ℝ := fun x => u0 x - ∑ j, ω j * v j (x j)
  have hF : ∀ x i (s : X i), F (Function.update x i s) = F x := by
    intro x i s
    have e1 := hbu i x s
    rw [U_update] at e1
    have e2 := lin_update 0 ω v x i s
    simp only [zero_add] at e2
    simp only [F, ω] at e2 ⊢
    nlinarith
  let z : ∀ j, X j := fun j => Classical.choice inferInstance
  refine ⟨F z, ω, fun i => mul_pos (hb i) (hα i i), rep_congr hrep0 fun x => ?_⟩
  have := const_of_update_invariant F hF z x
  simp only [F] at this
  linarith

/-- uniqueness of the ratio of two coefficients across representations that agree on
`S_{j,k}` -/
theorem ratio_eq_of_agree [DecidableEq ι] [∀ i, Nonempty (X i)] {r r' : Pref (∀ j, X j)}
    {v v' : ∀ j, X j → ℝ} {c c' : ℝ} {ω ω' : ι → ℝ} (hω : ∀ m, 0 < ω m)
    (h : Represents r (fun x => c + ∑ j, ω j * v j (x j)))
    (h' : Represents r' (fun x => c' + ∑ j, ω' j * v' j (x j)))
    (j k : ι) (hag : AgreeOn ({j, k} : Set ι) r r') (hvj : v' j = v j) (hvk : v' k = v k)
    (nj : NC v j) (nk : NC v k) : ω' j / ω' k = ω j / ω k := by
  obtain ⟨a, ha, hh⟩ := coeff_prop _ h h' hag
  obtain ⟨s, t, hst⟩ := nj
  obtain ⟨s', t', hst'⟩ := nk
  have e1 := hh j (by simp) s t
  have e2 := hh k (by simp) s' t'
  rw [hvj] at e1
  rw [hvk] at e2
  have f1 : ω' j = a * ω j := by
    rw [← mul_assoc] at e1
    exact mul_right_cancel₀ (sub_ne_zero.2 hst) e1
  have f2 : ω' k = a * ω k := by
    rw [← mul_assoc] at e2
    exact mul_right_cancel₀ (sub_ne_zero.2 hst') e2
  rw [f1, f2, mul_div_mul_left _ _ (ne_of_gt ha)]

theorem rpow_prod_const (c : ℝ) (hc : 0 < c) [Nonempty ι] :
    (∏ _i : ι, c) ^ ((1 : ℝ) / (Fintype.card ι : ℝ)) = c := by
  rw [Finset.prod_const, Finset.card_univ, one_div,
    Real.pow_rpow_inv_natCast hc.le Fintype.card_ne_zero]

theorem geo_scale (x y a : ι → ℝ) (hx : ∀ i, 0 < x i) (ha : ∀ i, 0 < a i) (ρ : ℝ) (hρ : 0 < ρ)
    [Nonempty ι] (h : ∀ i, y i = a i * x i / ρ) :
    (∏ i, y i) ^ ((1 : ℝ) / (Fintype.card ι : ℝ)) =
      (∏ i, a i) ^ ((1 : ℝ) / (Fintype.card ι : ℝ)) *
        (∏ i, x i) ^ ((1 : ℝ) / (Fintype.card ι : ℝ)) / ρ := by
  rw [Finset.prod_congr rfl (fun i _ => h i), Finset.prod_div_distrib, Finset.prod_mul_distrib,
    Real.div_rpow (mul_nonneg (Finset.prod_nonneg fun i _ => (ha i).le)
      (Finset.prod_nonneg fun i _ => (hx i).le)) (Finset.prod_nonneg fun i _ => hρ.le),
    Real.mul_rpow (Finset.prod_nonneg fun i _ => (ha i).le)
      (Finset.prod_nonneg fun i _ => (hx i).le), rpow_prod_const ρ hρ]

/-- Steps 1–2 of the proof of Theorem 2 (pp. 26–27): when three individuals `j, k, ℓ` are
self-concerned, society's weight ratio between `j` and `k` is the geometric mean of the
individuals' ratios. -/
theorem world [DecidableEq ι] [∀ i, Nonempty (X i)] [Nonempty ι]
    (Φ : (ι → Pref (∀ j, X j)) → Pref (∀ j, X j))
    (hΦ : ∀ p, IsSRUProfile p → VNMRational (Φ p)) (hI : IndepOutsideConcerns Φ)
    (hU : Unanimous Φ) (hA : Anonymous Φ) (v : ∀ j, X j → ℝ) (hv : Bdd v)
    (j k l : ι) (hjk : j ≠ k) (hkl : k ≠ l) (hjl : j ≠ l) (nj : NC v j) (nk : NC v k)
    (nl : NC v l)
    (α : ι → ι → ℝ) (hα : ∀ i m, 0 < α i m) (c : ℝ) (ω : ι → ℝ) (hω : ∀ m, 0 < ω m)
    (hrep : Represents (Φ (prof v α)) (fun x => c + ∑ m, ω m * v m (x m))) :
    ω j / ω k = G α j / G α k := by
  have hex : ∀ β : ι → ι → ℝ, ∃ (c : ℝ) (ω : ι → ℝ), (∀ i m, 0 < β i m) →
      (∀ m, 0 < ω m) ∧ Represents (Φ (prof v β)) (fun x => c + ∑ m, ω m * v m (x m)) := by
    intro β
    by_cases hβ : ∀ i m, 0 < β i m
    · obtain ⟨c, ω, h1, h2⟩ := social_rep Φ hΦ hI hU v hv β hβ
      exact ⟨c, ω, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun _ => 1, fun h => (hβ h).elim⟩
  choose C W hCW using hex
  let R : ι → ι → (ι → ι → ℝ) → ℝ := fun p q β => W β p / W β q
  have Wpos : ∀ β : ι → ι → ℝ, (∀ i m, 0 < β i m) → ∀ m, 0 < W β m := fun β hβ => (hCW β hβ).1
  -- Fact A: the social ratio depends only on the individual ratios (independence of outside
  -- concerns on `S_{p,q}`)
  have factA : ∀ p q, NC v p → NC v q → ∀ β β' : ι → ι → ℝ, (∀ i m, 0 < β i m) →
      (∀ i m, 0 < β' i m) → (∀ i, β i p / β i q = β' i p / β' i q) → R p q β = R p q β' := by
    intro p q np nq β β' hβ hβ' hrat
    have hag : ∀ i, AgreeOn ({p, q} : Set ι) (prof v β i) (prof v β' i) := by
      intro i
      refine agreeOn_of_inv _ (prof_rep v β i) (prof_rep v β' i) (div_pos (hβ' i q) (hβ i q)) ?_
      intro x m hm s
      rw [U_update, U_update]
      have key : β' i m = β' i q / β i q * β i m := by
        have h1 := hrat i
        have hq := ne_of_gt (hβ i q)
        have hq' := ne_of_gt (hβ' i q)
        rcases hm with rfl | hm
        · field_simp at h1 ⊢
          linarith
        · rw [Set.mem_singleton_iff] at hm
          subst hm
          field_simp
      linear_combination (v m s - v m (x m)) * key
    have h1 := hI _ _ (prof_SRU v hv β hβ) (prof_SRU v hv β' hβ') {p, q} ⟨p, by simp⟩ hag
    exact (ratio_eq_of_agree (hCW β hβ).1 (hCW β hβ).2 (hCW β' hβ').2 p q h1 rfl rfl np nq).symm
  -- Fact U: unanimity
  have factU : ∀ p q, NC v p → NC v q → ∀ γ : ι → ℝ, (∀ m, 0 < γ m) →
      R p q (fun _ => γ) = γ p / γ q := by
    intro p q np nq γ hγ
    have hpos : ∀ i m, 0 < (fun _ : ι => γ) i m := fun _ m => hγ m
    obtain ⟨i0⟩ := ‹Nonempty ι›
    have hconst : prof v (fun _ => γ) = fun _ => prof v (fun _ => γ) i0 := rfl
    have hUn : Φ (prof v (fun _ => γ)) = prof v (fun _ => γ) i0 := by
      rw [hconst]
      exact hU _ (hconst ▸ prof_SRU v hv _ hpos)
    have hr2 : Represents (Φ (prof v (fun _ => γ))) (fun x => 0 + ∑ m, γ m * v m (x m)) := by
      rw [hUn]
      exact rep_congr (prof_rep v _ i0) (fun x => by simp [U])
    exact ratio_eq_of_agree hγ hr2 (hCW _ hpos).2 p q (agreeOn_refl _ _) rfl rfl np nq
  -- Fact S: anonymity
  have factS : ∀ p q, NC v p → NC v q → ∀ β : ι → ι → ℝ, (∀ i m, 0 < β i m) →
      ∀ σ : Equiv.Perm ι, R p q (fun k => β (σ.symm k)) = R p q β := by
    intro p q np nq β hβ σ
    have hβσ : ∀ i m, 0 < β (σ.symm i) m := fun i m => hβ _ m
    have heq : Φ (prof v (fun k => β (σ.symm k))) = Φ (prof v β) :=
      hA _ (prof_SRU v hv β hβ) σ
    have h2 := (hCW _ hβσ).2
    rw [heq] at h2
    exact ratio_eq_of_agree (hCW β hβ).1 (hCW β hβ).2 h2 p q (agreeOn_refl _ _) rfl rfl np nq
  -- the aggregation functions `φ_{p,q}`
  let B : ι → ι → (ι → ℝ) → ι → ι → ℝ := fun p _ a i m => if m = p then a i else 1
  have Bpos : ∀ p q (a : ι → ℝ), (∀ i, 0 < a i) → ∀ i m, 0 < B p q a i m := by
    intro p q a ha i m
    simp only [B]
    split_ifs
    · exact ha i
    · exact one_pos
  let Fn : ι → ι → (ι → ℝ) → ℝ := fun p q a => R p q (B p q a)
  have reduce : ∀ p q, p ≠ q → NC v p → NC v q → ∀ β : ι → ι → ℝ, (∀ i m, 0 < β i m) →
      R p q β = Fn p q (fun i => β i p / β i q) := by
    intro p q hpq np nq β hβ
    refine factA p q np nq β _ hβ (Bpos p q _ fun i => div_pos (hβ i p) (hβ i q)) fun i => ?_
    simp [B, Ne.symm hpq]
  have idem : ∀ p q, p ≠ q → NC v p → NC v q → ∀ c : ℝ, 0 < c → Fn p q (fun _ => c) = c := by
    intro p q hpq np nq c hc
    have := factU p q np nq (fun m => if m = p then c else 1) (fun m => by
      split_ifs; exacts [hc, one_pos])
    simp only [Ne.symm hpq, if_true, if_false, div_one] at this
    exact this
  have symm : ∀ p q, NC v p → NC v q → ∀ a : ι → ℝ, (∀ i, 0 < a i) →
      ∀ σ : Equiv.Perm ι, Fn p q (fun i => a (σ i)) = Fn p q a := by
    intro p q np nq a ha σ
    have := factS p q np nq (B p q a) (Bpos p q a ha) σ.symm
    simp only [Equiv.symm_symm] at this
    exact this
  have three : ∀ p q r, p ≠ q → q ≠ r → p ≠ r → NC v p → NC v q → NC v r →
      ∀ a b : ι → ℝ, (∀ i, 0 < a i) → (∀ i, 0 < b i) →
      Fn p q a * Fn q r b = Fn p r (a * b) := by
    intro p q r hpq hqr hpr np nq nr a b ha hb
    let β : ι → ι → ℝ := fun i m => if m = p then a i * b i else if m = q then b i else 1
    have hβ : ∀ i m, 0 < β i m := by
      intro i m
      simp only [β]
      split_ifs
      · exact mul_pos (ha i) (hb i)
      · exact hb i
      · exact one_pos
    have e1 := reduce p q hpq np nq β hβ
    have e2 := reduce q r hqr nq nr β hβ
    have e3 := reduce p r hpr np nr β hβ
    have r1 : (fun i => β i p / β i q) = a := by
      funext i
      simp only [β, if_true, Ne.symm hpq, if_false]
      field_simp [ne_of_gt (hb i)]
    have r2 : (fun i => β i q / β i r) = b := by
      funext i
      simp only [β, if_true, Ne.symm hpq, Ne.symm hqr, Ne.symm hpr, if_false, hpq]
      simp
    have r3 : (fun i => β i p / β i r) = a * b := by
      funext i
      simp only [β, if_true, Ne.symm hpr, Ne.symm hqr, if_false, Pi.mul_apply]
      simp
    rw [r1] at e1
    rw [r2] at e2
    rw [r3] at e3
    rw [← e1, ← e2, ← e3]
    simp only [R]
    field_simp [ne_of_gt (Wpos β hβ q)]
  -- solve the functional equation for `φ_{j,k}`
  have one1 : ∀ p q, p ≠ q → NC v p → NC v q → Fn p q 1 = 1 := fun p q hpq np nq =>
    idem p q hpq np nq 1 one_pos
  have one_pos' : ∀ i : ι, 0 < (1 : ι → ℝ) i := fun _ => one_pos
  have hjl_eq : ∀ a : ι → ℝ, (∀ i, 0 < a i) → Fn j k a = Fn j l a := by
    intro a ha
    have := three j k l hjk hkl hjl nj nk nl a 1 ha one_pos'
    rw [one1 k l hkl nk nl, mul_one, mul_one] at this
    exact this
  have hkl_eq : ∀ b : ι → ℝ, (∀ i, 0 < b i) → Fn k l b = Fn j l b := by
    intro b hb
    have := three j k l hjk hkl hjl nj nk nl 1 b one_pos' hb
    rw [one1 j k hjk nj nk, one_mul, one_mul] at this
    exact this
  have hmul : ∀ a b : ι → ℝ, (∀ i, 0 < a i) → (∀ i, 0 < b i) →
      Fn j k (a * b) = Fn j k a * Fn j k b := by
    intro a b ha hb
    have := three j k l hjk hkl hjl nj nk nl a b ha hb
    rw [hjl_eq (a * b) (fun i => mul_pos (ha i) (hb i)), ← this, hkl_eq b hb, ← hjl_eq b hb]
  have hgeom := geom_of_mult (Fn j k)
    (fun a ha => Wpos _ (Bpos j k a ha) j |> fun h1 => div_pos h1 (Wpos _ (Bpos j k a ha) k))
    hmul (idem j k hjk nj nk) (symm j k nj nk)
  -- conclusion
  have e0 := ratio_eq_of_agree (hCW α hα).1 (hCW α hα).2 hrep j k (agreeOn_refl _ _) rfl rfl nj nk
  rw [e0, show W α j / W α k = R j k α from rfl, reduce j k hjk nj nk α hα,
    hgeom _ (fun i => div_pos (hα i j) (hα i k)), Finset.prod_div_distrib,
    Real.div_rpow (Finset.prod_nonneg fun i _ => (hα i j).le)
      (Finset.prod_nonneg fun i _ => (hα i k).le)]
  rfl

/-- If `w' − a w` is unchanged by every single-coordinate update, then `w'` is a positive affine
transform of `w` and represents the same preference. -/
theorem rep_of_update_prop [DecidableEq ι] [∀ i, Nonempty (X i)] {r : Pref (∀ j, X j)}
    {w w' : (∀ j, X j) → ℝ} (hw : Represents r w) {a : ℝ} (ha : 0 < a)
    (h : ∀ x m (s : X m), w' (Function.update x m s) - w' x =
      a * (w (Function.update x m s) - w x)) : Represents r w' := by
  let F : (∀ j, X j) → ℝ := fun x => w' x - a * w x
  have hF : ∀ x m (s : X m), F (Function.update x m s) = F x := by
    intro x m s
    have := h x m s
    simp only [F]
    linarith
  let z : ∀ j, X j := fun j => Classical.choice inferInstance
  have h1 := rep_affine hw ha (F z)
  refine rep_congr h1 fun x => ?_
  have := const_of_update_invariant F hF z x
  simp only [F] at this
  linarith

/-- `⇒` of Theorem 2. -/
theorem forward [DecidableEq ι] [∀ i, Nontrivial (X i)] (hn : 3 ≤ Fintype.card ι)
    (Φ : (ι → Pref (∀ j, X j)) → Pref (∀ j, X j))
    (hΦ : ∀ p, IsSRUProfile p → VNMRational (Φ p)) (hI : IndepOutsideConcerns Φ)
    (hU : Unanimous Φ) (hA : Anonymous Φ) : GeometricSRU Φ := by
  classical
  intro p v α hα hp
  haveI : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨i0⟩ := ‹Nonempty ι›
  have hpeq : p = prof v α := funext fun i => rep_unique (hp i).2 (prof_rep v α i)
  have hv : Bdd v := by
    obtain ⟨M, hM⟩ := (hp i0).1
    exact bdd_of_index v (α i0) (hα i0) ⟨M, fun x => hM x⟩
  subst hpeq
  obtain ⟨c, ω, hω, hrep⟩ := social_rep Φ hΦ hI hU v hv α hα
  have hratio : ∀ j k, j ≠ k → NC v j → NC v k → ω j / ω k = G α j / G α k := by
    intro j k hjk nj nk
    obtain ⟨l, hlj, hlk⟩ : ∃ l, l ≠ j ∧ l ≠ k := by
      by_contra h
      push Not at h
      have hsub : (Finset.univ : Finset ι) ⊆ {j, k} := fun l _ => by
        by_cases hl : l = j
        · simp [hl]
        · simp [h l hl]
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.card_le_two (a := j) (b := k)
      rw [Finset.card_univ] at h1
      omega
    obtain ⟨t0, t1, ht⟩ := exists_pair_ne (X l)
    let w : X l → ℝ := fun t => if t = t0 then 1 else 0
    let v' : ∀ m, X m → ℝ := Function.update v l w
    have hv'j : v' j = v j := Function.update_of_ne hlj.symm _ _
    have hv'k : v' k = v k := Function.update_of_ne hlk.symm _ _
    have hv'l : v' l = w := Function.update_self _ _ _
    have hbdd' : Bdd v' := by
      intro m
      by_cases hm : m = l
      · subst hm
        refine ⟨1, fun t => ?_⟩
        rw [hv'l]
        simp only [w]
        split_ifs <;> simp
      · rw [show v' m = v m from Function.update_of_ne hm _ _]
        exact hv m
    have nl : NC v' l := ⟨t0, t1, by rw [hv'l]; simp [w, Ne.symm ht]⟩
    obtain ⟨c', ω', hω', hrep'⟩ := social_rep Φ hΦ hI hU v' hbdd' α hα
    have hw := world Φ hΦ hI hU hA v' hbdd' j k l hjk (Ne.symm hlk) (Ne.symm hlj)
      (by rw [NC, hv'j]; exact nj) (by rw [NC, hv'k]; exact nk) nl α hα c' ω' hω' hrep'
    have hag : ∀ i, AgreeOn ({j, k} : Set ι) (prof v α i) (prof v' α i) := by
      intro i
      refine agreeOn_of_inv _ (prof_rep v α i) (prof_rep v' α i) one_pos ?_
      intro x m hm s
      rw [U_update, U_update]
      have : v' m = v m := by
        rcases hm with rfl | hm
        · exact hv'j
        · rw [Set.mem_singleton_iff] at hm; subst hm; exact hv'k
      rw [this]
      ring
    have h1 := hI _ _ (prof_SRU v hv α hα) (prof_SRU v' hbdd' α hα) {j, k} ⟨j, by simp⟩ hag
    have h2 := ratio_eq_of_agree hω hrep hrep' j k h1 hv'j hv'k nj nk
    rw [← h2, hw]
  -- a common factor
  have hlam : ∃ lam : ℝ, 0 < lam ∧ ∀ m (s t : X m),
      ω m * (v m s - v m t) = lam * (G α m * (v m s - v m t)) := by
    by_cases hex : ∃ j0, NC v j0
    · obtain ⟨j0, n0⟩ := hex
      have hG0 := G_pos hα j0
      refine ⟨ω j0 / G α j0, div_pos (hω j0) hG0, fun m s t => ?_⟩
      by_cases hm : NC v m
      · by_cases hmj : m = j0
        · subst hmj
          field_simp
        · have h1 := hratio m j0 hmj hm n0
          have hGm := G_pos hα m
          have : ω m = ω j0 / G α j0 * G α m := by
            rw [div_eq_div_iff (ne_of_gt (hω j0)) hG0.ne'] at h1
            rw [div_mul_eq_mul_div, eq_div_iff hG0.ne']
            linarith
          rw [this]
          ring
      · have : v m s = v m t := by
          by_contra h
          exact hm ⟨s, t, h⟩
        rw [this]
        ring
    · push Not at hex
      refine ⟨1, one_pos, fun m s t => ?_⟩
      have : v m s = v m t := by
        by_contra h
        exact (hex m) ⟨s, t, h⟩ |>.elim
      rw [this]
      ring
  obtain ⟨lam, hlam0, hlamc⟩ := hlam
  -- `u_0 = c + Σ ω v` is a positive affine transform of the geometric index
  have hG : Represents (Φ (prof v α)) (fun x => ∑ j, G α j * v j (x j)) := by
    refine rep_of_update_prop hrep (inv_pos.2 hlam0) fun x m s => ?_
    have e1 := lin_update 0 (G α) v x m s
    have e2 := lin_update c ω v x m s
    simp only [zero_add] at e1
    rw [e1, e2, hlamc m s (x m)]
    field_simp
  exact hG

/-- `⇐` of Theorem 2 (omitted in the paper, p. 28). -/
theorem backward [DecidableEq ι] [∀ i, Nontrivial (X i)] [Nonempty ι]
    (Φ : (ι → Pref (∀ j, X j)) → Pref (∀ j, X j)) (hG : GeometricSRU Φ) :
    IndepOutsideConcerns Φ ∧ Unanimous Φ ∧ Anonymous Φ := by
  classical
  obtain ⟨i0⟩ := ‹Nonempty ι›
  refine ⟨?_, ?_, ?_⟩
  · -- independence of outside concerns
    intro p p' hp hp' J _ hag
    obtain ⟨v, α, hα, hrep⟩ := hp
    obtain ⟨v', α', hα', hrep'⟩ := hp'
    have h1 := hG p v α hα hrep
    have h2 := hG p' v' α' hα' hrep'
    have hco : ∀ i, ∃ a : ℝ, 0 < a ∧ ∀ m ∈ J, ∀ s t : X m,
        α' i m * (v' m s - v' m t) = a * (α i m * (v m s - v m t)) := by
      intro i
      exact coeff_prop J (c := 0) (c' := 0) (rep_congr (hrep i).2 fun x => by simp)
        (rep_congr (hrep' i).2 fun x => by simp) (hag i)
    choose a ha hah using hco
    set A := (∏ i, a i) ^ ((1 : ℝ) / (Fintype.card ι : ℝ))
    have hA0 : 0 < A := Real.rpow_pos_of_pos (Finset.prod_pos fun i _ => ha i) _
    have key : ∀ m ∈ J, ∀ s t : X m,
        G α' m * (v' m s - v' m t) = A * (G α m * (v m s - v m t)) := by
      intro m hm s t
      by_cases hd : v m s - v m t = 0
      · have h0 := hah i0 m hm s t
        rw [hd, mul_zero, mul_zero] at h0
        have : v' m s - v' m t = 0 := by
          rcases mul_eq_zero.mp h0 with h | h
          · exact absurd h (ne_of_gt (hα' i0 m))
          · exact h
        rw [hd, this]
        ring
      · set ρ := (v' m s - v' m t) / (v m s - v m t)
        have hρ : ∀ i, α' i m * ρ = a i * α i m := by
          intro i
          have := hah i m hm s t
          simp only [ρ]
          field_simp
          linarith
        have hρpos : 0 < ρ := by
          have := hρ i0
          have h3 : 0 < α' i0 m * ρ := by rw [this]; exact mul_pos (ha i0) (hα i0 m)
          exact pos_of_mul_pos_right h3 (hα' i0 m).le
        have hscale := geo_scale (fun i => α i m) (fun i => α' i m) a (fun i => hα i m) ha ρ hρpos
          (fun i => by
            have := hρ i
            field_simp
            linarith)
        have hd' : v' m s - v' m t ≠ 0 := by
          intro h0
          simp only [ρ, h0, zero_div] at hρpos
          exact lt_irrefl _ hρpos
        simp only [G]
        rw [hscale]
        simp only [ρ, A]
        field_simp
    refine agreeOn_of_inv J h1 h2 hA0 fun x m hm s => ?_
    have e1 := lin_update 0 (G α) v x m s
    have e2 := lin_update 0 (G α') v' x m s
    simp only [zero_add] at e1 e2
    simp only [G] at e1 e2 key ⊢
    rw [e1, e2, key m hm s (x m)]
    ring
  · -- unanimity
    intro r hr
    obtain ⟨v, α, hα, hrep⟩ := hr
    have h1 := hG _ v α hα hrep
    have hco : ∀ i, ∃ a : ℝ, 0 < a ∧ ∀ m ∈ (Set.univ : Set ι), ∀ s t : X m,
        α i m * (v m s - v m t) = a * (α i0 m * (v m s - v m t)) := by
      intro i
      exact coeff_prop Set.univ (c := 0) (c' := 0) (rep_congr (hrep i0).2 fun x => by simp)
        (rep_congr (hrep i).2 fun x => by simp) (agreeOn_refl _ _)
    choose a ha hah using hco
    set A := (∏ i, a i) ^ ((1 : ℝ) / (Fintype.card ι : ℝ))
    have hA0 : 0 < A := Real.rpow_pos_of_pos (Finset.prod_pos fun i _ => ha i) _
    have key : ∀ m (s t : X m),
        G α m * (v m s - v m t) = A * (α i0 m * (v m s - v m t)) := by
      intro m s t
      by_cases hd : v m s - v m t = 0
      · rw [hd]; ring
      · have hα1 : ∀ i, α i m = a i * α i0 m / 1 := by
          intro i
          have := hah i m (Set.mem_univ _) s t
          rw [div_one, ← mul_assoc] at *
          exact mul_right_cancel₀ hd this
        have hscale := geo_scale (fun _ => α i0 m) (fun i => α i m) a (fun _ => hα i0 m) ha 1
          one_pos hα1
        simp only [G]
        rw [hscale, rpow_prod_const _ (hα i0 m), div_one]
        ring
    have hrw : Represents r (fun x => ∑ j, G α j * v j (x j)) := by
      refine rep_of_update_prop (hrep i0).2 hA0 fun x m s => ?_
      have e1 := lin_update 0 (G α) v x m s
      have e2 := lin_update 0 (α i0) v x m s
      simp only [zero_add] at e1 e2
      rw [e1, e2, key m s (x m)]
    exact rep_unique h1 (by simpa [G] using hrw)
  · -- anonymity
    intro p hp σ
    obtain ⟨v, α, hα, hrep⟩ := hp
    have h1 := hG p v α hα hrep
    have h2 := hG (fun k => p (σ.symm k)) v (fun i => α (σ.symm i)) (fun i j => hα _ j)
      (fun i => hrep (σ.symm i))
    have hprod : ∀ j, ∏ i, α (σ.symm i) j = ∏ i, α i j := fun j =>
      Equiv.prod_comp σ.symm (fun i => α i j)
    simp only [hprod] at h2
    exact rep_unique h2 h1

end MoriSovereignty.T2

open MoriSovereignty.T2 in
theorem solution {ι : Type*} [Fintype ι]
    {X : ι → Type*} [∀ i, Nontrivial (X i)] (hn : 3 ≤ Fintype.card ι)
    (Φ : (ι → Pref (∀ j, X j)) → Pref (∀ j, X j))
    (hΦ : ∀ p, IsSRUProfile p → VNMRational (Φ p)) :
    (IndepOutsideConcerns Φ ∧ Unanimous Φ ∧ Anonymous Φ) ↔ GeometricSRU Φ := by
  classical
  haveI : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  constructor
  · rintro ⟨hI, hU, hA⟩
    exact forward hn Φ hΦ hI hU hA
  · intro hG
    exact backward Φ hG
