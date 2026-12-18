-- Prove2me | solution 1 for MoriSovereignty.lemma_1_rate_of_substitution
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:09:44.296842+00:00
-- url     : https://prove2.me/submissions/953c0ebe-6551-43af-9fcc-f8bfc9cf21e5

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

open MoriSovereignty MoriSovereignty.Lottery

theorem sum_update2_aux {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*}
    (f : ∀ ℓ, X ℓ → ℝ) (z : ∀ i, X i) (j k : ι) (hjk : j ≠ k) (a : X j) (b : X k) :
    ∑ ℓ, f ℓ (update2 z j a k b ℓ) =
      ∑ ℓ, f ℓ (z ℓ) + (f j a - f j (z j)) + (f k b - f k (z k)) := by
  have h1 := sum_update_sub f (Function.update z j a) k b
  have h2 := sum_update_sub f z j a
  rw [Function.update_of_ne hjk.symm] at h1
  simp only [update2]
  linarith

theorem solution {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*}
    [∀ i, Nontrivial (X i)]
    (r : Pref (∀ i, X i)) (v : ∀ ℓ, X ℓ → ℝ) (w : ι → ℝ) (hw : ∀ ℓ, 0 < w ℓ)
    (hrep : IsVNMIndex r (fun x => ∑ ℓ, w ℓ * v ℓ (x ℓ)))
    (j k : ι) (hjk : j ≠ k) (xj yj : X j) (xk yk : X k)
    (hj : v j yj < v j xj) (hk : v k yk < v k xk) (z : ∀ i, X i) :
    let u : (∀ i, X i) → ℝ := fun x => ∑ ℓ, w ℓ * v ℓ (x ℓ)
    (∃ α β : unitInterval, IsRateWeights r j k xj yj xk yk z α β) ∧
      ∀ α β : unitInterval, IsRateWeights r j k xj yj xk yk z α β →
        ((α : ℝ) / β =
            (u (update2 z j xj k yk) - u (update2 z j yj k yk)) /
              (u (update2 z j yj k xk) - u (update2 z j yj k yk)) ∧
          (u (update2 z j xj k yk) - u (update2 z j yj k yk)) /
              (u (update2 z j yj k xk) - u (update2 z j yj k yk)) =
            w j * (v j xj - v j yj) / (w k * (v k xk - v k yk)) ∧
          ∀ u' : (∀ i, X i) → ℝ, Represents r u' →
            (α : ℝ) / β =
              (u' (update2 z j xj k yk) - u' (update2 z j yj k yk)) /
                (u' (update2 z j yj k xk) - u' (update2 z j yj k yk))) := by
  intro u
  have hS := fun (a : X j) (b : X k) =>
    sum_update2_aux (fun ℓ (t : X ℓ) => w ℓ * v ℓ t) z j k hjk a b
  -- the three utility differences
  set Dj := w j * (v j xj - v j yj) with hDj
  set Dk := w k * (v k xk - v k yk) with hDk
  have pj : 0 < Dj := mul_pos (hw j) (by linarith)
  have pk : 0 < Dk := mul_pos (hw k) (by linarith)
  have e1 : u (update2 z j xj k yk) - u (update2 z j yj k yk) = Dj := by
    simp only [u, hS]; ring
  have e2 : u (update2 z j yj k xk) - u (update2 z j yj k yk) = Dk := by
    simp only [u, hS]; ring
  have e3 : u (update2 z j xj k xk) - u (update2 z j yj k yk) = Dj + Dk := by
    simp only [u, hS]; ring
  -- general consequence of the two indifferences for any index representing `r`
  have gen : ∀ u' : (∀ i, X i) → ℝ, Represents r u' → ∀ α β : unitInterval,
      IsRateWeights r j k xj yj xk yk z α β →
      (α : ℝ) * (u' (update2 z j xj k xk) - u' (update2 z j yj k yk)) =
          u' (update2 z j xj k yk) - u' (update2 z j yj k yk) ∧
        (β : ℝ) * (u' (update2 z j xj k xk) - u' (update2 z j yj k yk)) =
          u' (update2 z j yj k xk) - u' (update2 z j yj k yk) := by
    intro u' hu' α β h
    obtain ⟨_, _, _, _, ⟨a1, a2⟩, ⟨b1, b2⟩⟩ := h
    rw [hu', expect_mix, expect_pure, expect_pure, expect_pure] at a1 a2 b1 b2
    constructor <;> linarith
  have hpos : ∀ u' : (∀ i, X i) → ℝ, Represents r u' →
      u' (update2 z j yj k yk) < u' (update2 z j xj k xk) := by
    intro u' hu'
    by_contra hcon
    push Not at hcon
    have h1 : r (pure (update2 z j yj k yk)) (pure (update2 z j xj k xk)) :=
      (rep_pure_iff hu' _ _).mpr hcon
    rw [rep_pure_iff hrep.2] at h1
    have : u (update2 z j xj k xk) ≤ u (update2 z j yj k yk) := h1
    linarith
  have ratio : ∀ u' : (∀ i, X i) → ℝ, Represents r u' → ∀ α β : unitInterval,
      IsRateWeights r j k xj yj xk yk z α β →
      (α : ℝ) / β = (u' (update2 z j xj k yk) - u' (update2 z j yj k yk)) /
        (u' (update2 z j yj k xk) - u' (update2 z j yj k yk)) := by
    intro u' hu' α β h
    obtain ⟨g1, g2⟩ := gen u' hu' α β h
    have hA := hpos u' hu'
    rw [← g1, ← g2, mul_div_mul_right _ _ (ne_of_gt (sub_pos.2 hA))]
  refine ⟨?_, fun α β h => ⟨ratio u hrep.2 α β h, by rw [e1, e2], fun u' hu' => ratio u' hu' α β h⟩⟩
  -- existence of the weights
  have hs : 0 < Dj + Dk := by linarith
  have mixeq : ∀ D : ℝ, D / (Dj + Dk) * (u (update2 z j xj k xk)) +
      (1 - D / (Dj + Dk)) * u (update2 z j yj k yk) = u (update2 z j yj k yk) + D := by
    intro D
    rw [show u (update2 z j xj k xk) = u (update2 z j yj k yk) + (Dj + Dk) by linarith]
    field_simp
    ring
  refine ⟨⟨Dj / (Dj + Dk), by positivity, by rw [div_le_one hs]; linarith⟩,
    ⟨Dk / (Dj + Dk), by positivity, by rw [div_le_one hs]; linarith⟩, ?_⟩
  refine ⟨show (0 : ℝ) < Dj / (Dj + Dk) by positivity,
    show Dj / (Dj + Dk) < (1 : ℝ) by rw [div_lt_one hs]; linarith,
    show (0 : ℝ) < Dk / (Dj + Dk) by positivity,
    show Dk / (Dj + Dk) < (1 : ℝ) by rw [div_lt_one hs]; linarith, ?_, ?_⟩
  all_goals
    refine ⟨?_, ?_⟩ <;> rw [hrep.2, expect_mix, expect_pure, expect_pure, expect_pure] <;>
    · have m1 := mixeq Dj
      have m2 := mixeq Dk
      simp only [u] at m1 m2 e1 e2
      try simp only [Subtype.coe_mk] at *
      linarith
