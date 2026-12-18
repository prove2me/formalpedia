-- Prove2me | solution 1 for MoriSovereignty.theorem_4_subjective_restricted_sovereignty
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:51:51.56851+00:00
-- url     : https://prove2.me/submissions/03234d45-6448-4197-a676-c4038eddb7a6

import Mathlib
import Definitions.hex_d9.hex_29.Def_MoriSovereignty_Outcomes
import Definitions.hex_b8.hex_62.Def_MoriSovereignty_Lottery
import Definitions.hex_34.hex_f1.Def_MoriSovereignty_Sovereignty
import Definitions.hex_67.hex_11.Def_MoriSovereignty_Savage
import Theorems.hex_d1.hex_e3.Thm_MoriSovereignty_lyapunov_nonatomic_subset
import Theorems.hex_ef.hex_04.Thm_MoriSovereignty_claim_3_thm_4_unique_social_coordinate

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
namespace Savage

open MeasureTheory

theorem measurable_projOthers {ι : Type*} {X : ι → Type*} [∀ i, MeasurableSpace (X i)] (i : ι) :
    Measurable (projOthers (X := X) i) :=
  measurable_pi_lambda _ fun j => measurable_pi_apply j.1

theorem integral_piecewise_const {S : Type*} [MeasurableSpace S] (μ : Measure S)
    [IsFiniteMeasure μ] {F : Set S} [DecidablePred (· ∈ F)] (hF : MeasurableSet F) (c d : ℝ) :
    ∫ s, F.piecewise (fun _ => c) (fun _ => d) s ∂μ = μ.real F * c + μ.real Fᶜ * d := by
  rw [integral_piecewise hF (integrableOn_const) (integrableOn_const), setIntegral_const,
    setIntegral_const, smul_eq_mul, smul_eq_mul]

theorem agreed_univ {S : Type*} [MeasurableSpace S] {ι : Type*} (π : ι → Measure S)
    (hπ : ∀ i, IsProbabilityMeasure (π i)) : AgreedEvent π Set.univ :=
  ⟨MeasurableSet.univ, fun i j => by rw [measure_univ, measure_univ]⟩

theorem agreed_empty {S : Type*} [MeasurableSpace S] {ι : Type*} (π : ι → Measure S) :
    AgreedEvent π ∅ :=
  ⟨MeasurableSet.empty, fun i j => by simp⟩

theorem agreed_compl {S : Type*} [MeasurableSpace S] {ι : Type*} (π : ι → Measure S)
    (hπ : ∀ i, IsProbabilityMeasure (π i)) {F : Set S} (hF : AgreedEvent π F) :
    AgreedEvent π Fᶜ :=
  ⟨hF.1.compl, fun i j => by rw [prob_compl_eq_one_sub hF.1, prob_compl_eq_one_sub hF.1, hF.2 i j]⟩

theorem isLotteryAct_const {S : Type*} [MeasurableSpace S] {ι : Type*} {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (π : ι → Measure S) (hπ : ∀ i, IsProbabilityMeasure (π i))
    (a : ∀ j, X j) : IsLotteryAct π (fun _ : S => a) := by
  refine ⟨measurable_const, fun A _ => ?_⟩
  classical
  by_cases ha : a ∈ A
  · simp only [Set.preimage_const, ha, if_true]; exact agreed_univ π hπ
  · simp only [Set.preimage_const, ha, if_false]; exact agreed_empty π

theorem isLotteryAct_piecewise {S : Type*} [MeasurableSpace S] {ι : Type*} {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (π : ι → Measure S) (hπ : ∀ i, IsProbabilityMeasure (π i))
    {F : Set S} [DecidablePred (· ∈ F)] (hF : AgreedEvent π F) (a b : ∀ j, X j) :
    IsLotteryAct π (F.piecewise (fun _ => a) (fun _ => b)) := by
  refine ⟨Measurable.piecewise hF.1 measurable_const measurable_const, fun A _ => ?_⟩
  classical
  rw [Set.piecewise_preimage]
  by_cases ha : a ∈ A <;> by_cases hb : b ∈ A <;>
    simp only [Set.preimage_const, ha, hb, if_true, if_false, Set.ite_univ, Set.ite_empty,
      Set.ite_same]
  · exact agreed_univ π hπ
  · simpa [Set.ite] using hF
  · simpa [Set.ite, Set.compl_eq_univ_diff] using agreed_compl π hπ hF
  · exact agreed_empty π

theorem seu_const_iff {S : Type*} [MeasurableSpace S] {ι : Type*} {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] {r : ActPref S X} {u : (∀ j, X j) → ℝ} {π : Measure S}
    (h : IsSEU r u π) (a b : ∀ j, X j) :
    r (fun _ => a) (fun _ => b) ↔ u b ≤ u a := by
  haveI := h.1
  rw [h.2.2.2.2.2 _ _ measurable_const measurable_const]
  simp

theorem seu_piecewise_iff {S : Type*} [MeasurableSpace S] {ι : Type*} {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] {r : ActPref S X} {u : (∀ j, X j) → ℝ} {π : Measure S}
    (h : IsSEU r u π) {F G : Set S} [DecidablePred (· ∈ F)] [DecidablePred (· ∈ G)]
    (hF : MeasurableSet F) (hG : MeasurableSet G) (a b c d : ∀ j, X j) :
    r (F.piecewise (fun _ => a) (fun _ => b)) (G.piecewise (fun _ => c) (fun _ => d)) ↔
      π.real G * u c + π.real Gᶜ * u d ≤ π.real F * u a + π.real Fᶜ * u b := by
  haveI := h.1
  rw [h.2.2.2.2.2 _ _ (Measurable.piecewise hF measurable_const measurable_const)
    (Measurable.piecewise hG measurable_const measurable_const)]
  have e : ∀ (H : Set S) [DecidablePred (· ∈ H)], MeasurableSet H → ∀ p q : ∀ j, X j,
      ∫ s, u (H.piecewise (fun _ => p) (fun _ => q) s) ∂π = π.real H * u p + π.real Hᶜ * u q := by
    intro H _ hH p q
    rw [← integral_piecewise_const π hH (u p) (u q)]
    congr 1
    funext s
    by_cases hs : s ∈ H <;> simp [Set.piecewise, hs]
  rw [e F hF, e G hG]

theorem map_map_projOthers {S : Type*} [MeasurableSpace S] {ι : Type*} {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : Measure S) (i : ι) {f : S → ∀ j, X j} (hf : Measurable f) :
    (μ.map f).map (projOthers i) = μ.map (fun s => projOthers i (f s)) :=
  Measure.map_map (measurable_projOthers i) hf

end Savage
end MoriSovereignty

namespace MoriSovereignty.T4

open MeasureTheory

/-- the family `π̂ = (π_0, π_1, …, π_n)` indexed by `Option ι` -/
def hatπ {S ι : Type*} [MeasurableSpace S] (π0 : Measure S) (π : ι → Measure S) :
    Option ι → Measure S
  | none => π0
  | some i => π i

theorem hatπ_finite {S ι : Type*} [MeasurableSpace S] (π0 : Measure S) (π : ι → Measure S)
    [IsFiniteMeasure π0] [∀ i, IsFiniteMeasure (π i)] : ∀ k, IsFiniteMeasure (hatπ π0 π k)
  | none => by simp only [hatπ]; infer_instance
  | some i => by simp only [hatπ]; infer_instance

theorem hatπ_nonatomic {S ι : Type*} [MeasurableSpace S] (π0 : Measure S) (π : ι → Measure S)
    (h0 : IsNonatomic π0) (h : ∀ i, IsNonatomic (π i)) : ∀ k, IsNonatomic (hatπ π0 π k)
  | none => h0
  | some i => h i

/-- **Convexity of the range** of a finite nonatomic vector measure (via Lyapunov). -/
theorem convex_events {S κ : Type*} [MeasurableSpace S] [Fintype κ] (ρ : κ → Measure S)
    [∀ k, IsFiniteMeasure (ρ k)] (hρ : ∀ k, IsNonatomic (ρ k)) (E E' : Set S)
    (hE : MeasurableSet E) (hE' : MeasurableSet E') (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    ∃ F, MeasurableSet F ∧ ∀ k, (ρ k).real F = β * (ρ k).real E + (1 - β) * (ρ k).real E' := by
  obtain ⟨G1, hG1, hG1m, hG1μ⟩ := lyapunov_nonatomic_subset ρ hρ (E \ E') (hE.diff hE') β hβ0 hβ1
  obtain ⟨G2, hG2, hG2m, hG2μ⟩ := lyapunov_nonatomic_subset ρ hρ (E' \ E) (hE'.diff hE) (1 - β)
    (by linarith) (by linarith)
  refine ⟨(E ∩ E' ∪ G1) ∪ G2, ((hE.inter hE').union hG1m).union hG2m, fun k => ?_⟩
  have d1 : Disjoint (E ∩ E') G1 :=
    Set.disjoint_left.2 fun x hx hx' => (hG1 hx').2 hx.2
  have d2 : Disjoint (E ∩ E' ∪ G1) G2 := by
    refine Set.disjoint_left.2 fun x hx hx' => ?_
    rcases hx with hx | hx
    · exact (hG2 hx').2 hx.1
    · exact (hG2 hx').2 (hG1 hx).1
  rw [measureReal_union d2 hG2m, measureReal_union d1 hG1m, hG1μ k, hG2μ k]
  have e1 := measureReal_inter_add_diff (μ := ρ k) (s := E) hE'
  have e2 := measureReal_inter_add_diff (μ := ρ k) (s := E') hE
  rw [Set.inter_comm E' E] at e2
  rw [← e1, ← e2]
  ring

/-- an event to which all the measures of the family give the same probability `p` -/
theorem common_event {S κ : Type*} [MeasurableSpace S] [Fintype κ] (ρ : κ → Measure S)
    [∀ k, IsProbabilityMeasure (ρ k)] (hρ : ∀ k, IsNonatomic (ρ k)) (p : ℝ) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) : ∃ F, MeasurableSet F ∧ ∀ k, (ρ k).real F = p := by
  obtain ⟨F, -, hF, hFμ⟩ := lyapunov_nonatomic_subset ρ hρ Set.univ MeasurableSet.univ p hp0 hp1
  exact ⟨F, hF, fun k => by rw [hFμ k, probReal_univ, mul_one]⟩

/-- **Uniqueness of the social coordinate**, given the conclusion of Claim 2. -/
theorem zhat_unique {S ι : Type*} [MeasurableSpace S] [Fintype ι] (π0 : Measure S)
    (π : ι → Measure S) [IsProbabilityMeasure π0] [∀ i, IsProbabilityMeasure (π i)]
    (h0 : IsNonatomic π0) (h : ∀ i, IsNonatomic (π i))
    (hC2 : ∀ z0 : ℝ, (z0, fun _ : ι => (1 / 2 : ℝ)) ∈ rangeZhat π0 π → z0 = 1 / 2)
    (z : ι → ℝ) (z0 z0' : ℝ) (hz : (z0, z) ∈ rangeZhat π0 π) (hz' : (z0', z) ∈ rangeZhat π0 π) :
    z0 = z0' := by
  obtain ⟨E, hE, h1, h2⟩ := hz
  obtain ⟨E', hE', h1', h2'⟩ := hz'
  haveI := hatπ_finite π0 π
  obtain ⟨F, hF, hFμ⟩ := convex_events (hatπ π0 π) (hatπ_nonatomic π0 π h0 h) E E'ᶜ hE
    hE'.compl (1 / 2) (by norm_num) (by norm_num)
  have hc : ∀ (ν : Measure S) [IsProbabilityMeasure ν], ν.real E'ᶜ = 1 - ν.real E' := by
    intro ν _
    rw [measureReal_compl hE', probReal_univ]
  have key := hC2 (π0.real F) ⟨F, hF, rfl, fun i => ?_⟩
  · have e := hFμ none
    simp only [hatπ] at e
    rw [hc π0, key] at e
    simp only at h1 h1'
    rw [measureReal_def, measureReal_def] at e
    rw [h1, h1']
    linarith
  · have e := hFμ (some i)
    simp only [hatπ] at e
    rw [hc (π i)] at e
    have hzi := h2 i
    have hzi' := h2' i
    simp only at hzi hzi'
    rw [← measureReal_def] at hzi hzi' ⊢
    rw [e]
    rw [← hzi, ← hzi']
    ring

end MoriSovereignty.T4

open MoriSovereignty MoriSovereignty.Savage MoriSovereignty.T4 MeasureTheory

namespace MoriSovereignty.T4b

theorem hatπ_prob {S ι : Type*} [MeasurableSpace S] (π0 : Measure S) (π : ι → Measure S)
    [IsProbabilityMeasure π0] [∀ i, IsProbabilityMeasure (π i)] :
    ∀ k, IsProbabilityMeasure (hatπ π0 π k)
  | none => by simp only [hatπ]; infer_instance
  | some i => by simp only [hatπ]; infer_instance

theorem measurable_joinAt_right {ι : Type*} [DecidableEq ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (i : ι) (xi : X i) :
    Measurable (fun xo : Others X i => joinAt i xi xo) := by
  refine measurable_pi_lambda _ fun j => ?_
  by_cases h : j = i
  · subst h; simpa [joinAt] using measurable_const
  · simp only [joinAt, h, dif_neg, not_false_eq_true]
    exact measurable_pi_apply _

theorem bounded_integrable {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [IsFiniteMeasure ν]
    {v : Y → ℝ} (hv : Measurable v) {M : ℝ} (hM : ∀ y, |v y| ≤ M) : Integrable v ν :=
  Integrable.mono' (integrable_const M) hv.aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => by simpa [Real.norm_eq_abs] using hM y)

/-- elements of the span of a convex set containing `0` are multiples of differences -/
theorem span_repr {V : Type*} [AddCommGroup V] [Module ℝ V] (C : Set V) (hC : Convex ℝ C)
    (h0 : (0 : V) ∈ C) :
    ∀ x ∈ Submodule.span ℝ C, ∃ s : ℝ, 0 ≤ s ∧ ∃ q ∈ C, ∃ q' ∈ C, x = s • (q - q') := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact ⟨1, zero_le_one, x, hx, 0, h0, by simp⟩
  | zero => exact ⟨0, le_rfl, 0, h0, 0, h0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨s, hs, q, hq, q', hq', rfl⟩ := hx
    obtain ⟨t, ht, r, hr, r', hr', rfl⟩ := hy
    by_cases hst : s + t = 0
    · have hs0 : s = 0 := by linarith
      have ht0 : t = 0 := by linarith
      exact ⟨0, le_rfl, 0, h0, 0, h0, by simp [hs0, ht0]⟩
    · have hpos : 0 < s + t := lt_of_le_of_ne (by linarith) (Ne.symm hst)
      have e1 : (s + t) * (s / (s + t)) = s := by field_simp
      have e2 : (s + t) * (t / (s + t)) = t := by field_simp
      have hsum : s / (s + t) + t / (s + t) = 1 := by field_simp
      refine ⟨s + t, hpos.le, (s / (s + t)) • q + (t / (s + t)) • r,
        hC hq hr (by positivity) (by positivity) hsum,
        (s / (s + t)) • q' + (t / (s + t)) • r', hC hq' hr' (by positivity) (by positivity) hsum, ?_⟩
      simp only [smul_sub, smul_add, smul_smul, e1, e2]
      abel
  | smul c x _ hx =>
    obtain ⟨s, hs, q, hq, q', hq', rfl⟩ := hx
    by_cases hc : 0 ≤ c
    · exact ⟨c * s, mul_nonneg hc hs, q, hq, q', hq', by rw [smul_smul]⟩
    · refine ⟨-c * s, mul_nonneg (by linarith) hs, q', hq', q, hq, ?_⟩
      rw [smul_smul, ← neg_sub q q', smul_neg, neg_mul, neg_smul, neg_neg]

/-- **Aggregation of beliefs**: `π_0` is an affine combination of the `π_i`. -/
theorem beliefs {S ι : Type*} [MeasurableSpace S] [Fintype ι] (π0 : Measure S)
    (π : ι → Measure S) [IsProbabilityMeasure π0] [∀ i, IsProbabilityMeasure (π i)]
    (h0 : IsNonatomic π0) (h : ∀ i, IsNonatomic (π i))
    (huniq : ∀ (z : ι → ℝ) (z0 z0' : ℝ), (z0, z) ∈ rangeZhat π0 π → (z0', z) ∈ rangeZhat π0 π →
      z0 = z0') :
    ∃ θ : ι → ℝ, ∑ i, θ i = 1 ∧
      ∀ E : Set S, MeasurableSet E → (π0 E).toReal = ∑ i, θ i * (π i E).toReal := by
  classical
  haveI := hatπ_finite π0 π
  set Zh := rangeZhat π0 π with hZh
  have hconv : Convex ℝ Zh := by
    intro p hp q hq a b ha hb hab
    obtain ⟨E, hE, h1, h2⟩ := hp
    obtain ⟨E', hE', h1', h2'⟩ := hq
    obtain ⟨F, hF, hFμ⟩ := convex_events (hatπ π0 π) (hatπ_nonatomic π0 π h0 h) E E' hE hE' a ha
      (by linarith)
    have hb' : b = 1 - a := by linarith
    refine ⟨F, hF, ?_, fun i => ?_⟩
    · have e := hFμ none
      simp only [hatπ, measureReal_def] at e
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      rw [e, h1, h1', hb']
    · have e := hFμ (some i)
      simp only [hatπ, measureReal_def] at e
      simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [e, h2 i, h2' i, hb']
  have h0mem : (0 : ℝ × (ι → ℝ)) ∈ Zh := ⟨∅, MeasurableSet.empty, by simp, fun i => by simp⟩
  set V := Submodule.span ℝ Zh
  let f : V →ₗ[ℝ] (ι → ℝ) := (LinearMap.snd ℝ ℝ (ι → ℝ)).comp V.subtype
  have hker : LinearMap.ker f = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    obtain ⟨s, hs, q, hq, q', hq', hxq⟩ := span_repr Zh hconv h0mem x.1 x.2
    have hx2 : x.1.2 = 0 := hx
    rw [hxq] at hx2
    simp only [Prod.smul_snd, Prod.snd_sub] at hx2
    apply Subtype.ext
    rw [hxq]
    rcases eq_or_ne s 0 with hs0 | hs0
    · simp [hs0]
    · have e2 : q.2 = q'.2 := sub_eq_zero.1 ((smul_eq_zero.1 hx2).resolve_left hs0)
      have e1 : q.1 = q'.1 := huniq q.2 q.1 q'.1 hq (by rw [e2]; exact hq')
      have : q = q' := Prod.ext e1 e2
      simp [this]
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective f hker
  let L : (ι → ℝ) →ₗ[ℝ] ℝ := (LinearMap.fst ℝ ℝ (ι → ℝ)).comp (V.subtype.comp g)
  have hL : ∀ p ∈ Zh, L p.2 = p.1 := by
    intro p hp
    have := LinearMap.congr_fun hg ⟨p, Submodule.subset_span hp⟩
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at this
    have hfp : f ⟨p, Submodule.subset_span hp⟩ = p.2 := rfl
    rw [hfp] at this
    simp only [L, LinearMap.comp_apply, this]
    rfl
  let θ : ι → ℝ := fun i => L (fun j => if i = j then 1 else 0)
  have hLsum : ∀ z : ι → ℝ, L z = ∑ i, θ i * z i := by
    intro z
    rw [LinearMap.pi_apply_eq_sum_univ L z]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, mul_comm]
  have hE : ∀ E : Set S, MeasurableSet E → (π0 E).toReal = ∑ i, θ i * (π i E).toReal := by
    intro E hE
    have hp : ((π0 E).toReal, fun i => (π i E).toReal) ∈ Zh := ⟨E, hE, rfl, fun i => rfl⟩
    have := hL _ hp
    rw [hLsum] at this
    exact this.symm
  refine ⟨θ, ?_, hE⟩
  have := hE Set.univ MeasurableSet.univ
  simp only [measure_univ, ENNReal.toReal_one, mul_one] at this
  exact this.symm


/-- **Aggregation of utilities** under restricted sovereignty. -/
theorem utility {S : Type*} [MeasurableSpace S]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    [∀ i, Nontrivial (X i)]
    (r0 : ActPref S X) (u0 : (∀ j, X j) → ℝ) (π0 : Measure S) (h0 : IsSEU r0 u0 π0)
    (r : ι → ActPref S X) (u : ι → (∀ j, X j) → ℝ) (π : ι → Measure S)
    (hr : ∀ i, IsSEU (r i) (u i) (π i))
    (uii : ∀ i, X i → ℝ) (uio : ∀ i, Others X i → ℝ)
    (hdec : ∀ i, IsSubutilityDecomp (u i) i (uii i) (uio i))
    (hRS : RestrictedSovereign r0 r π) : IsPosLinComb u0 uii := by
  classical
  haveI := h0.1
  haveI hP : ∀ i, IsProbabilityMeasure (π i) := fun i => (hr i).1
  haveI := hatπ_prob π0 π
  have hev : ∀ p : ℝ, 0 ≤ p → p ≤ 1 →
      ∃ F, MeasurableSet F ∧ π0.real F = p ∧ ∀ i, (π i).real F = p := by
    intro p hp0 hp1
    obtain ⟨F, hF, hFμ⟩ := common_event (hatπ π0 π)
      (hatπ_nonatomic π0 π h0.2.1 fun i => (hr i).2.1) p hp0 hp1
    exact ⟨F, hF, hFμ none, fun i => hFμ (some i)⟩
  -- comparison of two-point lottery acts with pointwise equal `X_{-i}` components
  have cmp : ∀ i (p : ℝ), 0 ≤ p → p ≤ 1 → ∀ x y x' y' : ∀ j, X j,
      projOthers i x = projOthers i y → projOthers i x' = projOthers i y' →
      ((1 - p) * (u0 x' - u0 y') ≤ p * (u0 x - u0 y) ↔
        (1 - p) * (u i x' - u i y') ≤ p * (u i x - u i y)) := by
    intro i p hp0 hp1 x y x' y' hxy hxy'
    obtain ⟨F, hF, hF0, hFi⟩ := hev p hp0 hp1
    have hag : AgreedEvent π F := ⟨hF, fun j k => by
      rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)]
      exact (hFi j).trans (hFi k).symm⟩
    have hf := isLotteryAct_piecewise π hP hag x y'
    have hg := isLotteryAct_piecewise π hP hag y x'
    have hm : ((π i).map (F.piecewise (fun _ => x) (fun _ => y'))).map (projOthers i) =
        ((π i).map (F.piecewise (fun _ => y) (fun _ => x'))).map (projOthers i) := by
      rw [map_map_projOthers _ _ hf.1, map_map_projOthers _ _ hg.1]
      congr 1
      funext s
      by_cases hs : s ∈ F <;> simp [hs, hxy, hxy']
    have key := hRS i _ _ hf hg hm
    rw [seu_piecewise_iff h0 hF hF, seu_piecewise_iff (hr i) hF hF] at key
    have c0 : π0.real Fᶜ = 1 - p := by rw [measureReal_compl hF, probReal_univ, hF0]
    have ci : (π i).real Fᶜ = 1 - p := by rw [measureReal_compl hF, probReal_univ, hFi i]
    rw [hF0, c0, hFi i, ci] at key
    constructor
    · intro h; have := key.1 (by linarith); linarith
    · intro h; have := key.2 (by linarith); linarith
  -- proportionality of utility differences along `X_i`
  have prop : ∀ i, ∃ b : ℝ, 0 < b ∧ ∀ x y : ∀ j, X j, projOthers i x = projOthers i y →
      u0 x - u0 y = b * (u i x - u i y) := by
    intro i
    have sign : ∀ x y : ∀ j, X j, projOthers i x = projOthers i y →
        (0 ≤ u0 x - u0 y ↔ 0 ≤ u i x - u i y) := by
      intro x y hxy
      have := cmp i 1 zero_le_one le_rfl x y x x hxy rfl
      simpa using this
    have ratio : ∀ x y x' y' : ∀ j, X j, projOthers i x = projOthers i y →
        projOthers i x' = projOthers i y' → 0 < u i x - u i y → 0 < u i x' - u i y' →
        (u0 x - u0 y) * (u i x' - u i y') = (u0 x' - u0 y') * (u i x - u i y) := by
      intro x y x' y' hxy hxy' hPpos hQpos
      set dP := u i x - u i y
      set dQ := u i x' - u i y'
      set eP := u0 x - u0 y
      set eQ := u0 x' - u0 y'
      have hs : 0 < dP + dQ := by linarith
      set p := dQ / (dP + dQ) with hpdef
      have hp1 : p * (dP + dQ) = dQ := by rw [hpdef]; field_simp
      have hp2 : (1 - p) * (dP + dQ) = dP := by rw [sub_mul, hp1]; ring
      have hp0 : 0 ≤ p := by positivity
      have hp1' : p ≤ 1 := by rw [hpdef, div_le_one hs]; linarith
      have heq : (1 - p) * dQ = p * dP := by
        apply mul_right_cancel₀ hs.ne'
        rw [mul_right_comm, hp2, mul_right_comm, hp1]; ring
      have A := (cmp i p hp0 hp1' x y x' y' hxy hxy').2 heq.le
      have B := (cmp i (1 - p) (by linarith) (by linarith) x' y' x y hxy' hxy).2
        (by rw [sub_sub_cancel]; exact heq.ge)
      rw [sub_sub_cancel] at B
      have e : (1 - p) * eQ = p * eP := le_antisymm A B
      have e' : (1 - p) * eQ * (dP + dQ) = p * eP * (dP + dQ) := by rw [e]
      have l1 : (1 - p) * eQ * (dP + dQ) = eQ * dP := by
        rw [mul_right_comm, hp2]; ring
      have l2 : p * eP * (dP + dQ) = eP * dQ := by
        rw [mul_right_comm, hp1]; ring
      rw [l1, l2] at e'
      linarith
    by_cases hex : ∃ x y : ∀ j, X j, projOthers i x = projOthers i y ∧ 0 < u i x - u i y
    · obtain ⟨xs, ys, hs, hpos⟩ := hex
      have hneg : ¬ (0 ≤ u i ys - u i xs) := by linarith
      have h0pos : 0 < u0 xs - u0 ys := by
        have := mt (sign ys xs hs.symm).1 hneg
        linarith
      refine ⟨(u0 xs - u0 ys) / (u i xs - u i ys), div_pos h0pos hpos, fun x y hxy => ?_⟩
      rw [div_mul_eq_mul_div, eq_div_iff hpos.ne']
      rcases lt_trichotomy (u i x - u i y) 0 with hlt | heq | hgt
      · have := ratio y x xs ys hxy.symm hs (by linarith) hpos
        linarith
      · have h1 := (sign x y hxy).2 heq.ge
        have h2 := (sign y x hxy.symm).2 (by linarith)
        rw [heq, mul_zero]
        have : u0 x - u0 y = 0 := by linarith
        rw [this, zero_mul]
      · have := ratio x y xs ys hxy hs hgt hpos
        linarith
    · push Not at hex
      refine ⟨1, one_pos, fun x y hxy => ?_⟩
      have h1 := hex x y hxy
      have h2 := hex y x hxy.symm
      have e1 := (sign x y hxy).2 (by linarith)
      have e2 := (sign y x hxy.symm).2 (by linarith)
      linarith
  -- telescoping
  choose b hb hab using prop
  let F : (∀ j, X j) → ℝ := fun x => u0 x - ∑ i, b i * uii i (x i)
  have hF : ∀ x i (s : X i), F (Function.update x i s) = F x := by
    intro x i s
    have e := hab i (Function.update x i s) x (projOthers_update x i s)
    rw [hdec i (Function.update x i s), hdec i x, projOthers_update] at e
    have hs := sum_update_sub (fun j (t : X j) => b j * uii j t) x i s
    simp only [Function.update_self] at e hs
    simp only [F]
    linarith
  let x0 : ∀ j, X j := fun j => Classical.choice inferInstance
  refine ⟨F x0, b, hb, fun x => ?_⟩
  have := const_of_update_invariant F hF x0 x
  simp only [F] at this
  linarith

/-- **Necessity**: an affine belief aggregation and a positive utility aggregation imply
restricted sovereignty. -/
theorem necessity {S : Type*} [MeasurableSpace S]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    [∀ i, Nontrivial (X i)]
    (r0 : ActPref S X) (u0 : (∀ j, X j) → ℝ) (π0 : Measure S) (h0 : IsSEU r0 u0 π0)
    (r : ι → ActPref S X) (u : ι → (∀ j, X j) → ℝ) (π : ι → Measure S)
    (hr : ∀ i, IsSEU (r i) (u i) (π i))
    (uii : ∀ i, X i → ℝ) (uio : ∀ i, Others X i → ℝ)
    (hdec : ∀ i, IsSubutilityDecomp (u i) i (uii i) (uio i))
    (hlin : IsPosLinComb u0 uii) (θ : ι → ℝ) (hθ1 : ∑ i, θ i = 1)
    (hθ : ∀ E : Set S, MeasurableSet E → (π0 E).toReal = ∑ i, θ i * (π i E).toReal) :
    RestrictedSovereign r0 r π := by
  classical
  haveI := h0.1
  haveI : ∀ i, IsProbabilityMeasure (π i) := fun i => (hr i).1
  obtain ⟨c, a, ha, hu0⟩ := hlin
  intro i f g hf hg hmarg
  have hmap : ∀ φ : S → ∀ j, X j, IsLotteryAct π φ → π0.map φ = (π i).map φ := by
    intro φ hφ
    ext Y hY
    rw [Measure.map_apply hφ.1 hY, Measure.map_apply hφ.1 hY]
    obtain ⟨hE, hag⟩ := hφ.2 Y hY
    have e := hθ _ hE
    have : ∑ j, θ j * (π j (φ ⁻¹' Y)).toReal = (π i (φ ⁻¹' Y)).toReal := by
      simp_rw [hag _ i]
      rw [← Finset.sum_mul, hθ1, one_mul]
    rw [this] at e
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 e
  obtain ⟨xs⟩ : Nonempty (X i) := inferInstance
  obtain ⟨M0, hM0⟩ := h0.2.2.2.1
  obtain ⟨Mi, hMi⟩ := (hr i).2.2.2.1
  let k : Others X i → ℝ := fun o => u0 (joinAt i xs o) - a i * u i (joinAt i xs o)
  have G : ∀ x y : ∀ j, X j, projOthers i x = projOthers i y →
      u0 x - a i * u i x = u0 y - a i * u i y := by
    intro x y hxy
    rw [hu0 x, hu0 y, hdec i x, hdec i y, hxy,
      Fintype.sum_eq_add_sum_subtype_ne (fun j => a j * uii j (x j)) i,
      Fintype.sum_eq_add_sum_subtype_ne (fun j => a j * uii j (y j)) i]
    have : ∀ j : {j // j ≠ i}, x j = y j := fun j => congrFun hxy j
    simp only [this]
    ring
  have hk : ∀ x, u0 x = a i * u i x + k (projOthers i x) := by
    intro x
    have := G x (joinAt i xs (projOthers i x)) (by rw [projOthers_joinAt])
    simp only [k]
    linarith
  have hkm : Measurable k :=
    (h0.2.2.1.comp (measurable_joinAt_right i xs)).sub
      (((hr i).2.2.1.comp (measurable_joinAt_right i xs)).const_mul (a i))
  have hkb : ∀ o, |k o| ≤ M0 + a i * Mi := by
    intro o
    simp only [k]
    have h1 := hM0 (joinAt i xs o)
    have h2 := hMi (joinAt i xs o)
    calc |u0 (joinAt i xs o) - a i * u i (joinAt i xs o)|
        ≤ |u0 (joinAt i xs o)| + |a i * u i (joinAt i xs o)| := abs_sub _ _
      _ = |u0 (joinAt i xs o)| + a i * |u i (joinAt i xs o)| := by
          rw [abs_mul, abs_of_pos (ha i)]
      _ ≤ M0 + a i * Mi := by nlinarith [ha i]
  have hint : ∀ φ : S → ∀ j, X j, IsLotteryAct π φ →
      ∫ s, u0 (φ s) ∂π0 = a i * ∫ s, u i (φ s) ∂(π i) +
        ∫ o, k o ∂(((π i).map φ).map (projOthers i)) := by
    intro φ hφ
    haveI : IsProbabilityMeasure ((π i).map φ) :=
      Measure.isProbabilityMeasure_map hφ.1.aemeasurable
    rw [← integral_map hφ.1.aemeasurable h0.2.2.1.aestronglyMeasurable, hmap φ hφ,
      ← integral_map hφ.1.aemeasurable (hr i).2.2.1.aestronglyMeasurable,
      integral_map (measurable_projOthers i).aemeasurable hkm.aestronglyMeasurable,
      ← integral_const_mul, ← integral_add]
    · exact integral_congr_ae (Filter.Eventually.of_forall fun x => hk x)
    · exact (bounded_integrable _ (hr i).2.2.1 hMi).const_mul (a i)
    · exact bounded_integrable _ (hkm.comp (measurable_projOthers i))
        (fun x => hkb (projOthers i x))
  rw [h0.2.2.2.2.2 f g hf.1 hg.1, (hr i).2.2.2.2.2 f g hf.1 hg.1, hint f hf, hint g hg, hmarg]
  constructor
  · intro h
    have := le_of_mul_le_mul_left (by linarith : a i * ∫ s, u i (g s) ∂(π i) ≤
      a i * ∫ s, u i (f s) ∂(π i)) (ha i)
    exact this
  · intro h
    have := mul_le_mul_of_nonneg_left h (ha i).le
    linarith

end MoriSovereignty.T4b

open MoriSovereignty.T4b

theorem solution {S : Type*} [MeasurableSpace S]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    [∀ i, Nontrivial (X i)]
    (r0 : ActPref S X) (u0 : (∀ j, X j) → ℝ) (π0 : Measure S) (h0 : IsSEU r0 u0 π0)
    (r : ι → ActPref S X) (u : ι → (∀ j, X j) → ℝ) (π : ι → Measure S)
    (hr : ∀ i, IsSEU (r i) (u i) (π i))
    (hMI : ∀ i, MutualIndepActs (r i) (π i) i) (hMSI : MinimalSelfInterest r)
    (uii : ∀ i, X i → ℝ) (uio : ∀ i, Others X i → ℝ)
    (hdec : ∀ i, IsSubutilityDecomp (u i) i (uii i) (uio i)) :
    RestrictedSovereign r0 r π ↔
      (IsPosLinComb u0 uii ∧
        ∃ θ : ι → ℝ, ∑ i, θ i = 1 ∧
          ∀ E : Set S, MeasurableSet E → (π0 E).toReal = ∑ i, θ i * (π i E).toReal) := by
  classical
  haveI := h0.1
  haveI : ∀ i, IsProbabilityMeasure (π i) := fun i => (hr i).1
  constructor
  · intro hRS
    refine ⟨utility r0 u0 π0 h0 r u π hr uii uio hdec hRS,
      beliefs π0 π h0.2.1 (fun i => (hr i).2.1) fun z z0 z0' hz hz' => ?_⟩
    have hzZ : z ∈ rangeZ π := by
      obtain ⟨E, hE, -, h2⟩ := hz
      exact ⟨E, hE, h2⟩
    exact (claim_3_thm_4_unique_social_coordinate r0 u0 π0 h0 r u π hr hMI hMSI hRS z
      hzZ).unique hz hz'
  · rintro ⟨hlin, θ, hθ1, hθ⟩
    exact necessity r0 u0 π0 h0 r u π hr uii uio hdec hlin θ hθ1 hθ
