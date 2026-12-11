-- Prove2me | solution 1 for ArcFlowBPP.gg_exact_to_af
-- status  : ACCEPTED   (prove)
-- author  : @entmoot
-- created : 2026-12-10T23:29:38.736882+00:00
-- url     : https://prove2.me/submissions/49db5fe6-0142-448b-9034-0ec68c824f93

import Mathlib
import Definitions.hex_9f.hex_53.Def_ArcFlowBPP_LabelledGraph
import Definitions.hex_ea.hex_c0.Def_ArcFlowBPP_IsWalk
import Definitions.hex_98.hex_9f.Def_ArcFlowBPP_pattern
import Definitions.hex_21.hex_da.Def_ArcFlowBPP_pathPatterns
import Definitions.hex_c4.hex_22.Def_ArcFlowBPP_FlowConservation
import Definitions.hex_a5.hex_47.Def_ArcFlowBPP_labelFlow
import Definitions.hex_c6.hex_42.Def_ArcFlowBPP_ArcFlowFeasible
import Definitions.hex_60.hex_0d.Def_ArcFlowBPP_coverage
import Definitions.hex_ad.hex_99.Def_ArcFlowBPP_numRolls

open ArcFlowBPP

theorem afd_count_cons_sum {A : Type*} [Fintype A] [DecidableEq A] {R : Type*} [CommRing R]
    (a : A) (π : List A) (P : A → Prop) [DecidablePred P] :
    ∑ b ∈ Finset.univ.filter P, ((a :: π).count b : R) =
      ∑ b ∈ Finset.univ.filter P, (π.count b : R) + if P a then 1 else 0 := by
  have key : ∀ b, ((a :: π).count b : R) = (π.count b : R) + if b = a then 1 else 0 := by
    intro b
    by_cases hb : b = a
    · subst hb; simp [List.count_cons]
    · simp [hb, Ne.symm hb]
  simp only [key, Finset.sum_add_distrib]
  congr 1
  by_cases hP : P a
  · rw [if_pos hP, Finset.sum_eq_single a]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, hP⟩) h
  · rw [if_neg hP]
    apply Finset.sum_eq_zero
    intro b hb
    have hbP := (Finset.mem_filter.1 hb).2
    have hne : b ≠ a := fun h => hP (h ▸ hbP)
    simp [hne]

theorem afd_walk_flow {m : ℕ} {V A : Type*} [Fintype A] [DecidableEq A] [DecidableEq V]
    {R : Type*} [CommRing R] (G : LabelledGraph m V A) :
    ∀ (π : List A) (x y : V), IsWalk G x π y → ∀ k : V,
      (∑ a ∈ Finset.univ.filter (fun a => G.head a = k), (π.count a : R)) +
          (if k = x then 1 else 0) =
        (∑ a ∈ Finset.univ.filter (fun a => G.tail a = k), (π.count a : R)) +
          (if k = y then 1 else 0)
  | [], x, y, h, k => by
    have hxy : x = y := h
    subst hxy
    simp
  | a :: π, x, y, h, k => by
    have hw : G.tail a = x ∧ IsWalk G (G.head a) π y := h
    have ih := afd_walk_flow (R := R) G π (G.head a) y hw.2 k
    rw [afd_count_cons_sum (R := R) a π (fun b => G.head b = k),
      afd_count_cons_sum (R := R) a π (fun b => G.tail b = k)]
    rw [← hw.1]
    have e1 : (if G.head a = k then (1 : R) else 0) = if k = G.head a then 1 else 0 := by
      by_cases h' : G.head a = k
      · rw [if_pos h', if_pos h'.symm]
      · rw [if_neg h', if_neg (fun e => h' e.symm)]
    have e2 : (if G.tail a = k then (1 : R) else 0) = if k = G.tail a then 1 else 0 := by
      by_cases h' : G.tail a = k
      · rw [if_pos h', if_pos h'.symm]
      · rw [if_neg h', if_neg (fun e => h' e.symm)]
    rw [e1, e2]
    linear_combination ih


theorem afd3_label_count {m : ℕ} {V A : Type*} [Fintype A] [DecidableEq A] [DecidableEq V]
    {R : Type*} [CommRing R] (G : LabelledGraph m V A) (i : Fin m) :
    ∀ π : List A, labelFlow G (fun a => (π.count a : R)) i = (pattern G π i : R)
  | [] => by simp [labelFlow, pattern]
  | a :: π => by
    have h1 := afd_count_cons_sum (R := R) a π (fun b => G.label b = some i)
    have h2 : pattern G (a :: π) i = pattern G π i + if G.label a = some i then 1 else 0 := by
      simp [pattern, List.countP_cons]
    have ih := afd3_label_count (R := R) G i π
    unfold labelFlow at ih ⊢
    rw [h1, h2]
    rw [ih]
    push_cast
    rfl

theorem afd3_walk_fc {m : ℕ} {V A : Type*} [Fintype A] [DecidableEq A] [DecidableEq V]
    {R : Type*} [CommRing R] (G : LabelledGraph m V A) (π : List A)
    (hπ : IsWalk G G.s π G.t) : FlowConservation G (fun a => (π.count a : R)) 1 := by
  unfold FlowConservation
  intro k
  exact afd_walk_flow (R := R) G π G.s G.t hπ k

theorem afd3_fc_add {m : ℕ} {V A : Type*} [Fintype A] [DecidableEq V] {R : Type*} [CommRing R]
    (G : LabelledGraph m V A) (f g : A → R) (z w : R) (hf : FlowConservation G f z)
    (hg : FlowConservation G g w) : FlowConservation G (fun a => f a + g a) (z + w) := by
  unfold FlowConservation at *
  intro k
  have h1 := hf k
  have h2 := hg k
  simp only [Finset.sum_add_distrib]
  split_ifs at h1 h2 ⊢ <;> linear_combination h1 + h2

theorem afd3_fc_scale {m : ℕ} {V A : Type*} [Fintype A] [DecidableEq V] {R : Type*} [CommRing R]
    (G : LabelledGraph m V A) (g : A → R) (c w : R) (hg : FlowConservation G g w) :
    FlowConservation G (fun a => c * g a) (c * w) := by
  unfold FlowConservation at *
  intro k
  have h := hg k
  simp only [← Finset.mul_sum]
  split_ifs at h ⊢ <;> linear_combination c * h

theorem afd3_numRolls_add {m : ℕ} {R : Type*} [AddCommMonoid R] (p : Fin m → ℕ) (c : R)
    (x : (Fin m → ℕ) →₀ R) : numRolls (Finsupp.single p c + x) = c + numRolls x := by
  unfold numRolls
  rw [Finsupp.sum_add_index']
  · rw [Finsupp.sum_single_index rfl]
  · intro _; rfl
  · intro _ _ _; rfl

theorem afd3_coverage_add {m : ℕ} {R : Type*} [Semiring R] (p : Fin m → ℕ) (c : R)
    (x : (Fin m → ℕ) →₀ R) (i : Fin m) :
    coverage (Finsupp.single p c + x) i = (p i : R) * c + coverage x i := by
  unfold coverage
  rw [Finsupp.sum_add_index']
  · rw [Finsupp.sum_single_index (mul_zero _)]
  · intro _; exact mul_zero _
  · intro _ _ _; exact mul_add _ _ _

theorem afd3_induct {m : ℕ} {V A : Type*} [Fintype A] [DecidableEq A] [DecidableEq V]
    {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (G : LabelledGraph m V A) (x : (Fin m → ℕ) →₀ R) :
    (∀ p, 0 ≤ x p) → ↑x.support ⊆ pathPatterns G →
      ∃ f : A → R, (∀ a, 0 ≤ f a) ∧ FlowConservation G f (numRolls x) ∧
        ∀ i, labelFlow G f i = coverage x i := by
  induction x using Finsupp.induction with
  | zero =>
    intro _ _
    refine ⟨fun _ => 0, fun _ => le_rfl, ?_, fun i => ?_⟩
    · unfold FlowConservation
      simp [numRolls]
    · simp [labelFlow, coverage]
  | single_add p c x hp hc ih =>
    intro hnn hsub
    have hxp : x p = 0 := Finsupp.notMem_support_iff.1 hp
    have hc0 : 0 ≤ c := by
      have := hnn p
      simpa [hxp] using this
    have hx_nn : ∀ q, 0 ≤ x q := by
      intro q
      by_cases hq : q = p
      · rw [hq, hxp]
      · have := hnn q
        simpa [Finsupp.single_apply, Ne.symm hq] using this
    have hsub' : ↑x.support ⊆ pathPatterns G := by
      intro q hq
      have hq' : q ∈ x.support := Finset.mem_coe.1 hq
      have hqp : q ≠ p := fun e => hp (e ▸ hq')
      apply hsub
      rw [Finset.mem_coe, Finsupp.mem_support_iff]
      simpa [Finsupp.single_apply, Ne.symm hqp] using Finsupp.mem_support_iff.1 hq'
    have hpmem : p ∈ pathPatterns G := by
      apply hsub
      rw [Finset.mem_coe, Finsupp.mem_support_iff]
      simp [hxp, hc]
    obtain ⟨π, hπ, hpat⟩ := hpmem
    obtain ⟨f, hf_nn, hf_fc, hf_lf⟩ := ih hx_nn hsub'
    refine ⟨fun a => f a + c * (π.count a : R), ?_, ?_, ?_⟩
    · intro a
      exact add_nonneg (hf_nn a) (mul_nonneg hc0 (Nat.cast_nonneg _))
    · have h1 := afd3_fc_add G f (fun a => c * (π.count a : R)) (numRolls x) (c * 1)
        hf_fc (afd3_fc_scale G _ c 1 (afd3_walk_fc G π hπ))
      rw [afd3_numRolls_add, show c + numRolls x = numRolls x + c * 1 by ring]
      exact h1
    · intro i
      rw [afd3_coverage_add]
      have hl := hf_lf i
      have hc' := afd3_label_count (R := R) G i π
      rw [hpat] at hc'
      unfold labelFlow at hl hc' ⊢
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hl, hc']
      ring

theorem afd3_cast_cov {m : ℕ} (x : (Fin m → ℕ) →₀ ℕ) (i : Fin m) :
    coverage (x.mapRange (fun n : ℕ => (n : ℤ)) (by simp)) i = ((coverage x i : ℕ) : ℤ) := by
  unfold coverage
  rw [Finsupp.sum_mapRange_index]
  · simp [Finsupp.sum, Nat.cast_sum]
  · intro _; simp

theorem afd3_cast_numRolls {m : ℕ} (x : (Fin m → ℕ) →₀ ℕ) :
    numRolls (x.mapRange (fun n : ℕ => (n : ℤ)) (by simp)) = ((numRolls x : ℕ) : ℤ) := by
  unfold numRolls
  rw [Finsupp.sum_mapRange_index]
  · simp [Finsupp.sum, Nat.cast_sum]
  · intro _; simp

theorem solution {m : ℕ} {V A : Type*} [Fintype A] [DecidableEq V]
    (G : LabelledGraph m V A) (b : Fin m → ℕ) (J : Finset (Fin m)) :
    (∀ x : (Fin m → ℕ) →₀ ℕ, ↑x.support ⊆ pathPatterns G → (∀ i, coverage x i = b i) →
      ∃ f : A → ℕ, ArcFlowFeasible ℕ G b J f (numRolls x)) ∧
    (∀ x : (Fin m → ℕ) →₀ ℝ, ↑x.support ⊆ pathPatterns G → (∀ p, 0 ≤ x p) →
      (∀ i, coverage x i = (b i : ℝ)) →
      ∃ f : A → ℝ, ArcFlowFeasible ℝ G b J f (numRolls x)) := by
  classical
  constructor
  · intro x hsup hcov
    have hsupZ : ↑(x.mapRange (fun n : ℕ => (n : ℤ)) (by simp)).support ⊆ pathPatterns G :=
      fun q hq => hsup (Finset.mem_coe.2 (Finsupp.support_mapRange (Finset.mem_coe.1 hq)))
    obtain ⟨f, hf_nn, hfc, hlf⟩ :=
      afd3_induct G _ (fun p => by simp) hsupZ
    rw [afd3_cast_numRolls] at hfc
    have hlfi : ∀ i, labelFlow G f i = ((b i : ℕ) : ℤ) := fun i =>
      (hlf i).trans ((afd3_cast_cov x i).trans (congrArg (fun n : ℕ => (n : ℤ)) (hcov i)))
    have hg : ∀ a, ((f a).toNat : ℤ) = f a := fun a => Int.toNat_of_nonneg (hf_nn a)
    have hkey : ∀ i, ((labelFlow G (fun a => (f a).toNat) i : ℕ) : ℤ) = labelFlow G f i := by
      intro i
      unfold labelFlow
      rw [Nat.cast_sum]
      exact Finset.sum_congr rfl fun a _ => hg a
    have hLg : ∀ i, labelFlow G (fun a => (f a).toNat) i = b i := by
      intro i
      apply Nat.cast_injective (R := ℤ)
      rw [hkey i, hlfi i]
    have hcons : FlowConservation G (fun a => (f a).toNat) (numRolls x) := by
      unfold FlowConservation at hfc ⊢
      intro k
      apply Nat.cast_injective (R := ℤ)
      have h := hfc k
      push_cast
      simp only [hg]
      exact h
    refine ⟨fun a => (f a).toNat, ?_⟩
    unfold ArcFlowFeasible
    refine ⟨hcons, ?_, ?_, ?_, fun _ => Nat.zero_le _⟩
    · intro i _
      exact (hLg i).ge
    · intro i _
      exact hLg i
    · intro a i hai
      have hle : (f a).toNat ≤ labelFlow G (fun a => (f a).toNat) i := by
        unfold labelFlow
        exact Finset.single_le_sum (f := fun c => (f c).toNat) (fun c _ => Nat.zero_le _)
          (Finset.mem_filter.2 ⟨Finset.mem_univ a, hai⟩)
      rw [hLg i] at hle
      exact hle
  · intro x hsup hnn hcov
    obtain ⟨f, hf_nn, hfc, hlf⟩ := afd3_induct G x hnn hsup
    refine ⟨f, ?_⟩
    unfold ArcFlowFeasible
    refine ⟨hfc, ?_, ?_, ?_, hf_nn⟩
    · intro i _
      rw [hlf i, hcov i]
    · intro i _
      rw [hlf i, hcov i]
    · intro a i hai
      have hle : f a ≤ labelFlow G f i := by
        unfold labelFlow
        exact Finset.single_le_sum (fun c _ => hf_nn c)
          (Finset.mem_filter.2 ⟨Finset.mem_univ _, hai⟩)
      rw [hlf i, hcov i] at hle
      exact hle
