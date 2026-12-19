-- Prove2me | solution 1 for ChoresWMMS.fractional_assignment_duality
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T22:26:39.399253+00:00
-- url     : https://prove2.me/submissions/679c446e-e8aa-407c-b3fe-e997401d4cdf

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

set_option linter.unusedSectionVars false

noncomputable section

namespace ChoresWMMS.Frac

open Finset

variable {N M : Type} [Fintype N] [Nonempty N] [DecidableEq N] [Fintype M] [DecidableEq M]

/-- The load vector of an integral assignment. -/
def load (c : N → M → ℝ) (A : M → N) : N → ℝ := fun i => ∑ h, if A h = i then c i h else 0

/-- **Fractional assignment from the dual inequality** (LP duality via Hahn–Banach). -/
theorem frac_exists (w : N → ℝ) (c : N → M → ℝ) (elig : N → M → Prop)
    [∀ i h, Decidable (elig i h)] (hel : ∀ h, ∃ i, elig i h) (β : ℝ)
    (hdual : ∀ lam : N → ℝ, (∀ i, 0 ≤ lam i) → ∀ p : M → ℝ, (∀ h, 0 ≤ p h) →
      (∀ i h, elig i h → p h ≤ lam i * c i h) → ∑ h, p h ≤ β * ∑ i, lam i * w i)
    (hc : ∀ i h, 0 ≤ c i h) :
    ∃ x : N → M → ℝ, (∀ i h, 0 ≤ x i h) ∧ (∀ i h, ¬ elig i h → x i h = 0) ∧
      (∀ h, ∑ i, x i h = 1) ∧ ∀ i, ∑ h, c i h * x i h ≤ β * w i := by
  classical
  let EA := {A : M → N // ∀ h, elig (A h) h}
  let ld : EA → (N → ℝ) := fun A => load c A.1
  let Φ := Fintype.linearCombination ℝ ld
  let L : Set (N → ℝ) := Φ '' stdSimplex ℝ EA
  let D : Set (N → ℝ) := {y | ∀ i, y i ≤ β * w i}
  by_cases hLD : (L ∩ D).Nonempty
  · obtain ⟨y, ⟨θ, hθ, rfl⟩, hyD⟩ := hLD
    refine ⟨fun i h => ∑ A : EA, θ A * (if A.1 h = i then 1 else 0), ?_, ?_, ?_, ?_⟩
    · intro i h
      exact sum_nonneg (fun A _ => mul_nonneg (hθ.1 A) (by split_ifs <;> norm_num))
    · intro i h hne
      apply sum_eq_zero
      intro A _
      have : A.1 h ≠ i := fun he => hne (he ▸ A.2 h)
      simp [this]
    · intro h
      rw [sum_comm]
      simp only [mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, if_true]
      exact hθ.2
    · intro i
      have hy := hyD i
      simp only [Φ, Fintype.linearCombination_apply, ld] at hy
      rw [Finset.sum_apply] at hy
      simp only [Pi.smul_apply, smul_eq_mul] at hy
      calc ∑ h, c i h * ∑ A : EA, θ A * (if A.1 h = i then 1 else 0)
          = ∑ A : EA, θ A * ∑ h, (if A.1 h = i then c i h else 0) := by
            simp only [mul_sum]
            rw [sum_comm]
            apply sum_congr rfl; intro A _; apply sum_congr rfl; intro h _
            split_ifs <;> ring
        _ ≤ β * w i := hy
  · exfalso
    have hdisj : Disjoint L D := Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hLD)
    have hLconv : Convex ℝ L := (convex_stdSimplex ℝ EA).linear_image Φ
    have hLcomp : IsCompact L := (isCompact_stdSimplex ℝ EA).image (LinearMap.continuous_on_pi Φ)
    have hDconv : Convex ℝ D := by
      intro y hy z hz a b ha hb hab i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc a * y i + b * z i ≤ a * (β * w i) + b * (β * w i) :=
            add_le_add (mul_le_mul_of_nonneg_left (hy i) ha) (mul_le_mul_of_nonneg_left (hz i) hb)
        _ = β * w i := by rw [← add_mul, hab, one_mul]
    have hDclosed : IsClosed D := by
      have : D = ⋂ i, {y : N → ℝ | y i ≤ β * w i} := by ext y; simp [D]
      rw [this]
      exact isClosed_iInter (fun i => isClosed_le (continuous_apply i) continuous_const)
    obtain ⟨f, u, v, hfL, huv, hfD⟩ := geometric_hahn_banach_compact_closed hLconv hLcomp hDconv
      hDclosed hdisj
    set μ : N → ℝ := fun i => f (Pi.single i 1)
    have hf : ∀ y : N → ℝ, f y = ∑ i, y i * μ i := by
      intro y
      conv_lhs => rw [show y = ∑ i, y i • (Pi.single i (1 : ℝ) : N → ℝ) by
        ext j; simp [Finset.sum_apply, Pi.single_apply]]
      rw [map_sum]
      simp [μ]
    have hbw : (fun i => β * w i) ∈ D := fun i => le_refl _
    have hμ : ∀ i, μ i ≤ 0 := by
      intro i
      by_contra hpos
      push Not at hpos
      set s := (f (fun i => β * w i) - v) / μ i + 1
      have hs : 0 ≤ s := by
        have := hfD _ hbw
        have : 0 ≤ (f (fun i => β * w i) - v) / μ i := div_nonneg (by linarith) hpos.le
        linarith
      have hmem : (fun j => β * w j - s * (if j = i then 1 else 0)) ∈ D := by
        intro j; simp only; split_ifs <;> try nlinarith
      have h1 := hfD _ hmem
      rw [hf] at h1
      have h2 : ∑ j, (β * w j - s * (if j = i then 1 else 0)) * μ j =
          f (fun i => β * w i) - s * μ i := by
        rw [hf]
        simp only [sub_mul, sum_sub_distrib, mul_assoc]
        congr 1
        simp [mul_ite]
      rw [h2] at h1
      have : s * μ i = f (fun i => β * w i) - v + μ i := by
        simp only [s]; field_simp
      linarith
    set lam : N → ℝ := fun i => - μ i
    have hlam : ∀ i, 0 ≤ lam i := fun i => by simp only [lam]; linarith [hμ i]
    -- the cheapest eligible agent for every item
    have hsel : ∀ h, ∃ i, elig i h ∧ ∀ i', elig i' h → lam i * c i h ≤ lam i' * c i' h := by
      intro h
      obtain ⟨i0, hi0⟩ := hel h
      set S := univ.filter (fun i => elig i h)
      have hS : S.Nonempty := ⟨i0, by simp [S, hi0]⟩
      obtain ⟨i, hiS, hi⟩ := Finset.exists_mem_eq_inf' hS (fun i => lam i * c i h)
      refine ⟨i, (mem_filter.mp hiS).2, fun i' hi' => ?_⟩
      rw [← hi]
      exact Finset.inf'_le _ (by simp [S, hi'])
    choose Astar hAel hAmin using hsel
    let A0 : EA := ⟨Astar, hAel⟩
    set p : M → ℝ := fun h => lam (Astar h) * c (Astar h) h
    have hp : ∀ h, 0 ≤ p h := fun h => mul_nonneg (hlam _) (hc _ _)
    have hP := hdual lam hlam p hp (fun i h hi => hAmin h i hi)
    have hmemL : ld A0 ∈ L := ⟨Pi.single A0 1, ⟨fun A => by
        simp only [Pi.single_apply]; split_ifs <;> norm_num, by simp⟩, by simp [Φ]⟩
    have h1 := hfL _ hmemL
    have h2 := hfD _ hbw
    rw [hf] at h1 h2
    have e1 : ∑ i, ld A0 i * μ i = - ∑ h, p h := by
      simp only [ld, load, A0, sum_mul, p, lam]
      rw [sum_comm]
      rw [← sum_neg_distrib]
      apply sum_congr rfl
      intro h _
      rw [Finset.sum_eq_single (Astar h)]
      · simp; ring
      · intro i _ hi; simp [Ne.symm hi]
      · simp
    have e2 : ∑ i, β * w i * μ i = - (β * ∑ i, lam i * w i) := by
      simp only [lam, mul_sum, ← sum_neg_distrib]
      apply sum_congr rfl; intro i _; ring
    rw [e1] at h1
    rw [e2] at h2
    linarith

end ChoresWMMS.Frac

open ChoresWMMS

theorem solution {N M : Type} [Fintype N] [Nonempty N] [DecidableEq N] [Fintype M] [DecidableEq M]
    (w : N → ℝ) (c : N → M → ℝ) (elig : N → M → Prop)
    [∀ i h, Decidable (elig i h)] (hel : ∀ h, ∃ i, elig i h) (β : ℝ)
    (hdual : ∀ lam : N → ℝ, (∀ i, 0 ≤ lam i) → ∀ p : M → ℝ, (∀ h, 0 ≤ p h) →
      (∀ i h, elig i h → p h ≤ lam i * c i h) → ∑ h, p h ≤ β * ∑ i, lam i * w i)
    (hc : ∀ i h, 0 ≤ c i h) :
    ∃ x : N → M → ℝ, (∀ i h, 0 ≤ x i h) ∧ (∀ i h, ¬ elig i h → x i h = 0) ∧
      (∀ h, ∑ i, x i h = 1) ∧ ∀ i, ∑ h, c i h * x i h ≤ β * w i :=
  Frac.frac_exists w c elig hel β hdual hc
