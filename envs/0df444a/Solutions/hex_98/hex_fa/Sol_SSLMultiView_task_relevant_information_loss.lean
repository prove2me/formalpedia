-- Prove2me | solution 1 for SSLMultiView.task_relevant_information_loss
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T18:57:51.660133+00:00
-- url     : https://prove2.me/submissions/6fa6ac6a-dd05-428f-b42b-6e5883b0e233

import Mathlib
import Definitions.hex_a9.hex_ee.Def_SSLMultiView_Basic

open Real

namespace SSLMultiView

theorem _root_.solution {X S T Zs : Type*} [Fintype X] [DecidableEq X] [Fintype S] [DecidableEq S]
    [Fintype T] [DecidableEq T] [Fintype Zs] [DecidableEq Zs]
    (P : X × S × T → ℝ) (hP : IsPMF P)
    (hZ : ∃ e : X → Zs, Function.Injective e) (ε : ℝ) (hε : MultiViewAssumption P ε)
    (Fsup Fsupmin Fssl Fsslmin : X → Zs) (hsup : IsSupRep P Fsup) (hsupmin : IsSupMinRep P Fsupmin)
    (hssl : IsSslRep P Fssl) (hsslmin : IsSslMinRep P Fsslmin) :
    mutualInfo P inputX taskT = mutualInfo P (rep Fsup) taskT ∧
      mutualInfo P (rep Fsup) taskT = mutualInfo P (rep Fsupmin) taskT ∧
      mutualInfo P (rep Fssl) taskT ≤ mutualInfo P (rep Fsupmin) taskT ∧
      mutualInfo P (rep Fsslmin) taskT ≤ mutualInfo P (rep Fssl) taskT ∧
      mutualInfo P inputX taskT - ε ≤ mutualInfo P (rep Fsslmin) taskT := by
  classical
  have law_comp_injX (P : (X × S × T) → ℝ) (f : (X × S × T) → (X)) (φ : (X) → (Zs)) (hφ : Function.Injective φ) (a : (X)) :
      law P (fun ω => φ (f ω)) (φ a) = law P f a := by
    unfold law
    congr 1
    ext ω
    simp [hφ.eq_iff]
  have law_comp_notinX (P : (X × S × T) → ℝ) (f : (X × S × T) → (X)) (φ : (X) → (Zs)) (b : (Zs)) (hb : ∀ a, φ a ≠ b) :
      law P (fun ω => φ (f ω)) b = 0 := by
    unfold law
    rw [Finset.sum_eq_zero]
    intro ω hω
    simp only [Finset.mem_filter] at hω
    exact absurd hω.2 (hb _)
  have entX (P : (X × S × T) → ℝ) (f : (X × S × T) → (X)) (φ : (X) → (Zs)) (hφ : Function.Injective φ) :
      entropy P (fun ω => φ (f ω)) = entropy P f := by
    unfold entropy
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image φ))]
    · rw [Finset.sum_image (fun x _ y _ h => hφ h)]
      exact Finset.sum_congr rfl (fun a _ => by rw [law_comp_injX P f φ hφ a])
    · intro b _ hb
      have : ∀ a, φ a ≠ b := fun a ha => hb (Finset.mem_image.2 ⟨a, Finset.mem_univ _, ha⟩)
      rw [law_comp_notinX P f φ b this]; simp
  have law_comp_injJT (P : (X × S × T) → ℝ) (f : (X × S × T) → (X × T)) (φ : (X × T) → (Zs × T)) (hφ : Function.Injective φ) (a : (X × T)) :
      law P (fun ω => φ (f ω)) (φ a) = law P f a := by
    unfold law
    congr 1
    ext ω
    simp [hφ.eq_iff]
  have law_comp_notinJT (P : (X × S × T) → ℝ) (f : (X × S × T) → (X × T)) (φ : (X × T) → (Zs × T)) (b : (Zs × T)) (hb : ∀ a, φ a ≠ b) :
      law P (fun ω => φ (f ω)) b = 0 := by
    unfold law
    rw [Finset.sum_eq_zero]
    intro ω hω
    simp only [Finset.mem_filter] at hω
    exact absurd hω.2 (hb _)
  have entJT (P : (X × S × T) → ℝ) (f : (X × S × T) → (X × T)) (φ : (X × T) → (Zs × T)) (hφ : Function.Injective φ) :
      entropy P (fun ω => φ (f ω)) = entropy P f := by
    unfold entropy
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image φ))]
    · rw [Finset.sum_image (fun x _ y _ h => hφ h)]
      exact Finset.sum_congr rfl (fun a _ => by rw [law_comp_injJT P f φ hφ a])
    · intro b _ hb
      have : ∀ a, φ a ≠ b := fun a ha => hb (Finset.mem_image.2 ⟨a, Finset.mem_univ _, ha⟩)
      rw [law_comp_notinJT P f φ b this]; simp
  have injT (P : (X × S × T) → ℝ) (f : (X × S × T) → (X)) (e : (X) → (Zs)) (he : Function.Injective e)
      (g : (X × S × T) → (T)) : mutualInfo P (fun ω => e (f ω)) g = mutualInfo P f g := by
    unfold mutualInfo
    rw [entX P f e he, entJT P (fun ω => (f ω, g ω))
      (fun p : (X) × (T) => (e p.1, p.2)) (fun p q h => by
        simp only [Prod.mk.injEq] at h; exact Prod.ext (he h.1) h.2)]
  have law_comp_injJS (P : (X × S × T) → ℝ) (f : (X × S × T) → (X × S)) (φ : (X × S) → (Zs × S)) (hφ : Function.Injective φ) (a : (X × S)) :
      law P (fun ω => φ (f ω)) (φ a) = law P f a := by
    unfold law
    congr 1
    ext ω
    simp [hφ.eq_iff]
  have law_comp_notinJS (P : (X × S × T) → ℝ) (f : (X × S × T) → (X × S)) (φ : (X × S) → (Zs × S)) (b : (Zs × S)) (hb : ∀ a, φ a ≠ b) :
      law P (fun ω => φ (f ω)) b = 0 := by
    unfold law
    rw [Finset.sum_eq_zero]
    intro ω hω
    simp only [Finset.mem_filter] at hω
    exact absurd hω.2 (hb _)
  have entJS (P : (X × S × T) → ℝ) (f : (X × S × T) → (X × S)) (φ : (X × S) → (Zs × S)) (hφ : Function.Injective φ) :
      entropy P (fun ω => φ (f ω)) = entropy P f := by
    unfold entropy
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image φ))]
    · rw [Finset.sum_image (fun x _ y _ h => hφ h)]
      exact Finset.sum_congr rfl (fun a _ => by rw [law_comp_injJS P f φ hφ a])
    · intro b _ hb
      have : ∀ a, φ a ≠ b := fun a ha => hb (Finset.mem_image.2 ⟨a, Finset.mem_univ _, ha⟩)
      rw [law_comp_notinJS P f φ b this]; simp
  have injS (P : (X × S × T) → ℝ) (f : (X × S × T) → (X)) (e : (X) → (Zs)) (he : Function.Injective e)
      (g : (X × S × T) → (S)) : mutualInfo P (fun ω => e (f ω)) g = mutualInfo P f g := by
    unfold mutualInfo
    rw [entX P f e he, entJS P (fun ω => (f ω, g ω))
      (fun p : (X) × (S) => (e p.1, p.2)) (fun p q h => by
        simp only [Prod.mk.injEq] at h; exact Prod.ext (he h.1) h.2)]
  have law_geA0 (P : (X × S × T) → ℝ) (hP : ∀ ω, 0 ≤ P ω)
      (f : (X × S × T) → (X × Zs)) (ω : (X × S × T)) : P ω ≤ law P f (f ω) := by
    unfold law
    exact Finset.single_le_sum (f := P) (fun ω _ => hP ω) (by simp)
  have law_nnA0 (P : (X × S × T) → ℝ) (hP : ∀ ω, 0 ≤ P ω)
      (f : (X × S × T) → (X × Zs)) (a : (X × Zs)) : 0 ≤ law P f a := by
    unfold law; exact Finset.sum_nonneg (fun ω _ => hP ω)
  have sum_lawA0 (P : (X × S × T) → ℝ) (f : (X × S × T) → (X × Zs)) (φ : (X × Zs) → ℝ) :
      ∑ a, law P f a * φ a = ∑ ω, P ω * φ (f ω) := by
    unfold law
    simp_rw [Finset.sum_mul]
    rw [← Finset.sum_fiberwise Finset.univ f (fun ω => P ω * φ (f ω))]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun ω hω => ?_))
    simp only [Finset.mem_filter] at hω
    rw [hω.2]
  have eeA0 (P : (X × S × T) → ℝ) (f : (X × S × T) → (X × Zs)) :
      entropy P f = -∑ ω, P ω * Real.log (law P f (f ω)) := by
    unfold entropy
    have := sum_lawA0 P f (fun a => Real.log (law P f a))
    rw [← this, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Real.negMulLog]; ring
  have law_geA1 (P : (X × S × T) → ℝ) (hP : ∀ ω, 0 ≤ P ω)
      (f : (X × S × T) → (T × Zs)) (ω : (X × S × T)) : P ω ≤ law P f (f ω) := by
    unfold law
    exact Finset.single_le_sum (f := P) (fun ω _ => hP ω) (by simp)
  have law_nnA1 (P : (X × S × T) → ℝ) (hP : ∀ ω, 0 ≤ P ω)
      (f : (X × S × T) → (T × Zs)) (a : (T × Zs)) : 0 ≤ law P f a := by
    unfold law; exact Finset.sum_nonneg (fun ω _ => hP ω)
  have sum_lawA1 (P : (X × S × T) → ℝ) (f : (X × S × T) → (T × Zs)) (φ : (T × Zs) → ℝ) :
      ∑ a, law P f a * φ a = ∑ ω, P ω * φ (f ω) := by
    unfold law
    simp_rw [Finset.sum_mul]
    rw [← Finset.sum_fiberwise Finset.univ f (fun ω => P ω * φ (f ω))]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun ω hω => ?_))
    simp only [Finset.mem_filter] at hω
    rw [hω.2]
  have eeA1 (P : (X × S × T) → ℝ) (f : (X × S × T) → (T × Zs)) :
      entropy P f = -∑ ω, P ω * Real.log (law P f (f ω)) := by
    unfold entropy
    have := sum_lawA1 P f (fun a => Real.log (law P f a))
    rw [← this, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Real.negMulLog]; ring
  have law_geA2 (P : (X × S × T) → ℝ) (hP : ∀ ω, 0 ≤ P ω)
      (f : (X × S × T) → (Zs)) (ω : (X × S × T)) : P ω ≤ law P f (f ω) := by
    unfold law
    exact Finset.single_le_sum (f := P) (fun ω _ => hP ω) (by simp)
  have law_nnA2 (P : (X × S × T) → ℝ) (hP : ∀ ω, 0 ≤ P ω)
      (f : (X × S × T) → (Zs)) (a : (Zs)) : 0 ≤ law P f a := by
    unfold law; exact Finset.sum_nonneg (fun ω _ => hP ω)
  have sum_lawA2 (P : (X × S × T) → ℝ) (f : (X × S × T) → (Zs)) (φ : (Zs) → ℝ) :
      ∑ a, law P f a * φ a = ∑ ω, P ω * φ (f ω) := by
    unfold law
    simp_rw [Finset.sum_mul]
    rw [← Finset.sum_fiberwise Finset.univ f (fun ω => P ω * φ (f ω))]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun ω hω => ?_))
    simp only [Finset.mem_filter] at hω
    rw [hω.2]
  have eeA2 (P : (X × S × T) → ℝ) (f : (X × S × T) → (Zs)) :
      entropy P f = -∑ ω, P ω * Real.log (law P f (f ω)) := by
    unfold entropy
    have := sum_lawA2 P f (fun a => Real.log (law P f a))
    rw [← this, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Real.negMulLog]; ring
  have law_geA3 (P : (X × S × T) → ℝ) (hP : ∀ ω, 0 ≤ P ω)
      (f : (X × S × T) → (X × T × Zs)) (ω : (X × S × T)) : P ω ≤ law P f (f ω) := by
    unfold law
    exact Finset.single_le_sum (f := P) (fun ω _ => hP ω) (by simp)
  have law_nnA3 (P : (X × S × T) → ℝ) (hP : ∀ ω, 0 ≤ P ω)
      (f : (X × S × T) → (X × T × Zs)) (a : (X × T × Zs)) : 0 ≤ law P f a := by
    unfold law; exact Finset.sum_nonneg (fun ω _ => hP ω)
  have sum_lawA3 (P : (X × S × T) → ℝ) (f : (X × S × T) → (X × T × Zs)) (φ : (X × T × Zs) → ℝ) :
      ∑ a, law P f a * φ a = ∑ ω, P ω * φ (f ω) := by
    unfold law
    simp_rw [Finset.sum_mul]
    rw [← Finset.sum_fiberwise Finset.univ f (fun ω => P ω * φ (f ω))]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun ω hω => ?_))
    simp only [Finset.mem_filter] at hω
    rw [hω.2]
  have eeA3 (P : (X × S × T) → ℝ) (f : (X × S × T) → (X × T × Zs)) :
      entropy P f = -∑ ω, P ω * Real.log (law P f (f ω)) := by
    unfold entropy
    have := sum_lawA3 P f (fun a => Real.log (law P f a))
    rw [← this, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Real.negMulLog]; ring
  have margA0 (P : (X × S × T) → ℝ) (f : (X × S × T) → (X)) (h : (X × S × T) → (Zs)) (c : (Zs)) :
      ∑ a, law P (fun ω => (f ω, h ω)) (a, c) = law P h c := by
    unfold law
    rw [← Finset.sum_fiberwise (Finset.univ.filter (fun ω => h ω = c)) f P]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.filter_filter]
    congr 1; ext ω; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
    tauto
  have margA1 (P : (X × S × T) → ℝ) (f : (X × S × T) → (T)) (h : (X × S × T) → (Zs)) (c : (Zs)) :
      ∑ a, law P (fun ω => (f ω, h ω)) (a, c) = law P h c := by
    unfold law
    rw [← Finset.sum_fiberwise (Finset.univ.filter (fun ω => h ω = c)) f P]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.filter_filter]
    congr 1; ext ω; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
    tauto
  have cmiA (P : (X × S × T) → ℝ) (hP : IsPMF P)
      (f : (X × S × T) → (X)) (g : (X × S × T) → (T)) (h : (X × S × T) → (Zs)) : 0 ≤ condMutualInfo P f g h := by
    obtain ⟨hP0, hP1⟩ := hP
    set Lfh := law P (fun ω => (f ω, h ω))
    set Lgh := law P (fun ω => (g ω, h ω))
    set Lh := law P h
    set L := law P (fun ω => (f ω, g ω, h ω))
    set φ : (X) × (T) × (Zs) → ℝ := fun x => Lfh (x.1, x.2.2) * Lgh (x.2.1, x.2.2) / Lh x.2.2 / L x
    -- termwise
    have key : ∀ ω, P ω * (Real.log (Lfh (f ω, h ω)) + Real.log (Lgh (g ω, h ω)) -
        Real.log (Lh (h ω)) - Real.log (L (f ω, g ω, h ω))) ≤ P ω * φ (f ω, g ω, h ω) - P ω := by
      intro ω
      rcases (hP0 ω).lt_or_eq with hp | hp
      · have h1 : 0 < Lfh (f ω, h ω) := lt_of_lt_of_le hp (law_geA0 P hP0 (fun ω => (f ω, h ω)) ω)
        have h2 : 0 < Lgh (g ω, h ω) := lt_of_lt_of_le hp (law_geA1 P hP0 (fun ω => (g ω, h ω)) ω)
        have h3 : 0 < Lh (h ω) := lt_of_lt_of_le hp (law_geA2 P hP0 h ω)
        have h4 : 0 < L (f ω, g ω, h ω) := lt_of_lt_of_le hp (law_geA3 P hP0 (fun ω => (f ω, g ω, h ω)) ω)
        have hr : 0 < φ (f ω, g ω, h ω) := by
          simp only [φ]; positivity
        have e : Real.log (Lfh (f ω, h ω)) + Real.log (Lgh (g ω, h ω)) -
            Real.log (Lh (h ω)) - Real.log (L (f ω, g ω, h ω)) = Real.log (φ (f ω, g ω, h ω)) := by
          simp only [φ]
          have hA : 0 < Lfh (f ω, h ω) * Lgh (g ω, h ω) / Lh (h ω) := by positivity
          rw [Real.log_div hA.ne' h4.ne', Real.log_div (mul_pos h1 h2).ne' h3.ne',
            Real.log_mul h1.ne' h2.ne']
        rw [e]
        have := Real.log_le_sub_one_of_pos hr
        nlinarith
      · rw [← hp]; simp
    have hsum := Finset.sum_le_sum (fun ω (_ : ω ∈ Finset.univ) => key ω)
    rw [Finset.sum_sub_distrib, hP1] at hsum
    have hφ : ∑ ω, P ω * φ (f ω, g ω, h ω) ≤ 1 := by
      rw [← sum_lawA3 P (fun ω => (f ω, g ω, h ω)) φ]
      calc ∑ x, L x * φ x ≤ ∑ x : (X) × (T) × (Zs), Lfh (x.1, x.2.2) * Lgh (x.2.1, x.2.2) / Lh x.2.2 := by
            refine Finset.sum_le_sum (fun x _ => ?_)
            have hn : 0 ≤ Lfh (x.1, x.2.2) * Lgh (x.2.1, x.2.2) / Lh x.2.2 := by
              have := law_nnA0 P hP0 (fun ω => (f ω, h ω)) (x.1, x.2.2)
              have := law_nnA1 P hP0 (fun ω => (g ω, h ω)) (x.2.1, x.2.2)
              have := law_nnA2 P hP0 h x.2.2
              positivity
            by_cases hx : L x = 0
            · rw [hx, zero_mul]; exact hn
            · simp only [φ]; rw [mul_div_cancel₀ _ hx]
        _ = ∑ c : (Zs), Lh c := by
            simp only [Fintype.sum_prod_type]
            conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun c _ => ?_)
            have e : ∑ a : (X), ∑ b : (T), Lfh (a, c) * Lgh (b, c) / Lh c =
                (∑ a : (X), Lfh (a, c)) * (∑ b : (T), Lgh (b, c)) / Lh c := by
              rw [Finset.sum_mul_sum, Finset.sum_div]; simp_rw [Finset.sum_div]
            rw [e, margA0 P f h c, margA1 P g h c]
            exact mul_self_div_self _
        _ = 1 := by
            have := sum_lawA2 P h (fun _ => 1)
            simp only [mul_one] at this
            rw [this, hP1]
    have hc : condMutualInfo P f g h = -∑ ω, P ω * (Real.log (Lfh (f ω, h ω)) +
        Real.log (Lgh (g ω, h ω)) - Real.log (Lh (h ω)) - Real.log (L (f ω, g ω, h ω))) := by
      unfold condMutualInfo
      rw [eeA0 P (fun ω => (f ω, h ω)), eeA1 P (fun ω => (g ω, h ω)),
        eeA3 P (fun ω => (f ω, g ω, h ω)), eeA2 P h]
      simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      ring
    rw [hc]
    linarith
  have law_comp_injD0 (P : (X × S × T) → ℝ) (f : (X × S × T) → (X)) (φ : (X) → (X × Zs)) (hφ : Function.Injective φ) (a : (X)) :
      law P (fun ω => φ (f ω)) (φ a) = law P f a := by
    unfold law
    congr 1
    ext ω
    simp [hφ.eq_iff]
  have law_comp_notinD0 (P : (X × S × T) → ℝ) (f : (X × S × T) → (X)) (φ : (X) → (X × Zs)) (b : (X × Zs)) (hb : ∀ a, φ a ≠ b) :
      law P (fun ω => φ (f ω)) b = 0 := by
    unfold law
    rw [Finset.sum_eq_zero]
    intro ω hω
    simp only [Finset.mem_filter] at hω
    exact absurd hω.2 (hb _)
  have entD0 (P : (X × S × T) → ℝ) (f : (X × S × T) → (X)) (φ : (X) → (X × Zs)) (hφ : Function.Injective φ) :
      entropy P (fun ω => φ (f ω)) = entropy P f := by
    unfold entropy
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image φ))]
    · rw [Finset.sum_image (fun x _ y _ h => hφ h)]
      exact Finset.sum_congr rfl (fun a _ => by rw [law_comp_injD0 P f φ hφ a])
    · intro b _ hb
      have : ∀ a, φ a ≠ b := fun a ha => hb (Finset.mem_image.2 ⟨a, Finset.mem_univ _, ha⟩)
      rw [law_comp_notinD0 P f φ b this]; simp
  have law_comp_injD1 (P : (X × S × T) → ℝ) (f : (X × S × T) → (X × T)) (φ : (X × T) → (X × T × Zs)) (hφ : Function.Injective φ) (a : (X × T)) :
      law P (fun ω => φ (f ω)) (φ a) = law P f a := by
    unfold law
    congr 1
    ext ω
    simp [hφ.eq_iff]
  have law_comp_notinD1 (P : (X × S × T) → ℝ) (f : (X × S × T) → (X × T)) (φ : (X × T) → (X × T × Zs)) (b : (X × T × Zs)) (hb : ∀ a, φ a ≠ b) :
      law P (fun ω => φ (f ω)) b = 0 := by
    unfold law
    rw [Finset.sum_eq_zero]
    intro ω hω
    simp only [Finset.mem_filter] at hω
    exact absurd hω.2 (hb _)
  have entD1 (P : (X × S × T) → ℝ) (f : (X × S × T) → (X × T)) (φ : (X × T) → (X × T × Zs)) (hφ : Function.Injective φ) :
      entropy P (fun ω => φ (f ω)) = entropy P f := by
    unfold entropy
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image φ))]
    · rw [Finset.sum_image (fun x _ y _ h => hφ h)]
      exact Finset.sum_congr rfl (fun a _ => by rw [law_comp_injD1 P f φ hφ a])
    · intro b _ hb
      have : ∀ a, φ a ≠ b := fun a ha => hb (Finset.mem_image.2 ⟨a, Finset.mem_univ _, ha⟩)
      rw [law_comp_notinD1 P f φ b this]; simp
  have law_comp_injD2 (P : (X × S × T) → ℝ) (f : (X × S × T) → (Zs × T)) (φ : (Zs × T) → (T × Zs)) (hφ : Function.Injective φ) (a : (Zs × T)) :
      law P (fun ω => φ (f ω)) (φ a) = law P f a := by
    unfold law
    congr 1
    ext ω
    simp [hφ.eq_iff]
  have law_comp_notinD2 (P : (X × S × T) → ℝ) (f : (X × S × T) → (Zs × T)) (φ : (Zs × T) → (T × Zs)) (b : (T × Zs)) (hb : ∀ a, φ a ≠ b) :
      law P (fun ω => φ (f ω)) b = 0 := by
    unfold law
    rw [Finset.sum_eq_zero]
    intro ω hω
    simp only [Finset.mem_filter] at hω
    exact absurd hω.2 (hb _)
  have entD2 (P : (X × S × T) → ℝ) (f : (X × S × T) → (Zs × T)) (φ : (Zs × T) → (T × Zs)) (hφ : Function.Injective φ) :
      entropy P (fun ω => φ (f ω)) = entropy P f := by
    unfold entropy
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image φ))]
    · rw [Finset.sum_image (fun x _ y _ h => hφ h)]
      exact Finset.sum_congr rfl (fun a _ => by rw [law_comp_injD2 P f φ hφ a])
    · intro b _ hb
      have : ∀ a, φ a ≠ b := fun a ha => hb (Finset.mem_image.2 ⟨a, Finset.mem_univ _, ha⟩)
      rw [law_comp_notinD2 P f φ b this]; simp
  have dpiT (P : (X × S × T) → ℝ) (hP : IsPMF P) (f : (X × S × T) → (X)) (G : (X) → (Zs)) (g : (X × S × T) → (T)) :
      mutualInfo P (fun ω => G (f ω)) g ≤ mutualInfo P f g := by
    have h := cmiA P hP f g (fun ω => G (f ω))
    unfold condMutualInfo at h
    have e1 : entropy P (fun ω => (f ω, G (f ω))) = entropy P f :=
      entD0 P f (fun a => (a, G a)) (fun a b h => by simp only [Prod.mk.injEq] at h; exact h.1)
    have e2 : entropy P (fun ω => (f ω, g ω, G (f ω))) = entropy P (fun ω => (f ω, g ω)) :=
      entD1 P (fun ω => (f ω, g ω)) (fun p : (X) × (T) => (p.1, p.2, G p.1))
        (fun p q h => by simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 h.2.1)
    have e3 : entropy P (fun ω => (g ω, G (f ω))) = entropy P (fun ω => (G (f ω), g ω)) :=
      entD2 P (fun ω => (G (f ω), g ω)) (fun p : (Zs) × (T) => (p.2, p.1))
        (fun p q h => by simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1)
    rw [e1, e2, e3] at h
    unfold mutualInfo
    linarith
  have law_geB0 (P : (X × S × T) → ℝ) (hP : ∀ ω, 0 ≤ P ω)
      (f : (X × S × T) → (Zs × S)) (ω : (X × S × T)) : P ω ≤ law P f (f ω) := by
    unfold law
    exact Finset.single_le_sum (f := P) (fun ω _ => hP ω) (by simp)
  have law_nnB0 (P : (X × S × T) → ℝ) (hP : ∀ ω, 0 ≤ P ω)
      (f : (X × S × T) → (Zs × S)) (a : (Zs × S)) : 0 ≤ law P f a := by
    unfold law; exact Finset.sum_nonneg (fun ω _ => hP ω)
  have sum_lawB0 (P : (X × S × T) → ℝ) (f : (X × S × T) → (Zs × S)) (φ : (Zs × S) → ℝ) :
      ∑ a, law P f a * φ a = ∑ ω, P ω * φ (f ω) := by
    unfold law
    simp_rw [Finset.sum_mul]
    rw [← Finset.sum_fiberwise Finset.univ f (fun ω => P ω * φ (f ω))]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun ω hω => ?_))
    simp only [Finset.mem_filter] at hω
    rw [hω.2]
  have eeB0 (P : (X × S × T) → ℝ) (f : (X × S × T) → (Zs × S)) :
      entropy P f = -∑ ω, P ω * Real.log (law P f (f ω)) := by
    unfold entropy
    have := sum_lawB0 P f (fun a => Real.log (law P f a))
    rw [← this, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Real.negMulLog]; ring
  have law_geB1 (P : (X × S × T) → ℝ) (hP : ∀ ω, 0 ≤ P ω)
      (f : (X × S × T) → (T × S)) (ω : (X × S × T)) : P ω ≤ law P f (f ω) := by
    unfold law
    exact Finset.single_le_sum (f := P) (fun ω _ => hP ω) (by simp)
  have law_nnB1 (P : (X × S × T) → ℝ) (hP : ∀ ω, 0 ≤ P ω)
      (f : (X × S × T) → (T × S)) (a : (T × S)) : 0 ≤ law P f a := by
    unfold law; exact Finset.sum_nonneg (fun ω _ => hP ω)
  have sum_lawB1 (P : (X × S × T) → ℝ) (f : (X × S × T) → (T × S)) (φ : (T × S) → ℝ) :
      ∑ a, law P f a * φ a = ∑ ω, P ω * φ (f ω) := by
    unfold law
    simp_rw [Finset.sum_mul]
    rw [← Finset.sum_fiberwise Finset.univ f (fun ω => P ω * φ (f ω))]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun ω hω => ?_))
    simp only [Finset.mem_filter] at hω
    rw [hω.2]
  have eeB1 (P : (X × S × T) → ℝ) (f : (X × S × T) → (T × S)) :
      entropy P f = -∑ ω, P ω * Real.log (law P f (f ω)) := by
    unfold entropy
    have := sum_lawB1 P f (fun a => Real.log (law P f a))
    rw [← this, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Real.negMulLog]; ring
  have law_geB2 (P : (X × S × T) → ℝ) (hP : ∀ ω, 0 ≤ P ω)
      (f : (X × S × T) → (S)) (ω : (X × S × T)) : P ω ≤ law P f (f ω) := by
    unfold law
    exact Finset.single_le_sum (f := P) (fun ω _ => hP ω) (by simp)
  have law_nnB2 (P : (X × S × T) → ℝ) (hP : ∀ ω, 0 ≤ P ω)
      (f : (X × S × T) → (S)) (a : (S)) : 0 ≤ law P f a := by
    unfold law; exact Finset.sum_nonneg (fun ω _ => hP ω)
  have sum_lawB2 (P : (X × S × T) → ℝ) (f : (X × S × T) → (S)) (φ : (S) → ℝ) :
      ∑ a, law P f a * φ a = ∑ ω, P ω * φ (f ω) := by
    unfold law
    simp_rw [Finset.sum_mul]
    rw [← Finset.sum_fiberwise Finset.univ f (fun ω => P ω * φ (f ω))]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun ω hω => ?_))
    simp only [Finset.mem_filter] at hω
    rw [hω.2]
  have eeB2 (P : (X × S × T) → ℝ) (f : (X × S × T) → (S)) :
      entropy P f = -∑ ω, P ω * Real.log (law P f (f ω)) := by
    unfold entropy
    have := sum_lawB2 P f (fun a => Real.log (law P f a))
    rw [← this, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Real.negMulLog]; ring
  have law_geB3 (P : (X × S × T) → ℝ) (hP : ∀ ω, 0 ≤ P ω)
      (f : (X × S × T) → (Zs × T × S)) (ω : (X × S × T)) : P ω ≤ law P f (f ω) := by
    unfold law
    exact Finset.single_le_sum (f := P) (fun ω _ => hP ω) (by simp)
  have law_nnB3 (P : (X × S × T) → ℝ) (hP : ∀ ω, 0 ≤ P ω)
      (f : (X × S × T) → (Zs × T × S)) (a : (Zs × T × S)) : 0 ≤ law P f a := by
    unfold law; exact Finset.sum_nonneg (fun ω _ => hP ω)
  have sum_lawB3 (P : (X × S × T) → ℝ) (f : (X × S × T) → (Zs × T × S)) (φ : (Zs × T × S) → ℝ) :
      ∑ a, law P f a * φ a = ∑ ω, P ω * φ (f ω) := by
    unfold law
    simp_rw [Finset.sum_mul]
    rw [← Finset.sum_fiberwise Finset.univ f (fun ω => P ω * φ (f ω))]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun ω hω => ?_))
    simp only [Finset.mem_filter] at hω
    rw [hω.2]
  have eeB3 (P : (X × S × T) → ℝ) (f : (X × S × T) → (Zs × T × S)) :
      entropy P f = -∑ ω, P ω * Real.log (law P f (f ω)) := by
    unfold entropy
    have := sum_lawB3 P f (fun a => Real.log (law P f a))
    rw [← this, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Real.negMulLog]; ring
  have margB0 (P : (X × S × T) → ℝ) (f : (X × S × T) → (Zs)) (h : (X × S × T) → (S)) (c : (S)) :
      ∑ a, law P (fun ω => (f ω, h ω)) (a, c) = law P h c := by
    unfold law
    rw [← Finset.sum_fiberwise (Finset.univ.filter (fun ω => h ω = c)) f P]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.filter_filter]
    congr 1; ext ω; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
    tauto
  have margB1 (P : (X × S × T) → ℝ) (f : (X × S × T) → (T)) (h : (X × S × T) → (S)) (c : (S)) :
      ∑ a, law P (fun ω => (f ω, h ω)) (a, c) = law P h c := by
    unfold law
    rw [← Finset.sum_fiberwise (Finset.univ.filter (fun ω => h ω = c)) f P]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.filter_filter]
    congr 1; ext ω; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
    tauto
  have cmiB (P : (X × S × T) → ℝ) (hP : IsPMF P)
      (f : (X × S × T) → (Zs)) (g : (X × S × T) → (T)) (h : (X × S × T) → (S)) : 0 ≤ condMutualInfo P f g h := by
    obtain ⟨hP0, hP1⟩ := hP
    set Lfh := law P (fun ω => (f ω, h ω))
    set Lgh := law P (fun ω => (g ω, h ω))
    set Lh := law P h
    set L := law P (fun ω => (f ω, g ω, h ω))
    set φ : (Zs) × (T) × (S) → ℝ := fun x => Lfh (x.1, x.2.2) * Lgh (x.2.1, x.2.2) / Lh x.2.2 / L x
    -- termwise
    have key : ∀ ω, P ω * (Real.log (Lfh (f ω, h ω)) + Real.log (Lgh (g ω, h ω)) -
        Real.log (Lh (h ω)) - Real.log (L (f ω, g ω, h ω))) ≤ P ω * φ (f ω, g ω, h ω) - P ω := by
      intro ω
      rcases (hP0 ω).lt_or_eq with hp | hp
      · have h1 : 0 < Lfh (f ω, h ω) := lt_of_lt_of_le hp (law_geB0 P hP0 (fun ω => (f ω, h ω)) ω)
        have h2 : 0 < Lgh (g ω, h ω) := lt_of_lt_of_le hp (law_geB1 P hP0 (fun ω => (g ω, h ω)) ω)
        have h3 : 0 < Lh (h ω) := lt_of_lt_of_le hp (law_geB2 P hP0 h ω)
        have h4 : 0 < L (f ω, g ω, h ω) := lt_of_lt_of_le hp (law_geB3 P hP0 (fun ω => (f ω, g ω, h ω)) ω)
        have hr : 0 < φ (f ω, g ω, h ω) := by
          simp only [φ]; positivity
        have e : Real.log (Lfh (f ω, h ω)) + Real.log (Lgh (g ω, h ω)) -
            Real.log (Lh (h ω)) - Real.log (L (f ω, g ω, h ω)) = Real.log (φ (f ω, g ω, h ω)) := by
          simp only [φ]
          have hA : 0 < Lfh (f ω, h ω) * Lgh (g ω, h ω) / Lh (h ω) := by positivity
          rw [Real.log_div hA.ne' h4.ne', Real.log_div (mul_pos h1 h2).ne' h3.ne',
            Real.log_mul h1.ne' h2.ne']
        rw [e]
        have := Real.log_le_sub_one_of_pos hr
        nlinarith
      · rw [← hp]; simp
    have hsum := Finset.sum_le_sum (fun ω (_ : ω ∈ Finset.univ) => key ω)
    rw [Finset.sum_sub_distrib, hP1] at hsum
    have hφ : ∑ ω, P ω * φ (f ω, g ω, h ω) ≤ 1 := by
      rw [← sum_lawB3 P (fun ω => (f ω, g ω, h ω)) φ]
      calc ∑ x, L x * φ x ≤ ∑ x : (Zs) × (T) × (S), Lfh (x.1, x.2.2) * Lgh (x.2.1, x.2.2) / Lh x.2.2 := by
            refine Finset.sum_le_sum (fun x _ => ?_)
            have hn : 0 ≤ Lfh (x.1, x.2.2) * Lgh (x.2.1, x.2.2) / Lh x.2.2 := by
              have := law_nnB0 P hP0 (fun ω => (f ω, h ω)) (x.1, x.2.2)
              have := law_nnB1 P hP0 (fun ω => (g ω, h ω)) (x.2.1, x.2.2)
              have := law_nnB2 P hP0 h x.2.2
              positivity
            by_cases hx : L x = 0
            · rw [hx, zero_mul]; exact hn
            · simp only [φ]; rw [mul_div_cancel₀ _ hx]
        _ = ∑ c : (S), Lh c := by
            simp only [Fintype.sum_prod_type]
            conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun c _ => ?_)
            have e : ∑ a : (Zs), ∑ b : (T), Lfh (a, c) * Lgh (b, c) / Lh c =
                (∑ a : (Zs), Lfh (a, c)) * (∑ b : (T), Lgh (b, c)) / Lh c := by
              rw [Finset.sum_mul_sum, Finset.sum_div]; simp_rw [Finset.sum_div]
            rw [e, margB0 P f h c, margB1 P g h c]
            exact mul_self_div_self _
        _ = 1 := by
            have := sum_lawB2 P h (fun _ => 1)
            simp only [mul_one] at this
            rw [this, hP1]
    have hc : condMutualInfo P f g h = -∑ ω, P ω * (Real.log (Lfh (f ω, h ω)) +
        Real.log (Lgh (g ω, h ω)) - Real.log (Lh (h ω)) - Real.log (L (f ω, g ω, h ω))) := by
      unfold condMutualInfo
      rw [eeB0 P (fun ω => (f ω, h ω)), eeB1 P (fun ω => (g ω, h ω)),
        eeB3 P (fun ω => (f ω, g ω, h ω)), eeB2 P h]
      simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      ring
    rw [hc]
    linarith
  have law_geC0 (P : (X × S × T) → ℝ) (hP : ∀ ω, 0 ≤ P ω)
      (f : (X × S × T) → (X × (Zs × T))) (ω : (X × S × T)) : P ω ≤ law P f (f ω) := by
    unfold law
    exact Finset.single_le_sum (f := P) (fun ω _ => hP ω) (by simp)
  have law_nnC0 (P : (X × S × T) → ℝ) (hP : ∀ ω, 0 ≤ P ω)
      (f : (X × S × T) → (X × (Zs × T))) (a : (X × (Zs × T))) : 0 ≤ law P f a := by
    unfold law; exact Finset.sum_nonneg (fun ω _ => hP ω)
  have sum_lawC0 (P : (X × S × T) → ℝ) (f : (X × S × T) → (X × (Zs × T))) (φ : (X × (Zs × T)) → ℝ) :
      ∑ a, law P f a * φ a = ∑ ω, P ω * φ (f ω) := by
    unfold law
    simp_rw [Finset.sum_mul]
    rw [← Finset.sum_fiberwise Finset.univ f (fun ω => P ω * φ (f ω))]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun ω hω => ?_))
    simp only [Finset.mem_filter] at hω
    rw [hω.2]
  have eeC0 (P : (X × S × T) → ℝ) (f : (X × S × T) → (X × (Zs × T))) :
      entropy P f = -∑ ω, P ω * Real.log (law P f (f ω)) := by
    unfold entropy
    have := sum_lawC0 P f (fun a => Real.log (law P f a))
    rw [← this, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Real.negMulLog]; ring
  have law_geC1 (P : (X × S × T) → ℝ) (hP : ∀ ω, 0 ≤ P ω)
      (f : (X × S × T) → (S × (Zs × T))) (ω : (X × S × T)) : P ω ≤ law P f (f ω) := by
    unfold law
    exact Finset.single_le_sum (f := P) (fun ω _ => hP ω) (by simp)
  have law_nnC1 (P : (X × S × T) → ℝ) (hP : ∀ ω, 0 ≤ P ω)
      (f : (X × S × T) → (S × (Zs × T))) (a : (S × (Zs × T))) : 0 ≤ law P f a := by
    unfold law; exact Finset.sum_nonneg (fun ω _ => hP ω)
  have sum_lawC1 (P : (X × S × T) → ℝ) (f : (X × S × T) → (S × (Zs × T))) (φ : (S × (Zs × T)) → ℝ) :
      ∑ a, law P f a * φ a = ∑ ω, P ω * φ (f ω) := by
    unfold law
    simp_rw [Finset.sum_mul]
    rw [← Finset.sum_fiberwise Finset.univ f (fun ω => P ω * φ (f ω))]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun ω hω => ?_))
    simp only [Finset.mem_filter] at hω
    rw [hω.2]
  have eeC1 (P : (X × S × T) → ℝ) (f : (X × S × T) → (S × (Zs × T))) :
      entropy P f = -∑ ω, P ω * Real.log (law P f (f ω)) := by
    unfold entropy
    have := sum_lawC1 P f (fun a => Real.log (law P f a))
    rw [← this, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Real.negMulLog]; ring
  have law_geC2 (P : (X × S × T) → ℝ) (hP : ∀ ω, 0 ≤ P ω)
      (f : (X × S × T) → ((Zs × T))) (ω : (X × S × T)) : P ω ≤ law P f (f ω) := by
    unfold law
    exact Finset.single_le_sum (f := P) (fun ω _ => hP ω) (by simp)
  have law_nnC2 (P : (X × S × T) → ℝ) (hP : ∀ ω, 0 ≤ P ω)
      (f : (X × S × T) → ((Zs × T))) (a : ((Zs × T))) : 0 ≤ law P f a := by
    unfold law; exact Finset.sum_nonneg (fun ω _ => hP ω)
  have sum_lawC2 (P : (X × S × T) → ℝ) (f : (X × S × T) → ((Zs × T))) (φ : ((Zs × T)) → ℝ) :
      ∑ a, law P f a * φ a = ∑ ω, P ω * φ (f ω) := by
    unfold law
    simp_rw [Finset.sum_mul]
    rw [← Finset.sum_fiberwise Finset.univ f (fun ω => P ω * φ (f ω))]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun ω hω => ?_))
    simp only [Finset.mem_filter] at hω
    rw [hω.2]
  have eeC2 (P : (X × S × T) → ℝ) (f : (X × S × T) → ((Zs × T))) :
      entropy P f = -∑ ω, P ω * Real.log (law P f (f ω)) := by
    unfold entropy
    have := sum_lawC2 P f (fun a => Real.log (law P f a))
    rw [← this, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Real.negMulLog]; ring
  have law_geC3 (P : (X × S × T) → ℝ) (hP : ∀ ω, 0 ≤ P ω)
      (f : (X × S × T) → (X × S × (Zs × T))) (ω : (X × S × T)) : P ω ≤ law P f (f ω) := by
    unfold law
    exact Finset.single_le_sum (f := P) (fun ω _ => hP ω) (by simp)
  have law_nnC3 (P : (X × S × T) → ℝ) (hP : ∀ ω, 0 ≤ P ω)
      (f : (X × S × T) → (X × S × (Zs × T))) (a : (X × S × (Zs × T))) : 0 ≤ law P f a := by
    unfold law; exact Finset.sum_nonneg (fun ω _ => hP ω)
  have sum_lawC3 (P : (X × S × T) → ℝ) (f : (X × S × T) → (X × S × (Zs × T))) (φ : (X × S × (Zs × T)) → ℝ) :
      ∑ a, law P f a * φ a = ∑ ω, P ω * φ (f ω) := by
    unfold law
    simp_rw [Finset.sum_mul]
    rw [← Finset.sum_fiberwise Finset.univ f (fun ω => P ω * φ (f ω))]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun ω hω => ?_))
    simp only [Finset.mem_filter] at hω
    rw [hω.2]
  have eeC3 (P : (X × S × T) → ℝ) (f : (X × S × T) → (X × S × (Zs × T))) :
      entropy P f = -∑ ω, P ω * Real.log (law P f (f ω)) := by
    unfold entropy
    have := sum_lawC3 P f (fun a => Real.log (law P f a))
    rw [← this, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Real.negMulLog]; ring
  have margC0 (P : (X × S × T) → ℝ) (f : (X × S × T) → (X)) (h : (X × S × T) → ((Zs × T))) (c : ((Zs × T))) :
      ∑ a, law P (fun ω => (f ω, h ω)) (a, c) = law P h c := by
    unfold law
    rw [← Finset.sum_fiberwise (Finset.univ.filter (fun ω => h ω = c)) f P]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.filter_filter]
    congr 1; ext ω; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
    tauto
  have margC1 (P : (X × S × T) → ℝ) (f : (X × S × T) → (S)) (h : (X × S × T) → ((Zs × T))) (c : ((Zs × T))) :
      ∑ a, law P (fun ω => (f ω, h ω)) (a, c) = law P h c := by
    unfold law
    rw [← Finset.sum_fiberwise (Finset.univ.filter (fun ω => h ω = c)) f P]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.filter_filter]
    congr 1; ext ω; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
    tauto
  have cmiC (P : (X × S × T) → ℝ) (hP : IsPMF P)
      (f : (X × S × T) → (X)) (g : (X × S × T) → (S)) (h : (X × S × T) → ((Zs × T))) : 0 ≤ condMutualInfo P f g h := by
    obtain ⟨hP0, hP1⟩ := hP
    set Lfh := law P (fun ω => (f ω, h ω))
    set Lgh := law P (fun ω => (g ω, h ω))
    set Lh := law P h
    set L := law P (fun ω => (f ω, g ω, h ω))
    set φ : (X) × (S) × ((Zs × T)) → ℝ := fun x => Lfh (x.1, x.2.2) * Lgh (x.2.1, x.2.2) / Lh x.2.2 / L x
    -- termwise
    have key : ∀ ω, P ω * (Real.log (Lfh (f ω, h ω)) + Real.log (Lgh (g ω, h ω)) -
        Real.log (Lh (h ω)) - Real.log (L (f ω, g ω, h ω))) ≤ P ω * φ (f ω, g ω, h ω) - P ω := by
      intro ω
      rcases (hP0 ω).lt_or_eq with hp | hp
      · have h1 : 0 < Lfh (f ω, h ω) := lt_of_lt_of_le hp (law_geC0 P hP0 (fun ω => (f ω, h ω)) ω)
        have h2 : 0 < Lgh (g ω, h ω) := lt_of_lt_of_le hp (law_geC1 P hP0 (fun ω => (g ω, h ω)) ω)
        have h3 : 0 < Lh (h ω) := lt_of_lt_of_le hp (law_geC2 P hP0 h ω)
        have h4 : 0 < L (f ω, g ω, h ω) := lt_of_lt_of_le hp (law_geC3 P hP0 (fun ω => (f ω, g ω, h ω)) ω)
        have hr : 0 < φ (f ω, g ω, h ω) := by
          simp only [φ]; positivity
        have e : Real.log (Lfh (f ω, h ω)) + Real.log (Lgh (g ω, h ω)) -
            Real.log (Lh (h ω)) - Real.log (L (f ω, g ω, h ω)) = Real.log (φ (f ω, g ω, h ω)) := by
          simp only [φ]
          have hA : 0 < Lfh (f ω, h ω) * Lgh (g ω, h ω) / Lh (h ω) := by positivity
          rw [Real.log_div hA.ne' h4.ne', Real.log_div (mul_pos h1 h2).ne' h3.ne',
            Real.log_mul h1.ne' h2.ne']
        rw [e]
        have := Real.log_le_sub_one_of_pos hr
        nlinarith
      · rw [← hp]; simp
    have hsum := Finset.sum_le_sum (fun ω (_ : ω ∈ Finset.univ) => key ω)
    rw [Finset.sum_sub_distrib, hP1] at hsum
    have hφ : ∑ ω, P ω * φ (f ω, g ω, h ω) ≤ 1 := by
      rw [← sum_lawC3 P (fun ω => (f ω, g ω, h ω)) φ]
      calc ∑ x, L x * φ x ≤ ∑ x : (X) × (S) × ((Zs × T)), Lfh (x.1, x.2.2) * Lgh (x.2.1, x.2.2) / Lh x.2.2 := by
            refine Finset.sum_le_sum (fun x _ => ?_)
            have hn : 0 ≤ Lfh (x.1, x.2.2) * Lgh (x.2.1, x.2.2) / Lh x.2.2 := by
              have := law_nnC0 P hP0 (fun ω => (f ω, h ω)) (x.1, x.2.2)
              have := law_nnC1 P hP0 (fun ω => (g ω, h ω)) (x.2.1, x.2.2)
              have := law_nnC2 P hP0 h x.2.2
              positivity
            by_cases hx : L x = 0
            · rw [hx, zero_mul]; exact hn
            · simp only [φ]; rw [mul_div_cancel₀ _ hx]
        _ = ∑ c : ((Zs × T)), Lh c := by
            conv_lhs => rw [Fintype.sum_prod_type]; arg 2; ext a; rw [Fintype.sum_prod_type]
            conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun c _ => ?_)
            have e : ∑ a : (X), ∑ b : (S), Lfh (a, c) * Lgh (b, c) / Lh c =
                (∑ a : (X), Lfh (a, c)) * (∑ b : (S), Lgh (b, c)) / Lh c := by
              rw [Finset.sum_mul_sum, Finset.sum_div]; simp_rw [Finset.sum_div]
            rw [e, margC0 P f h c, margC1 P g h c]
            exact mul_self_div_self _
        _ = 1 := by
            have := sum_lawC2 P h (fun _ => 1)
            simp only [mul_one] at this
            rw [this, hP1]
    have hc : condMutualInfo P f g h = -∑ ω, P ω * (Real.log (Lfh (f ω, h ω)) +
        Real.log (Lgh (g ω, h ω)) - Real.log (Lh (h ω)) - Real.log (L (f ω, g ω, h ω))) := by
      unfold condMutualInfo
      rw [eeC0 P (fun ω => (f ω, h ω)), eeC1 P (fun ω => (g ω, h ω)),
        eeC3 P (fun ω => (f ω, g ω, h ω)), eeC2 P h]
      simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      ring
    rw [hc]
    linarith
  have law_comp_injE0 (P : (X × S × T) → ℝ) (f : (X × S × T) → (S × T)) (φ : (S × T) → (T × S)) (hφ : Function.Injective φ) (a : (S × T)) :
      law P (fun ω => φ (f ω)) (φ a) = law P f a := by
    unfold law
    congr 1
    ext ω
    simp [hφ.eq_iff]
  have law_comp_notinE0 (P : (X × S × T) → ℝ) (f : (X × S × T) → (S × T)) (φ : (S × T) → (T × S)) (b : (T × S)) (hb : ∀ a, φ a ≠ b) :
      law P (fun ω => φ (f ω)) b = 0 := by
    unfold law
    rw [Finset.sum_eq_zero]
    intro ω hω
    simp only [Finset.mem_filter] at hω
    exact absurd hω.2 (hb _)
  have entE0 (P : (X × S × T) → ℝ) (f : (X × S × T) → (S × T)) (φ : (S × T) → (T × S)) (hφ : Function.Injective φ) :
      entropy P (fun ω => φ (f ω)) = entropy P f := by
    unfold entropy
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image φ))]
    · rw [Finset.sum_image (fun x _ y _ h => hφ h)]
      exact Finset.sum_congr rfl (fun a _ => by rw [law_comp_injE0 P f φ hφ a])
    · intro b _ hb
      have : ∀ a, φ a ≠ b := fun a ha => hb (Finset.mem_image.2 ⟨a, Finset.mem_univ _, ha⟩)
      rw [law_comp_notinE0 P f φ b this]; simp
  have law_comp_injE1 (P : (X × S × T) → ℝ) (f : (X × S × T) → (Zs × T × S)) (φ : (Zs × T × S) → (S × Zs × T)) (hφ : Function.Injective φ) (a : (Zs × T × S)) :
      law P (fun ω => φ (f ω)) (φ a) = law P f a := by
    unfold law
    congr 1
    ext ω
    simp [hφ.eq_iff]
  have law_comp_notinE1 (P : (X × S × T) → ℝ) (f : (X × S × T) → (Zs × T × S)) (φ : (Zs × T × S) → (S × Zs × T)) (b : (S × Zs × T)) (hb : ∀ a, φ a ≠ b) :
      law P (fun ω => φ (f ω)) b = 0 := by
    unfold law
    rw [Finset.sum_eq_zero]
    intro ω hω
    simp only [Finset.mem_filter] at hω
    exact absurd hω.2 (hb _)
  have entE1 (P : (X × S × T) → ℝ) (f : (X × S × T) → (Zs × T × S)) (φ : (Zs × T × S) → (S × Zs × T)) (hφ : Function.Injective φ) :
      entropy P (fun ω => φ (f ω)) = entropy P f := by
    unfold entropy
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image φ))]
    · rw [Finset.sum_image (fun x _ y _ h => hφ h)]
      exact Finset.sum_congr rfl (fun a _ => by rw [law_comp_injE1 P f φ hφ a])
    · intro b _ hb
      have : ∀ a, φ a ≠ b := fun a ha => hb (Finset.mem_image.2 ⟨a, Finset.mem_univ _, ha⟩)
      rw [law_comp_notinE1 P f φ b this]; simp
  have law_comp_injE2 (P : (X × S × T) → ℝ) (f : (X × S × T) → (X × T)) (φ : (X × T) → (X × Zs × T)) (hφ : Function.Injective φ) (a : (X × T)) :
      law P (fun ω => φ (f ω)) (φ a) = law P f a := by
    unfold law
    congr 1
    ext ω
    simp [hφ.eq_iff]
  have law_comp_notinE2 (P : (X × S × T) → ℝ) (f : (X × S × T) → (X × T)) (φ : (X × T) → (X × Zs × T)) (b : (X × Zs × T)) (hb : ∀ a, φ a ≠ b) :
      law P (fun ω => φ (f ω)) b = 0 := by
    unfold law
    rw [Finset.sum_eq_zero]
    intro ω hω
    simp only [Finset.mem_filter] at hω
    exact absurd hω.2 (hb _)
  have entE2 (P : (X × S × T) → ℝ) (f : (X × S × T) → (X × T)) (φ : (X × T) → (X × Zs × T)) (hφ : Function.Injective φ) :
      entropy P (fun ω => φ (f ω)) = entropy P f := by
    unfold entropy
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image φ))]
    · rw [Finset.sum_image (fun x _ y _ h => hφ h)]
      exact Finset.sum_congr rfl (fun a _ => by rw [law_comp_injE2 P f φ hφ a])
    · intro b _ hb
      have : ∀ a, φ a ≠ b := fun a ha => hb (Finset.mem_image.2 ⟨a, Finset.mem_univ _, ha⟩)
      rw [law_comp_notinE2 P f φ b this]; simp
  have law_comp_injE3 (P : (X × S × T) → ℝ) (f : (X × S × T) → (X × S × T)) (φ : (X × S × T) → (X × S × Zs × T)) (hφ : Function.Injective φ) (a : (X × S × T)) :
      law P (fun ω => φ (f ω)) (φ a) = law P f a := by
    unfold law
    congr 1
    ext ω
    simp [hφ.eq_iff]
  have law_comp_notinE3 (P : (X × S × T) → ℝ) (f : (X × S × T) → (X × S × T)) (φ : (X × S × T) → (X × S × Zs × T)) (b : (X × S × Zs × T)) (hb : ∀ a, φ a ≠ b) :
      law P (fun ω => φ (f ω)) b = 0 := by
    unfold law
    rw [Finset.sum_eq_zero]
    intro ω hω
    simp only [Finset.mem_filter] at hω
    exact absurd hω.2 (hb _)
  have entE3 (P : (X × S × T) → ℝ) (f : (X × S × T) → (X × S × T)) (φ : (X × S × T) → (X × S × Zs × T)) (hφ : Function.Injective φ) :
      entropy P (fun ω => φ (f ω)) = entropy P f := by
    unfold entropy
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image φ))]
    · rw [Finset.sum_image (fun x _ y _ h => hφ h)]
      exact Finset.sum_congr rfl (fun a _ => by rw [law_comp_injE3 P f φ hφ a])
    · intro b _ hb
      have : ∀ a, φ a ≠ b := fun a ha => hb (Finset.mem_image.2 ⟨a, Finset.mem_univ _, ha⟩)
      rw [law_comp_notinE3 P f φ b this]; simp
  have law_comp_injE4 (P : (X × S × T) → ℝ) (f : (X × S × T) → (X × S × T)) (φ : (X × S × T) → (X × T × S)) (hφ : Function.Injective φ) (a : (X × S × T)) :
      law P (fun ω => φ (f ω)) (φ a) = law P f a := by
    unfold law
    congr 1
    ext ω
    simp [hφ.eq_iff]
  have law_comp_notinE4 (P : (X × S × T) → ℝ) (f : (X × S × T) → (X × S × T)) (φ : (X × S × T) → (X × T × S)) (b : (X × T × S)) (hb : ∀ a, φ a ≠ b) :
      law P (fun ω => φ (f ω)) b = 0 := by
    unfold law
    rw [Finset.sum_eq_zero]
    intro ω hω
    simp only [Finset.mem_filter] at hω
    exact absurd hω.2 (hb _)
  have entE4 (P : (X × S × T) → ℝ) (f : (X × S × T) → (X × S × T)) (φ : (X × S × T) → (X × T × S)) (hφ : Function.Injective φ) :
      entropy P (fun ω => φ (f ω)) = entropy P f := by
    unfold entropy
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image φ))]
    · rw [Finset.sum_image (fun x _ y _ h => hφ h)]
      exact Finset.sum_congr rfl (fun a _ => by rw [law_comp_injE4 P f φ hφ a])
    · intro b _ hb
      have : ∀ a, φ a ≠ b := fun a ha => hb (Finset.mem_image.2 ⟨a, Finset.mem_univ _, ha⟩)
      rw [law_comp_notinE4 P f φ b this]; simp
  obtain ⟨e, he⟩ := hZ
  have hinjT : mutualInfo P (rep e) taskT = mutualInfo P inputX taskT :=
    injT P inputX e he taskT
  have hinjS : mutualInfo P (rep e) signalS = mutualInfo P inputX signalS :=
    injS P inputX e he signalS
  have hsupeq : mutualInfo P (rep Fsup) taskT = mutualInfo P inputX taskT :=
    le_antisymm (dpiT P hP inputX Fsup taskT) (hinjT ▸ hsup e)
  have hsignal : mutualInfo P inputX signalS ≤ mutualInfo P (rep Fsslmin) signalS := hinjS ▸ hsslmin.1 e
  have hA := cmiB P hP (rep Fsslmin) taskT signalS
  have hB := cmiC P hP inputX signalS (fun ω => (rep Fsslmin ω, taskT ω))
  have hC := hε.2
  unfold condMutualInfo at hA hB hC
  have e1 : entropy P (fun ω => (taskT ω, signalS ω)) = entropy P (fun ω => (signalS ω, taskT ω)) :=
    entE0 P (fun ω => (signalS ω, taskT ω)) (fun p : S × T => (p.2, p.1))
      (fun p q h => by simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1)
  have e2 : entropy P (fun ω => (signalS ω, rep Fsslmin ω, taskT ω)) =
      entropy P (fun ω => (rep Fsslmin ω, taskT ω, signalS ω)) :=
    entE1 P (fun ω => (rep Fsslmin ω, taskT ω, signalS ω)) (fun p : Zs × T × S => (p.2.2, p.1, p.2.1))
      (fun p q h => by simp only [Prod.mk.injEq] at h; exact Prod.ext h.2.1 (Prod.ext h.2.2 h.1))
  have e3 : entropy P (fun ω => (inputX ω, rep Fsslmin ω, taskT ω)) =
      entropy P (fun ω => (inputX ω, taskT ω)) :=
    entE2 P (fun ω => (inputX ω, taskT ω)) (fun p : X × T => (p.1, Fsslmin p.1, p.2))
      (fun p q h => by simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 h.2.2)
  have e4 : entropy P (fun ω => (inputX ω, signalS ω, rep Fsslmin ω, taskT ω)) =
      entropy P (fun ω => (inputX ω, signalS ω, taskT ω)) :=
    entE3 P (fun ω => (inputX ω, signalS ω, taskT ω))
      (fun p : X × S × T => (p.1, p.2.1, Fsslmin p.1, p.2.2))
      (fun p q h => by simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2.2))
  have e5 : entropy P (fun ω => (inputX ω, taskT ω, signalS ω)) =
      entropy P (fun ω => (inputX ω, signalS ω, taskT ω)) :=
    entE4 P (fun ω => (inputX ω, signalS ω, taskT ω))
      (fun p : X × S × T => (p.1, p.2.2, p.2.1))
      (fun p q h => by simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 (Prod.ext h.2.2 h.2.1))
  rw [e1] at hA hC; rw [e2, e3, e4] at hB; rw [e5] at hC
  have hXT : mutualInfo P inputX taskT = entropy P inputX + entropy P taskT -
      entropy P (fun ω => (inputX ω, taskT ω)) := rfl
  have hXS : mutualInfo P inputX signalS = entropy P inputX + entropy P signalS -
      entropy P (fun ω => (inputX ω, signalS ω)) := rfl
  have hFS : mutualInfo P (rep Fsslmin) signalS = entropy P (rep Fsslmin) + entropy P signalS -
      entropy P (fun ω => (rep Fsslmin ω, signalS ω)) := rfl
  have hloss : mutualInfo P inputX taskT - ε ≤ mutualInfo P (rep Fsslmin) taskT := by
    unfold mutualInfo at hsignal ⊢
    linarith only [hA, hB, hC, hsignal, hXT]

  refine ⟨hsupeq.symm, le_antisymm (hsupmin.1 _) (hsup _), hsupmin.1 _, ?_, hloss⟩
  let posterior (x : X) (s : S) : ℝ :=
    law P (fun ω => (inputX ω, signalS ω)) (x, s) / law P inputX x
  let chooseInput (v : Set.range posterior) : X := v.property.choose
  let C (x : X) : Zs := e (chooseInput ⟨posterior x, x, rfl⟩)
  have hCfiber (x y : X) : C x = C y ↔ posterior x = posterior y := by
    constructor
    · intro h
      have hr := congrArg posterior (he h)
      have hx : posterior (chooseInput ⟨posterior x, x, rfl⟩) = posterior x :=
        (show ∃ i, posterior i = posterior x from ⟨x, rfl⟩).choose_spec
      have hy : posterior (chooseInput ⟨posterior y, y, rfl⟩) = posterior y :=
        (show ∃ i, posterior i = posterior y from ⟨y, rfl⟩).choose_spec
      exact hx.symm.trans (hr.trans hy)
    · intro h
      exact congrArg (fun v => e (chooseInput v)) (Subtype.ext h)
  have fiberEquality (A : Finset X) (w : X → ℝ) (s : S)
      (hw : ∀ x ∈ A, 0 ≤ w x) (hw1 : ∑ x ∈ A, w x = 1)
      (hq : ∀ x ∈ A, 0 ≤ posterior x s) :
      Real.negMulLog (∑ x ∈ A, w x * posterior x s) =
        ∑ x ∈ A, w x * Real.negMulLog (posterior x s) ↔
      ∀ ⦃x⦄, x ∈ A → w x ≠ 0 → ∀ ⦃y⦄, y ∈ A → w y ≠ 0 →
        posterior x s = posterior y s := by
    exact Real.strictConcaveOn_negMulLog.map_sum_eq_iff_of_nonneg hw hw1 hq
  let p := law P inputX
  let j := law P (fun ω => (inputX ω, signalS ω))
  let A (F : X → Zs) z := Finset.univ.filter (fun x => F x = z)
  let m (F : X → Zs) z := ∑ x ∈ A F z, p x
  let n (F : X → Zs) z s := ∑ x ∈ A F z, j (x,s)
  have pj (x : X) : ∑ s, j (x,s) = p x := by
    unfold j p law
    rw [← Finset.sum_fiberwise (Finset.univ.filter (fun ω : X × S × T => inputX ω = x)) signalS P]
    apply Finset.sum_congr rfl
    intro s _
    congr 1
    ext ω
    simp [Finset.filter_filter]
  have jp (x : X) (s : S) : 0 ≤ j (x,s) := Finset.sum_nonneg fun ω _ => hP.1 ω
  have pp (x : X) : 0 ≤ p x := Finset.sum_nonneg fun ω _ => hP.1 ω
  have split (F : X → Zs) z : law P (rep F) z = m F z := by
    unfold m p law A
    rw [← Finset.sum_fiberwise (Finset.univ.filter (fun ω : X × S × T => rep F ω = z)) inputX P]
    conv_rhs => rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : F x = z
    · rw [if_pos hx]
      congr 1
      ext ω
      simp only [rep, inputX] <;> grind
    · rw [if_neg hx]
      apply Finset.sum_eq_zero
      intro ω hω
      obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hω
      exact (hx (h₂ ▸ (Finset.mem_filter.mp h₁).2)).elim
  have splitJ (F : X → Zs) z s : law P (fun ω => (rep F ω, signalS ω)) (z,s) = n F z s := by
    unfold n j law A
    rw [← Finset.sum_fiberwise (Finset.univ.filter (fun ω : X × S × T => (rep F ω, signalS ω) = (z,s))) inputX P]
    conv_rhs => rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : F x = z
    · rw [if_pos hx]
      congr 1
      ext ω
      simp [Finset.filter_filter, rep, inputX] <;> grind
    · rw [if_neg hx]
      apply Finset.sum_eq_zero
      intro ω hω
      simp [rep, inputX] at hω
      grind
  have jq x s : j (x,s) = p x * posterior x s := by
    change j (x,s) = p x * (j (x,s) / p x)
    by_cases hx : p x = 0
    · have h := Finset.single_le_sum (s := Finset.univ) (f := fun t => j (x,t))
          (fun i _ => jp x i) (Finset.mem_univ s)
      rw [pj, hx] at h
      simp [hx, le_antisymm h (jp x s)]
    · field_simp <;> ring
  have nm (F : X → Zs) z : ∑ s, n F z s = m F z := by
    unfold n m
    rw [Finset.sum_comm]
    simp_rw [pj]
  let q (F : X → Zs) z s := n F z s / m F z
  have nn (F : X → Zs) z s : 0 ≤ n F z s := Finset.sum_nonneg fun x _ => jp x s
  have mm (F : X → Zs) z : 0 ≤ m F z := Finset.sum_nonneg fun x _ => pp x
  have nq (F : X → Zs) z s : n F z s = m F z * q F z s := by
    unfold q
    by_cases hz : m F z = 0
    · have h := Finset.single_le_sum (s := Finset.univ) (f := n F z)
          (fun i _ => nn F z i) (Finset.mem_univ s)
      rw [nm, hz] at h
      simp [hz, le_antisymm h (nn F z s)]
    · field_simp <;> ring
  have miFormula (F : X → Zs) : mutualInfo P (rep F) signalS =
      entropy P signalS - ∑ z, ∑ s, m F z * Real.negMulLog (q F z s) := by
    have row z : ∑ s, Real.negMulLog (n F z s) =
        Real.negMulLog (m F z) + ∑ s, m F z * Real.negMulLog (q F z s) := by
      simp_rw [nq F z, Real.negMulLog_mul]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul]
      by_cases hz : m F z = 0
      · simp [hz]
      · simp only [q, ← Finset.sum_div, nm, div_self hz, one_mul]
    unfold mutualInfo
    simp only [entropy, Fintype.sum_prod_type, split, splitJ, row, Finset.sum_add_distrib]
    ring
  let gap (F : X → Zs) z s := m F z * Real.negMulLog (q F z s) -
    ∑ x ∈ A F z, p x * Real.negMulLog (posterior x s)
  have gapSpec (F : X → Zs) z s : 0 ≤ gap F z s ∧
      (gap F z s = 0 ↔ ∀ x ∈ A F z, p x ≠ 0 → ∀ y ∈ A F z, p y ≠ 0 →
        posterior x s = posterior y s) := by
    let B := A F z
    have px x (hx : x ∈ B) : p x ≤ m F z := Finset.single_le_sum (fun i _ => pp i) hx
    by_cases hz : m F z = 0
    · have h0 x (hx : x ∈ B) := le_antisymm ((px x hx).trans_eq hz) (pp x)
      have hgap : gap F z s = 0 := by
        unfold gap
        rw [hz, zero_mul, Finset.sum_eq_zero (fun x hx => by rw [h0 x hx, zero_mul]), sub_zero]
      exact ⟨hgap.ge, fun _ x hx hp => (hp (h0 x hx)).elim, fun _ => hgap⟩
    have hm := lt_of_le_of_ne (mm F z) (Ne.symm hz)
    let w x := p x / m F z
    have w0 x (_ : x ∈ B) : 0 ≤ w x := div_nonneg (pp x) hm.le
    have w1 : ∑ x ∈ B, w x = 1 := by
      unfold w
      rw [← Finset.sum_div]
      exact div_self hz
    have q0 x (_ : x ∈ B) : 0 ≤ posterior x s := div_nonneg (jp x s) (pp x)
    have avg : ∑ x ∈ B, w x * posterior x s = q F z s := by
      unfold q n
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro x _
      rw [jq]
      dsimp [w]
      ring
    have scale : gap F z s = m F z * (Real.negMulLog (∑ x ∈ B, w x * posterior x s) -
        ∑ x ∈ B, w x * Real.negMulLog (posterior x s)) := by
      rw [avg, mul_sub, Finset.mul_sum]
      unfold gap
      congr 1
      apply Finset.sum_congr rfl
      intro x _
      unfold w
      field_simp <;> ring
    have hj := Real.strictConcaveOn_negMulLog.concaveOn.le_map_sum w0 w1 q0
    change ∑ x ∈ B, w x * Real.negMulLog (posterior x s) ≤
      Real.negMulLog (∑ x ∈ B, w x * posterior x s) at hj
    rw [scale]
    refine ⟨mul_nonneg hm.le (sub_nonneg.mpr hj), ?_⟩
    rw [mul_eq_zero, or_iff_right hz, sub_eq_zero, fiberEquality B w s w0 w1 q0]
    constructor
    · intro h x hx hpx y hy hpy
      exact h hx (div_ne_zero hpx hz) hy (div_ne_zero hpy hz)
    · intro h x hx hwx y hy hwy
      exact h x hx (fun hp => hwx (by simp [w,hp])) y hy (fun hp => hwy (by simp [w,hp]))
  let totalGap (F : X → Zs) := ∑ z, ∑ s, gap F z s
  let base := entropy P signalS - ∑ x, ∑ s, p x * Real.negMulLog (posterior x s)
  have total (F : X → Zs) : mutualInfo P (rep F) signalS = base - totalGap F := by
    have regroup : ∑ z, ∑ s, ∑ x ∈ A F z, p x * Real.negMulLog (posterior x s) =
        ∑ x, ∑ s, p x * Real.negMulLog (posterior x s) := by
      conv_lhs => arg 2; ext z; rw [Finset.sum_comm]
      exact Finset.sum_fiberwise Finset.univ F _
    rw [miFormula]
    unfold base totalGap gap
    simp_rw [Finset.sum_sub_distrib]
    rw [regroup]
    ring
  let constOn (F : X → Zs) := ∀ x y, p x ≠ 0 → p y ≠ 0 → F x = F y → posterior x = posterior y
  have zeroCrit (F : X → Zs) : totalGap F = 0 ↔ constOn F := by
    have h1 z : (∑ s, gap F z s) = 0 ↔ ∀ s, gap F z s = 0 := by
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun s _ => (gapSpec F z s).1)]
      simp
    have h2 : (∑ z, ∑ s, gap F z s) = 0 ↔ ∀ z, (∑ s, gap F z s) = 0 := by
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun z _ => Finset.sum_nonneg (fun s _ => (gapSpec F z s).1))]
      simp
    change (∑ z, ∑ s, gap F z s) = 0 ↔ _
    rw [h2]
    constructor
    · intro h x y hx hy hxy
      funext s
      exact (gapSpec F (F y) s).2.mp ((h1 _).mp (h _) s) x (by simp [A,hxy]) hx y (by simp [A]) hy
    · intro h z
      apply (h1 _).mpr
      intro s
      apply (gapSpec F z s).2.mpr
      intro x hx hp y hy hq
      exact congrFun (h x y hp hq ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)) s
  have e0 := (zeroCrit e).mpr (fun x y _ _ h => congrArg posterior (he h))
  have allgap F : 0 ≤ totalGap F := Finset.sum_nonneg fun z _ => Finset.sum_nonneg fun s _ => (gapSpec F z s).1
  have suff (F : X → Zs) : IsSslRep P F ↔ constOn F := by
    constructor
    · intro h
      apply (zeroCrit _).mp
      refine le_antisymm ?_ (allgap F)
      have bound := h e
      rw [total e, total F, e0] at bound
      linarith only [bound]
    · intro h G
      rw [total G, total F, (zeroCrit F).mpr h, sub_zero]
      exact sub_le_self _ (allgap _)
  have hCs : IsSslRep P C := (suff C).mpr (fun x y _ _ h => (hCfiber x y).mp h)
  have hH : entropy P (rep Fsslmin) ≤ entropy P (rep C) := by
    have a := hsslmin.2 C hCs
    have b := hCs Fsslmin
    unfold condEntropy at a
    unfold mutualInfo at b
    linarith only [a,b]
  have pointPos (ω : X × S × T) (h : P ω ≠ 0) : p ω.1 ≠ 0 :=
    (lt_of_lt_of_le (lt_of_le_of_ne (hP.1 ω) h.symm)
      (Finset.single_le_sum (f := P) (fun i _ => hP.1 i) (Finset.mem_filter.mpr ⟨Finset.mem_univ ω, rfl⟩ : ω ∈ Finset.univ.filter (fun i => inputX i = ω.1)))).ne'
  have coarsen (F : X → Zs) (hF : IsSslRep P F) (ω υ : X × S × T)
      (ho : P ω ≠ 0) (hu : P υ ≠ 0) (eq : rep F ω = rep F υ) : rep C ω = rep C υ :=
    (hCfiber _ _).mpr ((suff F).mp hF _ _ (pointPos ω ho) (pointPos υ hu) eq)
  have monoeeA2 (f g : X × S × T → Zs)
      (h : ∀ ω υ, P ω ≠ 0 → P υ ≠ 0 → f ω = f υ → g ω = g υ) :
      entropy P g ≤ entropy P f := by
    rw [eeA2 P g, eeA2 P f, neg_le_neg_iff]
    apply Finset.sum_le_sum
    intro ω _
    by_cases hp : P ω = 0
    · simp [hp]
    refine mul_le_mul_of_nonneg_left ?_ (hP.1 ω)
    have hf : 0 < law P f (f ω) := lt_of_lt_of_le (lt_of_le_of_ne (hP.1 ω) (Ne.symm hp))
      (Finset.single_le_sum (f := P) (fun i _ => hP.1 i) (by simp : ω ∈ Finset.univ.filter (fun i => f i = f ω)))
    apply Real.log_le_log hf
    unfold law
    simp only [Finset.sum_filter]
    apply Finset.sum_le_sum
    intro υ _
    by_cases hv : P υ = 0
    · simp [hv]
    by_cases heq : f υ = f ω
    · simp [heq, h υ ω hv hp heq]
    · rw [if_neg heq]
      split_ifs <;> first | exact hP.1 υ | exact le_rfl
  have sum_lawJT (P : (X × S × T) → ℝ) (f : (X × S × T) → (Zs × T)) (φ : (Zs × T) → ℝ) :
      ∑ a, law P f a * φ a = ∑ ω, P ω * φ (f ω) := by
    unfold law
    simp_rw [Finset.sum_mul]
    rw [← Finset.sum_fiberwise Finset.univ f (fun ω => P ω * φ (f ω))]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun ω hω => ?_))
    simp only [Finset.mem_filter] at hω
    rw [hω.2]
  have eeJT (P : (X × S × T) → ℝ) (f : (X × S × T) → (Zs × T)) :
      entropy P f = -∑ ω, P ω * Real.log (law P f (f ω)) := by
    unfold entropy
    have := sum_lawJT P f (fun a => Real.log (law P f a))
    rw [← this, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Real.negMulLog]; ring
  have monoeeJT (f g : X × S × T → Zs × T)
      (h : ∀ ω υ, P ω ≠ 0 → P υ ≠ 0 → f ω = f υ → g ω = g υ) :
      entropy P g ≤ entropy P f := by
    rw [eeJT P g, eeJT P f, neg_le_neg_iff]
    apply Finset.sum_le_sum
    intro ω _
    by_cases hp : P ω = 0
    · simp [hp]
    refine mul_le_mul_of_nonneg_left ?_ (hP.1 ω)
    have hf : 0 < law P f (f ω) := lt_of_lt_of_le (lt_of_le_of_ne (hP.1 ω) (Ne.symm hp))
      (Finset.single_le_sum (f := P) (fun i _ => hP.1 i) (by simp : ω ∈ Finset.univ.filter (fun i => f i = f ω)))
    apply Real.log_le_log hf
    unfold law
    simp only [Finset.sum_filter]
    apply Finset.sum_le_sum
    intro υ _
    by_cases hv : P υ = 0
    · simp [hv]
    by_cases heq : f υ = f ω
    · simp [heq, h υ ω hv hp heq]
    · rw [if_neg heq]
      split_ifs <;> first | exact hP.1 υ | exact le_rfl
  have jointMono := monoeeJT (fun ω => (rep Fsslmin ω, taskT ω)) (fun ω => (rep C ω, taskT ω))
    (fun ω υ ho hu eq => Prod.ext (coarsen Fsslmin hsslmin.1 ω υ ho hu (congrArg Prod.fst eq)) (Prod.mk.inj eq).2)
  have hMC : mutualInfo P (rep Fsslmin) taskT ≤ mutualInfo P (rep C) taskT := by
    unfold mutualInfo
    linarith only [hH, jointMono]
  apply hMC.trans
  let tag (x : X) := (Fssl x, decide (p x ≠ 0))
  let pick (v : Set.range tag) : X := v.property.choose
  let r (x : X) := pick ⟨tag x, x, rfl⟩
  have rt x : tag (r x) = tag x := (show ∃ y, tag y = tag x from ⟨x,rfl⟩).choose_spec
  have rSpec x : Fssl (r x) = Fssl x ∧ (p x ≠ 0 → p (r x) ≠ 0) := by
    refine ⟨congrArg Prod.fst (rt x), ?_⟩
    intro hx
    have h : decide (p (r x) ≠ 0) = decide (p x ≠ 0) := congrArg Prod.snd (rt x)
    simpa [hx] using h
  have rEq x y (hx : p x ≠ 0) (hy : p y ≠ 0) (heq : Fssl x = Fssl y) : r x = r y := by
    apply congrArg pick
    apply Subtype.ext
    change tag x = tag y
    simp [tag,hx,hy,heq]
  let f : X × S × T → X := fun ω => r ω.1
  have eqC ω (ho : P ω ≠ 0) : C (f ω) = rep C ω :=
    (hCfiber _ _).mpr ((suff Fssl).mp hssl _ _ ((rSpec _).2 (pointPos ω ho)) (pointPos ω ho) (rSpec _).1)
  have d := dpiT P hP f C taskT
  rw [← injT P f e he taskT] at d
  have a := monoeeA2 (fun ω => C (f ω)) (rep C)
    (fun ω υ ho hu eq => (eqC ω ho).symm.trans (eq.trans (eqC υ hu)))
  have b := monoeeJT (fun ω => (rep C ω, taskT ω)) (fun ω => (C (f ω), taskT ω))
    (fun ω υ ho hu eq => by rw [eqC ω ho, eqC υ hu]; exact eq)
  have a' := monoeeA2 (rep Fssl) (fun ω => e (f ω))
    (fun ω υ ho hu eq => congrArg e (rEq _ _ (pointPos ω ho) (pointPos υ hu) eq))
  have b' := monoeeJT (fun ω => (e (f ω), taskT ω)) (fun ω => (rep Fssl ω, taskT ω))
    (fun ω υ _ _ eq => Prod.ext ((rSpec ω.1).1.symm.trans
      ((congrArg Fssl (he (congrArg Prod.fst eq))).trans (rSpec υ.1).1)) (Prod.mk.inj eq).2)
  unfold mutualInfo at d ⊢
  linarith only [a,b,a',b',d]

end SSLMultiView
