-- Prove2me | solution 1 for Formalism.IndefR.Fock.DeltaPf.fockF_prod
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T07:29:24.391341+00:00
-- url     : https://prove2.me/submissions/ba7539c5-5371-40f5-8d10-4867317d367d

import Definitions.hex_2d.hex_4c.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_DeltaPf
import Definitions.hex_57.hex_06.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_SquareNormIntegralNonneg
import Definitions.hex_f7.hex_f9.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HookBound
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open MvPolynomial Formalism.REAL

section
variable {σ : Type*}

theorem aux_sum_sub {f g : MvPolynomial σ ℂ} {s : Finset (σ →₀ ℕ)} (h : f.support ⊆ s) :
    fockF f g = ∑ m ∈ s, f.coeff m * star (g.coeff m) * ((∏ k ∈ m.support, (m k).factorial : ℕ) : ℂ) := by
  unfold fockF
  refine Finset.sum_subset h (fun m _ hm => ?_)
  rw [MvPolynomial.notMem_support_iff.mp hm, zero_mul, zero_mul]

theorem aux_supp_in {A : Set σ} {P : MvPolynomial σ ℂ} (hP : P ∈ supported ℂ A) {m : σ →₀ ℕ} (hm : m ∈ P.support) :
    ∀ k ∈ m.support, k ∈ A := by
  intro k hk
  rw [mem_supported] at hP
  apply hP
  rw [Finset.mem_coe, mem_vars]
  exact ⟨m, hm, hk⟩

theorem aux_mul_disj {A B : Set σ} (hAB : Disjoint A B) {P Q : MvPolynomial σ ℂ}
    (hP : P ∈ supported ℂ A) (hQ : Q ∈ supported ℂ B) :
    fockF (P * Q) (P * Q) = fockF P P * fockF Q Q := by
  classical
  have dsupp : ∀ a ∈ P.support, ∀ b ∈ Q.support, Disjoint a.support b.support := by
    intro a ha b hb
    rw [Finset.disjoint_left]
    intro k hk hk'
    exact Set.disjoint_left.mp hAB (aux_supp_in hP ha k hk) (aux_supp_in hQ hb k hk')
  have uniq : ∀ a ∈ P.support, ∀ b ∈ Q.support, ∀ a' ∈ P.support, ∀ b' ∈ Q.support, a + b = a' + b' → a = a' ∧ b = b' := by
    intro a ha b hb a' ha' b' hb' e
    have key : a = a' := by
      ext k
      have ek := DFunLike.congr_fun e k
      simp only [Finsupp.add_apply] at ek
      by_cases hk : k ∈ A
      · have hkB : k ∉ B := Set.disjoint_left.mp hAB hk
        have b0 : b k = 0 := by
          by_contra h
          exact hkB (aux_supp_in hQ hb k (Finsupp.mem_support_iff.mpr h))
        have b0' : b' k = 0 := by
          by_contra h
          exact hkB (aux_supp_in hQ hb' k (Finsupp.mem_support_iff.mpr h))
        omega
      · have a0 : a k = 0 := by
          by_contra h
          exact hk (aux_supp_in hP ha k (Finsupp.mem_support_iff.mpr h))
        have a0' : a' k = 0 := by
          by_contra h
          exact hk (aux_supp_in hP ha' k (Finsupp.mem_support_iff.mpr h))
        omega
    exact ⟨key, by rw [key] at e; exact add_left_cancel e⟩
  have inj : Set.InjOn (fun p : (σ →₀ ℕ) × (σ →₀ ℕ) => p.1 + p.2) (P.support ×ˢ Q.support : Finset _) := by
    intro p hp q hq e
    rw [Finset.mem_coe, Finset.mem_product] at hp hq
    obtain ⟨h1, h2⟩ := uniq _ hp.1 _ hp.2 _ hq.1 _ hq.2 e
    exact Prod.ext h1 h2
  have hmul : P * Q = ∑ p ∈ P.support ×ˢ Q.support, monomial (p.1 + p.2) (P.coeff p.1 * Q.coeff p.2) := by
    conv_lhs => rw [P.as_sum, Q.as_sum]
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    exact Finset.sum_congr rfl (fun p _ => by rw [monomial_mul])
  set T := (P.support ×ˢ Q.support).image (fun p => p.1 + p.2) with hT
  have hsub : (P * Q).support ⊆ T := by
    intro m hm
    rw [hT]
    rw [hmul] at hm
    have := support_sum hm
    rw [Finset.mem_biUnion] at this
    obtain ⟨p, hp, h⟩ := this
    have := support_monomial_subset h
    rw [Finset.mem_singleton] at this
    exact Finset.mem_image.mpr ⟨p, hp, this.symm⟩
  have hc : ∀ p ∈ P.support ×ˢ Q.support, (P * Q).coeff (p.1 + p.2) = P.coeff p.1 * Q.coeff p.2 := by
    intro p hp
    rw [hmul, coeff_sum, Finset.sum_eq_single p]
    · rw [coeff_monomial, if_pos rfl]
    · intro q hq hne
      rw [coeff_monomial, if_neg (fun e => hne (inj hq hp e))]
    · intro h; exact absurd hp h
  rw [aux_sum_sub hsub, hT, Finset.sum_image inj]
  unfold fockF
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_congr rfl (fun p hp => ?_)
  rw [hc p hp]
  have hp' := Finset.mem_product.mp hp
  have hd := dsupp _ hp'.1 _ hp'.2
  have hfac : (∏ k ∈ (p.1 + p.2).support, ((p.1 + p.2) k).factorial)
      = (∏ k ∈ p.1.support, (p.1 k).factorial) * (∏ k ∈ p.2.support, (p.2 k).factorial) := by
    rw [Finsupp.support_add_eq hd, Finset.prod_union hd]
    congr 1
    · refine Finset.prod_congr rfl (fun k hk => ?_)
      rw [Finsupp.add_apply, Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp hd hk), add_zero]
    · refine Finset.prod_congr rfl (fun k hk => ?_)
      rw [Finsupp.add_apply, Finsupp.notMem_support_iff.mp (Finset.disjoint_right.mp hd hk), zero_add]
  rw [hfac, star_mul', Nat.cast_mul]
  ring

theorem aux_one : fockF (1 : MvPolynomial σ ℂ) 1 = 1 := by
  classical
  have h : (1 : MvPolynomial σ ℂ).support ⊆ {0} := by
    intro m hm
    have h1 : (1 : MvPolynomial σ ℂ) = monomial 0 1 := rfl
    rw [h1] at hm
    exact support_monomial_subset hm
  rw [aux_sum_sub h, Finset.sum_singleton, coeff_one, if_pos rfl]
  simp
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum
open Formalism Formalism.IndefR Formalism.IndefR.Fock Formalism.IndefR.Fock.DeltaPf
open Formalism.REAL
theorem _root_.solution {ι σ : Type*} (s : Finset ι) (A : ι → Set σ) (hA : Pairwise fun i j => Disjoint (A i) (A j))
    (P : ι → MvPolynomial σ ℂ) (hP : ∀ i, P i ∈ supported ℂ (A i)) :
    fockF (∏ i ∈ s, P i) (∏ i ∈ s, P i) = ∏ i ∈ s, fockF (P i) (P i)  := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.prod_empty, Finset.prod_empty]; exact aux_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, ← ih]
    refine aux_mul_disj (A := A a) (B := ⋃ i ∈ s, A i) ?_ (hP a) ?_
    · rw [Set.disjoint_iUnion₂_right]
      intro i hi
      exact hA (fun e => ha (e ▸ hi))
    · refine Subalgebra.prod_mem _ (fun i hi => ?_)
      exact supported_mono (Set.subset_biUnion_of_mem (u := A) (Finset.mem_coe.mpr hi)) (hP i)

