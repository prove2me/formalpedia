-- Prove2me | solution 1 for Formalism.L2.G.Pend.algebraMap_facS
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T01:48:29.65502+00:00
-- url     : https://prove2.me/submissions/7e513b24-8820-4b23-8376-8083e74d29df

import Definitions.hex_76.hex_c7.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DelEquiv
import Definitions.hex_47.hex_d8.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_SuccMulSuccSubOneDivSucc
import Mathlib.Tactic
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
set_option maxHeartbeats 1000000

section
open Formalism.L2.G.Pend MvPolynomial

theorem aux_facS {σ : Type} [Fintype σ] [DecidableEq σ] {S : Type} [CommRing S] (n : σ →₀ ℕ) :
    Formalism.L2.G.Pend.facS S n = ∏ x, ((n x).factorial : S) := by
  unfold Formalism.L2.G.Pend.facS
  refine Finset.prod_subset (Finset.subset_univ _) (fun x _ hx => ?_)
  rw [Finsupp.notMem_support_iff.1 hx, Nat.factorial_zero, Nat.cast_one]

theorem aux_facS_add {σ : Type} [Fintype σ] [DecidableEq σ] {S : Type} [CommRing S] (n : σ →₀ ℕ) (y : σ) :
    Formalism.L2.G.Pend.facS S (n + Finsupp.single y 1) = Formalism.L2.G.Pend.facS S n * ((n y : S) + 1) := by
  rw [aux_facS, aux_facS, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ y),
    ← Finset.mul_prod_erase Finset.univ (fun x => ((n x).factorial : S)) (Finset.mem_univ y)]
  have h : ∏ x ∈ Finset.univ.erase y, (((n + Finsupp.single y 1 : σ →₀ ℕ) x).factorial : S) = ∏ x ∈ Finset.univ.erase y, ((n x).factorial : S) := by
    refine Finset.prod_congr rfl (fun x hx => ?_)
    rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (Finset.mem_erase.1 hx).1, add_zero]
  rw [h, Finsupp.add_apply, Finsupp.single_eq_same, Nat.factorial_succ]
  push_cast; ring

theorem aux_apC {σ : Type} [Fintype σ] [DecidableEq σ] {S : Type} [CommRing S] (a : S) (F : MvPolynomial σ S) :
    Formalism.L2.G.Pend.ap (C a) F = coeff 0 F * a := by
  rw [Formalism.L2.G.Pend.ap_eq (C a) F {0} (by
    intro m hm
    rw [mem_support_iff, coeff_C] at hm
    rw [Finset.mem_singleton]
    by_contra h
    exact hm (if_neg (Ne.symm h)))]
  rw [Finset.sum_singleton, coeff_C, if_pos rfl]
  have : Formalism.L2.G.Pend.facS S (0 : σ →₀ ℕ) = 1 := by simp [Formalism.L2.G.Pend.facS]
  rw [this, one_mul]

theorem aux_apX {σ : Type} [Fintype σ] [DecidableEq σ] {S : Type} [CommRing S] (P F : MvPolynomial σ S) (y : σ) :
    Formalism.L2.G.Pend.ap (P * X y) F = Formalism.L2.G.Pend.ap P (pderiv y F) := by
  unfold Formalism.L2.G.Pend.ap
  rw [support_mul_X, Finset.sum_map]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  simp only [addRightEmbedding_apply]
  rw [aux_facS_add, coeff_mul_X, coeff_pderiv]
  ring

theorem aux_apR_add {σ : Type} [Fintype σ] [DecidableEq σ] {S : Type} [CommRing S] (P F G : MvPolynomial σ S) :
    Formalism.L2.G.Pend.ap P (F + G) = Formalism.L2.G.Pend.ap P F + Formalism.L2.G.Pend.ap P G := by
  unfold Formalism.L2.G.Pend.ap
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun n _ => by rw [coeff_add]; ring)

theorem aux_apR_C {σ : Type} [Fintype σ] [DecidableEq σ] {S : Type} [CommRing S] (P F : MvPolynomial σ S) (c : S) :
    Formalism.L2.G.Pend.ap P (C c * F) = c * Formalism.L2.G.Pend.ap P F := by
  unfold Formalism.L2.G.Pend.ap
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun n _ => by rw [coeff_C_mul]; ring)

theorem aux_apL_C {σ : Type} [Fintype σ] [DecidableEq σ] {S : Type} [CommRing S] (P F : MvPolynomial σ S) (c : S) :
    Formalism.L2.G.Pend.ap (C c * P) F = c * Formalism.L2.G.Pend.ap P F := by
  rw [Formalism.L2.G.Pend.ap_eq (C c * P) F P.support (by
    intro m hm
    rw [mem_support_iff, coeff_C_mul] at hm
    rw [mem_support_iff]; intro h; exact hm (by rw [h, mul_zero]))]
  unfold Formalism.L2.G.Pend.ap
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun n _ => by rw [coeff_C_mul]; ring)

theorem aux_apL_sum {σ : Type} [Fintype σ] [DecidableEq σ] {S : Type} [CommRing S] {ι : Type} (s : Finset ι) (P : ι → MvPolynomial σ S) (F : MvPolynomial σ S) :
    Formalism.L2.G.Pend.ap (∑ i ∈ s, P i) F = ∑ i ∈ s, Formalism.L2.G.Pend.ap (P i) F :=
  map_sum (Formalism.L2.G.Pend.apHom F) P s

theorem aux_apR_sum {σ : Type} [Fintype σ] [DecidableEq σ] {S : Type} [CommRing S] {ι : Type} (s : Finset ι) (P : MvPolynomial σ S) (F : ι → MvPolynomial σ S) :
    Formalism.L2.G.Pend.ap P (∑ i ∈ s, F i) = ∑ i ∈ s, Formalism.L2.G.Pend.ap P (F i) := by
  let h : MvPolynomial σ S →+ S := AddMonoidHom.mk' (fun F => Formalism.L2.G.Pend.ap P F) (aux_apR_add P)
  exact map_sum h F s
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
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
open MvPolynomial
variable {σ : Type} [Fintype σ] [DecidableEq σ] {S : Type} [CommRing S] {K : Type} [Field K] [Algebra K S]
variable (Lk : σ → σ → K)
theorem _root_.solution (n : σ →₀ ℕ) : algebraMap K S (facS K n) = facS S n  := by
  unfold Formalism.L2.G.Pend.facS
  rw [map_prod]
  exact Finset.prod_congr rfl (fun x _ => map_natCast _ _)

