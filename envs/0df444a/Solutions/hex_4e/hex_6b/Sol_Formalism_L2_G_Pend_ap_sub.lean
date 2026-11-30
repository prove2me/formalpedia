-- Prove2me | solution 1 for Formalism.L2.G.Pend.ap_sub
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T01:48:30.413807+00:00
-- url     : https://prove2.me/submissions/5d1ce13c-546b-4e2f-8196-d3dc044e48e9

import Definitions.hex_76.hex_c7.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DelEquiv
import Definitions.hex_47.hex_d8.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_SuccMulSuccSubOneDivSucc
import Mathlib.Tactic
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
variable {σ : Type} [Fintype σ] [DecidableEq σ] {S : Type} [CommRing S]
variable (L : σ → σ → S)
theorem _root_.solution (P : MvPolynomial σ S) : ∀ F : MvPolynomial σ S, ap P (aeval (linP L) F) = ap (aeval (linT L) P) F  := by
  intro F
  have c0 : ∀ G : MvPolynomial σ S, coeff 0 (aeval (Formalism.L2.G.Pend.linP L) G) = coeff 0 G := by
    intro G
    have h : (constantCoeff : MvPolynomial σ S →+* S).comp (aeval (Formalism.L2.G.Pend.linP L)).toRingHom = constantCoeff := by
      refine MvPolynomial.ringHom_ext (fun a => ?_) (fun x => ?_)
      · simp
      · simp [Formalism.L2.G.Pend.linP]
    have := congrArg (fun f : MvPolynomial σ S →+* S => f G) h
    simpa [constantCoeff_eq] using this
  have chain : ∀ (y : σ) (G : MvPolynomial σ S), pderiv y (aeval (Formalism.L2.G.Pend.linP L) G)
      = ∑ x, C (L x y) * aeval (Formalism.L2.G.Pend.linP L) (pderiv x G) := by
    intro y G
    induction G using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp only [map_add, hp, hq, mul_add, Finset.sum_add_distrib]
    | mul_X p n hp =>
      have dlin : pderiv y (Formalism.L2.G.Pend.linP L n) = C (L n y) := by
        unfold Formalism.L2.G.Pend.linP
        rw [map_sum, Finset.sum_eq_single y]
        · rw [pderiv_C_mul, pderiv_X_self]; simp [MvPolynomial.smul_eq_C_mul]
        · intro b _ hb
          rw [pderiv_C_mul, pderiv_X_of_ne hb]; simp
        · simp
      have rhs : ∀ x, aeval (Formalism.L2.G.Pend.linP L) (pderiv x (p * X n))
          = aeval (Formalism.L2.G.Pend.linP L) (pderiv x p) * Formalism.L2.G.Pend.linP L n
            + (if x = n then aeval (Formalism.L2.G.Pend.linP L) p else 0) := by
        intro x
        rw [pderiv_mul, map_add, map_mul, aeval_X, map_mul]
        congr 1
        by_cases h : x = n
        · subst h; rw [if_pos rfl, pderiv_X_self, map_one, mul_one]
        · rw [if_neg h, pderiv_X_of_ne (Ne.symm h), map_zero, mul_zero]
      rw [map_mul, aeval_X, pderiv_mul, hp, dlin]
      simp only [rhs, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_mul]
      congr 1
      · exact Finset.sum_congr rfl (fun x _ => by ring)
      · ring
  induction P using MvPolynomial.induction_on generalizing F with
  | C a =>
    rw [aux_apC, c0]
    have : aeval (Formalism.L2.G.Pend.linT L) (C a : MvPolynomial σ S) = C a := by simp
    rw [this, aux_apC]
  | add p q hp hq =>
    rw [map_add, Formalism.L2.G.Pend.ap_add_left, Formalism.L2.G.Pend.ap_add_left, hp, hq]
  | mul_X p y hp =>
    rw [aux_apX, chain, aux_apR_sum, map_mul, aeval_X]
    have e : aeval (Formalism.L2.G.Pend.linT L) p * Formalism.L2.G.Pend.linT L y
        = ∑ x, C (L x y) * (aeval (Formalism.L2.G.Pend.linT L) p * X x) := by
      unfold Formalism.L2.G.Pend.linT
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun x _ => by ring)
    rw [e, aux_apL_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [aux_apR_C, aux_apL_C, hp, aux_apX]

