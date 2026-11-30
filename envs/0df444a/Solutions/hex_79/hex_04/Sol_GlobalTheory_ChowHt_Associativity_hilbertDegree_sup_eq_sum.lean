-- Prove2me | solution 1 for GlobalTheory.ChowHt.Associativity.hilbertDegree_sup_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T04:57:55.472547+00:00
-- url     : https://prove2.me/submissions/5674d52a-7e73-4b75-8a56-69dc7d0c906e

import Mathlib
import Definitions.hex_bb.hex_20.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsMultiHomogeneousFixFirstBlock_b3ed944b577456bc
import Definitions.hex_c3.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertDegreeEqSumOverComponents
import Theorems.hex_81.hex_ae.Thm_GlobalTheory_ChowHt_Associativity_lenAt_of_isPrime
import Theorems.hex_b8.hex_cf.Thm_GlobalTheory_ChowHt_Associativity_ringKrullDim_quotient_add_one_le
import Theorems.hex_28.hex_b3.Thm_GlobalTheory_ChowHt_Associativity_coeff_idealHilbertPoly_eq_sum
import Theorems.hex_8b.hex_85.Thm_GlobalTheory_ChowHt_cast_projCycle_apply
import Theorems.hex_b5.hex_78.Thm_GlobalTheory_ChowHt_isHomogeneous_hyperplaneForm
import Theorems.hex_34.hex_29.Thm_GlobalTheory_ChowHt_mem_support_projCycle
import Theorems.hex_56.hex_41.Thm_GlobalTheory_cast_hilbertDegree_of_degree_eq
import Theorems.hex_39.hex_e7.Thm_GlobalTheory_coeff_sub_comp_X_sub_C
import Theorems.hex_0e.hex_2c.Thm_GlobalTheory_degree_idealHilbertPoly_eq_of_isPrime
import Theorems.hex_3b.hex_da.Thm_GlobalTheory_exists_ringKrullDim_quotient_mvPolynomial_eq_nat
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_idealHilbertPoly_sup_of_isPrime
import Theorems.hex_a4.hex_a9.Thm_GlobalTheory_isHomogeneous_of_mem_minimalPrimes
import Theorems.hex_5c.hex_31.Thm_GlobalTheory_isHomogeneous_sup_span_singleton
import Theorems.hex_1a.hex_17.Thm_GlobalTheory_quotientMapCSupSpanLinFormEquiv_mk
import Theorems.hex_58.hex_27.Thm_GlobalTheory_quotientSpanLinFormEquiv_mk
import Theorems.hex_4f.hex_7f.Thm_GlobalTheory_ringKrullDim_quotient_add_one_of_mem_minimalPrimes_sup
import Theorems.hex_e0.hex_b5.Thm_GlobalTheory_ringKrullDim_quotient_le_zero_of_forall_X_mem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.quotientMapCSupSpanLinFormEquiv_mk
attribute [local simp] GlobalTheory.quotientSpanLinFormEquiv_mk



set_option autoImplicit false
set_option autoImplicit false
open MvPolynomial GlobalTheory.ChowHt
attribute [local instance] MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.ChowHt GlobalTheory.ChowHt.Associativity
namespace GlobalTheory.ChowHt.Associativity
theorem _root_.solution :
    ∀ {k : Type} [Field k] {N e : ℕ} {P : Ideal (MvPolynomial (Fin N) k)},
    P.IsHomogeneous (homogeneousSubmodule (Fin N) k) → P.IsPrime →
    ringKrullDim (MvPolynomial (Fin N) k ⧸ P) = (e + 1 + 1 : ℕ) →
    ∀ {u : Fin N → k}, hyperplaneForm u ∉ P →
    GlobalTheory.hilbertDegree (P ⊔ Ideal.span {hyperplaneForm u}) =
      (hyperplaneSection P u).sum (fun Q m => m * GlobalTheory.hilbertDegree Q) := by
  intro k _ N e P hP hp he u hu
  haveI := hp
  set J := P ⊔ Ideal.span {hyperplaneForm u} with hJdef
  have hℓ := isHomogeneous_hyperplaneForm u
  have hJ : J.IsHomogeneous (homogeneousSubmodule (Fin N) k) :=
    isHomogeneous_sup_span_singleton hP hℓ
  have hPJ : P < J := lt_of_le_of_ne le_sup_left fun h => hu (by
    rw [h]; exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))

  have hd : ringKrullDim (MvPolynomial (Fin N) k ⧸ J) ≤ (e + 1 : ℕ) := by
    by_cases htop : J = ⊤
    · rw [htop, ringKrullDim_eq_bot_of_subsingleton]
      exact bot_le
    · obtain ⟨δ, hδ⟩ := exists_ringKrullDim_quotient_mvPolynomial_eq_nat htop
      have h1 := ringKrullDim_quotient_add_one_le hPJ
      rw [he, hδ] at h1
      have h2 : δ + 1 ≤ e + 1 + 1 := by exact_mod_cast h1
      rw [hδ]
      exact_mod_cast (by omega : δ ≤ e + 1)

  have hmin : ∀ Q ∈ J.minimalPrimes, ringKrullDim (MvPolynomial (Fin N) k ⧸ Q) = (e + 1 : ℕ) := by
    intro Q hQ
    haveI : Q.IsPrime := hQ.1.1
    have h1 := ringKrullDim_quotient_add_one_of_mem_minimalPrimes_sup k hu hQ
    rw [he] at h1
    obtain ⟨δ, hδ⟩ := exists_ringKrullDim_quotient_mvPolynomial_eq_nat (Ideal.IsPrime.ne_top ‹Q.IsPrime›)
    rw [hδ] at h1 ⊢
    have h2 : δ + 1 = e + 1 + 1 := by exact_mod_cast h1
    obtain rfl : δ = e + 1 := by omega
    rfl
  have hsupp : ∀ Q, Q ∈ (hyperplaneSection P u).support ↔ Q ∈ J.minimalPrimes := by
    intro Q
    rw [hyperplaneSection, mem_support_projCycle]
    refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
    by_contra hX
    push Not at hX
    have h1 := ringKrullDim_quotient_le_zero_of_forall_X_mem hX
    rw [hmin Q h] at h1
    exact absurd h1 (by exact_mod_cast (by omega : ¬ (e + 1 ≤ 0)))
  have key := coeff_idealHilbertPoly_eq_sum hd (hyperplaneSection P u).support
    (fun Q hQ => ⟨(hsupp Q).1 hQ, hmin Q ((hsupp Q).1 hQ)⟩)
    (fun Q hQ _ => (hsupp Q).2 hQ) J hJ le_rfl

  have hPdeg : (idealHilbertPoly P).degree = ((e + 1 : ℕ) : WithBot ℕ) :=
    degree_idealHilbertPoly_eq_of_isPrime hP he
  have hH := idealHilbertPoly_sup_of_isPrime hP hℓ hu
  have hc := coeff_sub_comp_X_sub_C (idealHilbertPoly P) (((1 : ℕ) : ℚ)) e hPdeg.le
  rw [← hH] at hc
  have hJdeg : (idealHilbertPoly J).degree = (e : ℕ) := by
    have hne : (idealHilbertPoly J).coeff e ≠ 0 := by
      rw [hc.2]
      have : (idealHilbertPoly P).coeff (e + 1) ≠ 0 := by
        have h0 : idealHilbertPoly P ≠ 0 := fun h => by
          rw [h, Polynomial.degree_zero] at hPdeg
          exact WithBot.bot_ne_natCast _ hPdeg
        rw [← Polynomial.natDegree_eq_of_degree_eq_some hPdeg]
        exact Polynomial.leadingCoeff_ne_zero.2 h0
      have h1 : ((e : ℚ) + 1) ≠ 0 := by positivity
      simpa using ⟨h1, this⟩
    refine le_antisymm ?_ (Polynomial.le_degree_of_ne_zero hne)
    exact (Polynomial.degree_le_iff_coeff_zero _ _).2 fun m hm =>
      (Polynomial.degree_lt_iff_coeff_zero _ _).1 hc.1 m (by
        have : e < m := by exact_mod_cast hm
        omega)
  have hcast := cast_hilbertDegree_of_degree_eq hJ hJdeg
  have : (GlobalTheory.hilbertDegree J : ℚ) =
      (((hyperplaneSection P u).sum (fun Q m => m * GlobalTheory.hilbertDegree Q) : ℕ) : ℚ) := by
    rw [hcast, key, Finsupp.sum, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun Q hQ => ?_
    have hQm := (hsupp Q).1 hQ
    haveI : Q.IsPrime := hQm.1.1
    have hQh := isHomogeneous_of_mem_minimalPrimes _ hJ hQm
    have hQd := degree_idealHilbertPoly_eq_of_isPrime hQh (hmin Q hQm)
    have hm : lenAt J Q = hyperplaneSection P u Q := by
      have hcomp := mem_support_projCycle.1 hQ
      have h1 := cast_projCycle_apply hcomp
      rw [lenAt_of_isPrime, ← h1, ENat.toNat_coe]
      rfl
    rw [hm]
    push_cast
    rw [cast_hilbertDegree_of_degree_eq hQh hQd]
    ring
  exact_mod_cast this
end GlobalTheory.ChowHt.Associativity
