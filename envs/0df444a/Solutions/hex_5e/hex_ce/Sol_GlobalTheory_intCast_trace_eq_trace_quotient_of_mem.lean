-- Prove2me | solution 1 for GlobalTheory.intCast_trace_eq_trace_quotient_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T17:07:11.430768+00:00
-- url     : https://prove2.me/submissions/0c0e51dc-4e3b-459d-b36a-21d71b4fe758

import Mathlib
import Definitions.hex_82.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntCastTraceEqTraceQuotientOfMem
import Theorems.hex_03.hex_2f.Thm_GlobalTheory_intCast_trace_eq_trace_quotSpanNat
import Theorems.hex_a8.hex_d9.Thm_GlobalTheory_free_finite_fst_of_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution (L : Type) [Field L] [NumberField L] (l b : ℕ) [Fact l.Prime]
    (I Q : Ideal (𝓞 L)) (hsup : I ⊔ Q = ⊤) (hmul : I * Q = Ideal.span {((l ^ b : ℕ) : 𝓞 L)})
    [Algebra (ZMod (l ^ b)) (𝓞 L ⧸ I)] (x : 𝓞 L) (hx : x ∈ Q) :
    ((Algebra.trace ℤ (𝓞 L) x : ℤ) : ZMod (l ^ b)) =
      Algebra.trace (ZMod (l ^ b)) (𝓞 L ⧸ I) (Ideal.Quotient.mk I x) := by
  haveI : NeZero (l ^ b) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
  have hnIQ : ((l ^ b : ℕ) : 𝓞 L) ∈ I * Q := by rw [hmul]; exact Ideal.mem_span_singleton_self _
  have hnQ : ((l ^ b : ℕ) : 𝓞 L) ∈ Q := (Ideal.mul_le_inf.trans inf_le_right) hnIQ
  letI instJ : Algebra (ZMod (l ^ b)) (𝓞 L ⧸ Ideal.span {((l ^ b : ℕ) : 𝓞 L)}) :=
    (zmodRingHomOfCastEqZero (l ^ b) (by
      rw [← map_natCast (Ideal.Quotient.mk (Ideal.span {((l ^ b : ℕ) : 𝓞 L)})), Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_span_singleton_self _)).toAlgebra
  letI instQ : Algebra (ZMod (l ^ b)) (𝓞 L ⧸ Q) :=
    (zmodRingHomOfCastEqZero (l ^ b) (by
      rw [← map_natCast (Ideal.Quotient.mk Q), Ideal.Quotient.eq_zero_iff_mem]
      exact hnQ)).toAlgebra
  have hcop : IsCoprime I Q := Ideal.isCoprime_iff_sup_eq.mpr hsup
  let e : (𝓞 L ⧸ Ideal.span {((l ^ b : ℕ) : 𝓞 L)}) ≃+* (𝓞 L ⧸ I) × (𝓞 L ⧸ Q) :=
    (Ideal.quotEquivOfEq hmul.symm).trans (Ideal.quotientMulEquivQuotientProd I Q hcop)
  have he : ∀ y : 𝓞 L, e (Ideal.Quotient.mk (Ideal.span {((l ^ b : ℕ) : 𝓞 L)}) y) = (Ideal.Quotient.mk I y, Ideal.Quotient.mk Q y) := by
    intro y
    refine Prod.ext ?_ ?_ <;>
      simp [e, Ideal.quotientMulEquivQuotientProd_fst, Ideal.quotientMulEquivQuotientProd_snd,
        Ideal.Quotient.factor_mk]
  let eA : (𝓞 L ⧸ Ideal.span {((l ^ b : ℕ) : 𝓞 L)}) ≃ₐ[ZMod (l ^ b)] (𝓞 L ⧸ I) × (𝓞 L ⧸ Q) :=
    AlgEquiv.ofRingEquiv (f := e) (fun r => congrArg (fun f => f r)
      (Subsingleton.elim ((e : (𝓞 L ⧸ Ideal.span {((l ^ b : ℕ) : 𝓞 L)}) →+* _).comp (algebraMap (ZMod (l ^ b)) (𝓞 L ⧸ Ideal.span {((l ^ b : ℕ) : 𝓞 L)})))
        (algebraMap (ZMod (l ^ b)) ((𝓞 L ⧸ I) × (𝓞 L ⧸ Q)))))
  haveI hfreeJ : Module.Free (ZMod (l ^ b)) (𝓞 L ⧸ Ideal.span {((l ^ b : ℕ) : 𝓞 L)}) :=
    Module.Free.of_basis (quotSpanNatBasis (Module.Free.chooseBasis ℤ (𝓞 L)) (l ^ b))
  haveI hfinJ : Module.Finite (ZMod (l ^ b)) (𝓞 L ⧸ Ideal.span {((l ^ b : ℕ) : 𝓞 L)}) :=
    Module.Finite.of_basis (quotSpanNatBasis (Module.Free.chooseBasis ℤ (𝓞 L)) (l ^ b))
  haveI : Module.Free (ZMod (l ^ b)) ((𝓞 L ⧸ I) × (𝓞 L ⧸ Q)) := Module.Free.of_equiv eA.toLinearEquiv
  haveI : Module.Finite (ZMod (l ^ b)) ((𝓞 L ⧸ I) × (𝓞 L ⧸ Q)) := Module.Finite.equiv eA.toLinearEquiv
  obtain ⟨hfI, hfinI⟩ := free_finite_fst_of_prod l b (𝓞 L ⧸ I) (𝓞 L ⧸ Q)
  haveI : Module.Free (ZMod (l ^ b)) ((𝓞 L ⧸ Q) × (𝓞 L ⧸ I)) :=
    Module.Free.of_equiv (LinearEquiv.prodComm (ZMod (l ^ b)) (𝓞 L ⧸ I) (𝓞 L ⧸ Q))
  haveI : Module.Finite (ZMod (l ^ b)) ((𝓞 L ⧸ Q) × (𝓞 L ⧸ I)) :=
    Module.Finite.equiv (LinearEquiv.prodComm (ZMod (l ^ b)) (𝓞 L ⧸ I) (𝓞 L ⧸ Q))
  obtain ⟨hfQ, hfinQ⟩ := free_finite_fst_of_prod l b (𝓞 L ⧸ Q) (𝓞 L ⧸ I)
  rw [intCast_trace_eq_trace_quotSpanNat (l ^ b) x, ← Algebra.trace_eq_of_algEquiv eA]
  have : eA (Ideal.Quotient.mk (Ideal.span {((l ^ b : ℕ) : 𝓞 L)}) x) = (Ideal.Quotient.mk I x, 0) := by
    show e _ = _
    rw [he, Ideal.Quotient.eq_zero_iff_mem.mpr hx]
  rw [this, Algebra.trace_prod_apply, map_zero, add_zero]
end GlobalTheory
