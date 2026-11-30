-- Prove2me | solution 1 for GlobalTheory.UnitLemma.Swap.half_quot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T06:09:03.393727+00:00
-- url     : https://prove2.me/submissions/a3d97ae4-7f41-4320-9846-430c3eee8fab

import Mathlib
import Definitions.hex_20.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitLemmaGroup
import Definitions.hex_e7.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ValIrreducible
import Definitions.hex_e6.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsLocalRingOfIdem
import Definitions.hex_14.hex_53.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_DualLattice
import Definitions.hex_21.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeightedCountStableLatticesProductDescentGLStatement
import Definitions.hex_11.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeCountAndGramDetSignNormClassStatement
import Definitions.hex_5a.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EtaGramDetEqOneOfSelfDualLatticeStatement
import Definitions.hex_a3.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvolutiveAlgebraProductIdentity
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_constDerivEval_X
import Theorems.hex_61.hex_96.Thm_GlobalTheory_mvEvalAdic_C
import Theorems.hex_65.hex_84.Thm_GlobalTheory_mvEvalAdic_X
import Theorems.hex_c3.hex_ff.Thm_GlobalTheory_mvEvalAdic_coe
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_pderivEval_X
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.constDerivEval_X
attribute [local simp] GlobalTheory.mvEvalAdic_C
attribute [local simp] GlobalTheory.mvEvalAdic_X
attribute [local simp] GlobalTheory.mvEvalAdic_coe
attribute [local simp] GlobalTheory.pderivEval_X



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UnitLemma GlobalTheory.UnitLemma.Swap
open GlobalTheory.UnitLemma GlobalTheory.UnitLemma.Orbit Polynomial
variable {K : UQ}
namespace GlobalTheory.UnitLemma.Swap
theorem _root_.solution (B : InvAlg K) {e f : B.A} (hi : e * e = e) (hef : e + f = 1) (hs : B.σ e = f) :
    Half B e (Ideal.Quotient.mkₐ K.E (Ideal.span {f})) ∧
      B.P = (LinearMap.mulLeft K.E (Ideal.Quotient.mk (Ideal.span {f}) B.g)).charpoly *
        (LinearMap.mulLeft K.E (Ideal.Quotient.mk (Ideal.span {e}) B.g)).charpoly := by
  have hf : f = 1 - e := by rw [← hef]; ring
  have hef0 : e * f = 0 := by rw [hf, mul_sub, mul_one, hi, sub_self]
  have hfe0 : f * e = 0 := by rw [mul_comm]; exact hef0
  have hff : f * f = f := by
    rw [hf]
    calc (1 - e) * (1 - e) = 1 - e - e + e * e := by ring
      _ = 1 - e := by rw [hi]; ring
  set I : Ideal B.A := Ideal.span {f} with hI
  set J : Ideal B.A := Ideal.span {e} with hJ

  have hIe : Ideal.Quotient.mk I e = 1 := by
    rw [← map_one (Ideal.Quotient.mk I), Ideal.Quotient.eq]
    rw [show e - 1 = -f by rw [hf]; ring]
    exact I.neg_mem (Ideal.mem_span_singleton_self f)
  have hJe : Ideal.Quotient.mk J e = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self e)
  have hIf : Ideal.Quotient.mk I f = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self f)
  have hJf : Ideal.Quotient.mk J f = 1 := by
    rw [← map_one (Ideal.Quotient.mk J), Ideal.Quotient.eq]
    rw [show f - 1 = -e by rw [hf]; ring]
    exact J.neg_mem (Ideal.mem_span_singleton_self e)

  let Φ : B.A →ₐ[K.E] (B.A ⧸ I) × (B.A ⧸ J) := (Ideal.Quotient.mkₐ K.E I).prod (Ideal.Quotient.mkₐ K.E J)
  have hΦ : Function.Bijective Φ := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro y hy
      have h1 : Ideal.Quotient.mk I y = 0 := congrArg Prod.fst hy
      have h2 : Ideal.Quotient.mk J y = 0 := congrArg Prod.snd hy
      rw [Ideal.Quotient.eq_zero_iff_mem, hI, Ideal.mem_span_singleton] at h1
      rw [Ideal.Quotient.eq_zero_iff_mem, hJ, Ideal.mem_span_singleton] at h2
      obtain ⟨a, rfl⟩ := h1
      obtain ⟨b, hb⟩ := h2
      calc f * a = f * (f * a) := by rw [← mul_assoc, hff]
        _ = f * (e * b) := by rw [hb]
        _ = 0 := by rw [← mul_assoc, hfe0, zero_mul]
    · rintro ⟨u, v⟩
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective u
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective v
      refine ⟨a * e + b * f, ?_⟩
      show (Ideal.Quotient.mk I (a * e + b * f), Ideal.Quotient.mk J (a * e + b * f)) = _
      simp only [map_add, map_mul, hIe, hIf, hJe, hJf, mul_one, mul_zero, add_zero, zero_add]
  let Ψ : B.A ≃ₐ[K.E] (B.A ⧸ I) × (B.A ⧸ J) := AlgEquiv.ofBijective Φ hΦ
  have hΨ : ∀ y, Ψ y = (Ideal.Quotient.mk I y, Ideal.Quotient.mk J y) := fun y => rfl
  refine ⟨⟨hi, by rw [hs]; exact hef, Ideal.Quotient.mkₐ_surjective K.E I, ?_, ?_⟩, ?_⟩
  · intro y
    rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem, hI, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨r, rfl⟩
      rw [← mul_assoc, hef0, zero_mul]
    · intro h
      refine ⟨y, ?_⟩
      calc y = (e + f) * y := by rw [hef, one_mul]
        _ = f * y := by rw [add_mul, h, zero_add]
  · intro y
    rw [← Algebra.trace_eq_of_algEquiv Ψ, hΨ, Algebra.trace_prod_apply]
    simp only [map_mul, hIe, hJe, one_mul, zero_mul, map_zero, add_zero, Ideal.Quotient.mkₐ_eq_mk]
  ·
    have hconj : Ψ.toLinearEquiv.conj (LinearMap.mulLeft K.E B.g) =
        (LinearMap.mulLeft K.E (Ideal.Quotient.mk I B.g)).prodMap
          (LinearMap.mulLeft K.E (Ideal.Quotient.mk J B.g)) := by
      refine LinearMap.ext fun x => ?_
      change Ψ (B.g * Ψ.symm x) = _
      rw [map_mul, AlgEquiv.apply_symm_apply, hΨ]
      rfl
    calc B.P = (LinearMap.mulLeft K.E B.g).charpoly := rfl
      _ = (Ψ.toLinearEquiv.conj (LinearMap.mulLeft K.E B.g)).charpoly :=
        (LinearEquiv.charpoly_conj _ _).symm
      _ = _ := by rw [hconj, LinearMap.charpoly_prodMap]
end GlobalTheory.UnitLemma.Swap
