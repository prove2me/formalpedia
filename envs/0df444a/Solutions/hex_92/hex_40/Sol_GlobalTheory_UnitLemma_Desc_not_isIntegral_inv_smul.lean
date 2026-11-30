-- Prove2me | solution 1 for GlobalTheory.UnitLemma.Desc.not_isIntegral_inv_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T06:08:34.229625+00:00
-- url     : https://prove2.me/submissions/3963dd54-667d-4c18-a451-03c827a54cb5

import Mathlib
import Definitions.hex_20.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitLemmaGroup
import Definitions.hex_05.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LinearDescent
import Definitions.hex_bc.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DltEqZero
import Definitions.hex_6f.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsIntegralSmallElementPowSmulStatement
import Definitions.hex_5e.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIntegralOrIsIntegralInvInFieldFactorStatement
import Definitions.hex_1a.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowSmulMemAdjoinGenStatement
import Definitions.hex_87.hex_60.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLatticeIdempotentPositionInvolutionStable
import Theorems.hex_0e.hex_80.Thm_GlobalTheory_UnitLemma_Desc_al_ne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UnitLemma GlobalTheory.UnitLemma.Desc
open GlobalTheory.UnitLemma Polynomial
variable {K : UQ} (B : InvAlg K)
namespace GlobalTheory.UnitLemma.Desc
theorem _root_.solution (a : K.O) (ha : K.Small a) {f : B.A} (hf : IsIdempotentElem f)
    (hf0 : f ≠ 0) : ¬ IsIntegral K.O ((al K a ^ (-1 : ℤ)) • f) := by
  intro h
  let I : Ideal B.A := Ideal.span {1 - f}
  have hI : I ≠ ⊤ := by
    intro hT
    have : (1 : B.A) ∈ I := hT ▸ Submodule.mem_top
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 this
    apply hf0
    calc f = f * (c * (1 - f)) := by rw [hc, mul_one]
      _ = c * (f - f * f) := by ring
      _ = 0 := by rw [hf.eq, sub_self, mul_zero]
  haveI : Nontrivial (B.A ⧸ I) := Ideal.Quotient.nontrivial_iff.2 hI
  have hmk : Ideal.Quotient.mk I f = 1 := by
    rw [← map_one (Ideal.Quotient.mk I), eq_comm, Ideal.Quotient.eq]
    exact Ideal.subset_span rfl
  have h2 : IsIntegral K.O (algebraMap K.E (B.A ⧸ I) (al K a ^ (-1 : ℤ))) := by
    have := h.map (Ideal.Quotient.mkₐ K.O I)
    rwa [Ideal.Quotient.mkₐ_eq_mk, Algebra.smul_def, map_mul, hmk, mul_one,
      Ideal.Quotient.mk_algebraMap] at this
  have h3 : IsIntegral K.O (al K a ^ (-1 : ℤ)) :=
    (isIntegral_algHom_iff (IsScalarTower.toAlgHom K.O K.E (B.A ⧸ I))
      (algebraMap K.E (B.A ⧸ I)).injective).1 h2
  obtain ⟨t, ht⟩ := IsIntegrallyClosed.isIntegral_iff.1 h3
  have hne := al_ne a ha
  have h4 : algebraMap K.O K.E (a * t) = algebraMap K.O K.E 1 := by
    rw [map_mul, ht, map_one, zpow_neg_one]; exact mul_inv_cancel₀ hne
  have h5 : a * t = 1 := IsFractionRing.injective K.O K.E h4
  exact (IsLocalRing.mem_maximalIdeal a).1 ha.2.1 (⟨⟨a, t, h5, by rw [mul_comm]; exact h5⟩, rfl⟩)
end GlobalTheory.UnitLemma.Desc
