-- Prove2me | solution 1 for GlobalTheory.UnitLemma.Swap.val_res
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T06:09:11.35024+00:00
-- url     : https://prove2.me/submissions/1afa72e7-20d4-411b-a178-1a3609b35543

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
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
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
theorem _root_.solution (m f : K.O[X]) (hm : m.Monic) (p q : K.E[X]) (hp : p.Monic) (hq : q.Monic)
    (d1 : p ∣ m.map (algebraMap K.O K.E)) (d2 : q ∣ m.map (algebraMap K.O K.E))
    (h0 : p ∣ f.map (algebraMap K.O K.E)) (h1 : q ∣ (1 - f).map (algebraMap K.O K.E)) :
    val K.O (resultant p q) = 0 := by
  have hinj : Function.Injective (algebraMap K.O K.E) := IsFractionRing.injective K.O K.E

  have lift : ∀ r : K.E[X], r.Monic → r ∣ m.map (algebraMap K.O K.E) →
      ∃ r₀ : K.O[X], r₀.Monic ∧ r₀.map (algebraMap K.O K.E) = r := by
    intro r hr hd
    obtain ⟨r₀, h⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd K.E hm hd
    rw [hr.leadingCoeff, C_1, mul_one] at h
    refine ⟨r₀, monic_of_injective hinj ?_, h⟩
    rw [h]; exact hr
  obtain ⟨p₀, hp₀, rfl⟩ := lift p hp d1
  obtain ⟨q₀, hq₀, rfl⟩ := lift q hq d2

  have dvdO : ∀ r₀ g : K.O[X], r₀.Monic →
      r₀.map (algebraMap K.O K.E) ∣ g.map (algebraMap K.O K.E) → r₀ ∣ g := by
    intro r₀ g hr h
    rw [← modByMonic_eq_zero_iff_dvd hr]
    apply Polynomial.map_injective _ hinj
    rw [Polynomial.map_zero, map_modByMonic _ hr]
    exact (modByMonic_eq_zero_iff_dvd (hr.map _)).2 h
  obtain ⟨a, ha⟩ := dvdO p₀ f hp₀ h0
  obtain ⟨b, hb⟩ := dvdO q₀ (1 - f) hq₀ h1

  have hcop : IsCoprime p₀ q₀ := ⟨a, b, by rw [mul_comm a, mul_comm b, ← ha, ← hb]; ring⟩
  have hu : IsUnit (resultant p₀ q₀) := (isUnit_resultant_iff_isCoprime hp₀).2 hcop
  have hres : resultant (p₀.map (algebraMap K.O K.E)) (q₀.map (algebraMap K.O K.E)) =
      algebraMap K.O K.E (resultant p₀ q₀) := by
    rw [natDegree_map_eq_of_injective hinj, natDegree_map_eq_of_injective hinj]
    exact resultant_map_map p₀ q₀ _ _ _
  have hv : (IsDiscreteValuationRing.maximalIdeal K.O).valuation K.E
      (algebraMap K.O K.E (resultant p₀ q₀)) = 1 := by
    rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
      IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff]
    show resultant p₀ q₀ ∉ IsLocalRing.maximalIdeal K.O
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not]
    exact hu
  rw [hres]
  simp only [val, hv, WithZero.log_one, neg_zero]
end GlobalTheory.UnitLemma.Swap
