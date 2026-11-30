-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.CntFormula.exists_theta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:26:58.231219+00:00
-- url     : https://prove2.me/submissions/a4657396-d0c7-47b8-9e14-766765437006

import Mathlib
import Definitions.hex_f4.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_GoodRDiff
import Definitions.hex_5f.hex_88.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_GoodREp
import Theorems.hex_f5.hex_c8.Thm_Formalism_FrobeniusOrbits_isCMField_hostE
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d1.hex_56.Thm_Formalism_HC_HostAx_isCMField_hostE


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal IsDedekindDomain
open Classical ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace PI.UnitaryGroupMassFormula.CntFormula
theorem _root_.solution (D : Formalism.BasicNotions.D7) :
    ∃ θ : D.host.E, IsIntegral ℤ θ ∧ θ ∉ (algebraMap D.host.F D.host.E).range := by
  haveI := D.host.isCMField_hostE
  obtain ⟨φ⟩ : Nonempty (D.host.E →+* ℂ) := inferInstance
  have hc : (NumberField.InfinitePlace.mk φ).IsComplex := NumberField.IsTotallyComplex.isComplex _
  have hnr : ¬ NumberField.ComplexEmbedding.IsReal φ := by
    rwa [← NumberField.InfinitePlace.isReal_mk_iff, NumberField.InfinitePlace.not_isReal_iff_isComplex]
  obtain ⟨x, hx⟩ : ∃ x, star (φ x) ≠ φ x := by
    by_contra h
    push_neg at h
    exact hnr (RingHom.ext h)
  have hxF : x ∉ (algebraMap D.host.F D.host.E).range := by
    rintro ⟨f, rfl⟩
    exact hx ((NumberField.mem_maximalRealSubfield_iff _).1 f.2 φ)
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 D.host.E) x
  by_cases ha : algebraMap (𝓞 D.host.E) D.host.E a ∈ (algebraMap D.host.F D.host.E).range
  · refine ⟨algebraMap (𝓞 D.host.E) D.host.E b, NumberField.RingOfIntegers.isIntegral_coe b, fun hbF => hxF ?_⟩
    obtain ⟨f1, hf1⟩ := ha
    obtain ⟨f2, hf2⟩ := hbF
    exact ⟨f1 / f2, by rw [map_div₀, hf1, hf2]⟩
  · exact ⟨algebraMap (𝓞 D.host.E) D.host.E a, NumberField.RingOfIntegers.isIntegral_coe a, ha⟩
end PI.UnitaryGroupMassFormula.CntFormula
