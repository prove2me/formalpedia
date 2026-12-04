-- Prove2me | solution 1 for GlobalTheory.HolDictModel.exists_isReg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:20:47.66335+00:00
-- url     : https://prove2.me/submissions/ed288816-4336-4e5a-b090-1ef671b00933

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_1d.hex_2f.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_AdelLeftInvAndContinuous
import Definitions.hex_c7.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_VolPairExAndFinVol
import Definitions.hex_9c.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMulRightInvariantHaarAdelicUnitaryGroupHermiti
import Definitions.hex_d0.hex_85.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DsExistsOfDefinite_9b8e3915dac6f7ef
import Definitions.hex_96.hex_a8.Def_Formalism_LocalToGlobal_LatticeGeometry_CmTypeMeetsConjugatePair
import Definitions.hex_f4.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AestronglyMeasurableQuotMeasureIffLift
import Definitions.hex_b2.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicUnitaryTopology
import Definitions.hex_13.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HolomorphicSectionSignatureOneOne
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_ba.hex_00.Thm_GlobalTheory_AutomorphicL2Unitary_continuous_R
import Theorems.hex_03.hex_81.Thm_GlobalTheory_AutomorphicL2Unitary_norm_R
import Theorems.hex_31.hex_3e.Thm_GlobalTheory_Mem_AdelicGroupTop_adelic_unitary_topology
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR
open scoped TensorProduct InnerProductSpace ContDiff Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HolDictModel
open GlobalTheory.HolDict
variable {D : D7}
set_option maxHeartbeats 1600000
namespace GlobalTheory.HolDictModel
theorem _root_.solution (V : HSp D) {μ : Measure (GA D V)} {𝓕 : Set (GA D V)} (h : FinPair V μ 𝓕) : ∃ ρ, IsReg V μ 𝓕 ρ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := GlobalTheory.Mem.AdelicGroupTop.adelic_unitary_topology D V
  have := h.haar
  have := h.right
  have key : ∀ ν : Measure (AutQ V), AutomorphicL2Unitary.quotMeasure (GQ V) μ = ν →
      ∃ ρ : GA D V →* (Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν), (∀ g F, ∀ᵐ x ∂μ, ρ g F (autMk V x) = F (autMk V (x * g))) ∧
        (∀ g F, ‖ρ g F‖ = ‖F‖) ∧ ∀ F, Continuous fun g => ρ g F := by
    rintro ν rfl
    refine ⟨AutomorphicL2Unitary.R (GQ V) μ, fun g F => ?_, fun g F => ?_, fun F => ?_⟩
    · exact AutomorphicL2Unitary.lift_R (Γ := GQ V) (μ := μ) g F
    · exact AutomorphicL2Unitary.norm_R (Γ := GQ V) (μ := μ) g F
    · exact AutomorphicL2Unitary.continuous_R (Γ := GQ V) (μ := μ) F
  have e : AutomorphicL2Unitary.quotMeasure (GQ V) μ = nuQ V μ 𝓕 := AutomorphicL2Unitary.quotMeasure_eq (Γ := GQ V) (μ := μ) h.fd
  obtain ⟨ρ, a, b, c⟩ := key _ e
  exact ⟨ρ, { val := a, iso := b, cont := c }⟩
end GlobalTheory.HolDictModel
