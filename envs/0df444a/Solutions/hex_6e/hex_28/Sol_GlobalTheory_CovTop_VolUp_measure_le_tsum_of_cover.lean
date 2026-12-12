-- Prove2me | solution 1 for GlobalTheory.CovTop.VolUp.measure_le_tsum_of_cover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T12:23:15.488927+00:00
-- url     : https://prove2.me/submissions/44e233c5-cc44-4847-84b6-bdf551c1fd91

import Mathlib
import Definitions.hex_cd.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PermMMulTranspose
import Definitions.hex_86.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryFramesStrongApproximationStatement
import Definitions.hex_a7.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfDualLatticeRealCompletion
import Definitions.hex_d1.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFlagDomainDataPrincipalCongruenceLevel
import Definitions.hex_6b.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormOneTorusClassNumberBoundProof
import Definitions.hex_8a.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryDetIsTA
import Definitions.hex_5d.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EquivalenceGeneratedTorusRel
import Definitions.hex_99.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZetaTermTsumLeTwo
import Definitions.hex_b6.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LogClassNumberLeLogAbsDiscrDiv
import Definitions.hex_3d.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelIndexBoundOfPrintsStatement
import Definitions.hex_f8.hex_37.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsCompactParahoricLevelAndContainsLifts
import Definitions.hex_dc.hex_57.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocallyCompactSecondCountableBorelCountable
import Definitions.hex_35.hex_87.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsInertPlOfInertOff
import Definitions.hex_31.hex_9c.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_MuCardLeTwo
import Definitions.hex_3b.hex_0c.Def_Formalism_LocalToGlobal_LatticeGeometry_DegFlLApply
import Definitions.hex_73.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpqLocallyCompactGroup
import Definitions.hex_db.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsContinuousEquivariantDetOneFactorProjectioStatement
import Definitions.hex_9e.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryGroupMeasureDecompositionStatement
import Definitions.hex_06.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFlagDomainOrthonormalFrameIdentificationStatement
import Definitions.hex_4f.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsContinuousRealComponentHomUnitaryAdelicStatement
import Definitions.hex_00.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasureTranslateLevelRealBoxLeIndexMulStatement
import Definitions.hex_ea.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCountableCosetRepresentativesStatement
import Definitions.hex_e2.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinitePartMemFullLevelOfKeepsSelfDualLatticeStatement
import Definitions.hex_2a.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeCompletionImageFinHomMulVecStatement
import Definitions.hex_4f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFundamentalSetMeasureRealSUStabilizerStatement
import Definitions.hex_5f.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExplicitHeightBoundLogDiscriminantStatement
import Definitions.hex_94.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogFundamentalDomainVolumeLe
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix GlobalTheory.AdLat GlobalTheory.UCls GlobalTheory.SUVol ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.CovTop.VolUp
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.StandardLattice Formalism.IndefR.Lev Formalism.IndefR.Datum GlobalTheory.AdelicScalar
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CovTop GlobalTheory.CovTop.VolUp
namespace GlobalTheory.CovTop.VolUp
theorem _root_.solution {G : Type} [Group G] [MeasurableSpace G] [MeasurableMul G] (μ : Measure G)
    [μ.IsMulLeftInvariant] (Γ : Subgroup G) [Countable Γ] {𝓕 : Set G} (h : IsFundamentalDomain Γ 𝓕 μ) {J : Type} [Countable J]
    (S : J → Set G) (hS : ∀ j, MeasurableSet (S j)) (hc : ∀ x, ∃ j, ∃ γ ∈ Γ, γ * x ∈ S j) : μ 𝓕 ≤ ∑' j, μ (S j) := by
  refine le_trans ?_ (measure_iUnion_le S)
  rw [h.measure_eq_tsum (⋃ j, S j)]
  refine le_trans (measure_mono ?_) (measure_iUnion_le _)
  intro x hx
  obtain ⟨j, γ, hγ, hj⟩ := hc x
  refine Set.mem_iUnion.2 ⟨(⟨γ, hγ⟩ : Γ)⁻¹, ?_, hx⟩
  rw [Set.mem_inv_smul_set_iff]
  exact Set.mem_iUnion.2 ⟨j, hj⟩
end GlobalTheory.CovTop.VolUp
