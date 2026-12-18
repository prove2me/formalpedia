-- Prove2me | solution 1 for GlobalTheory.RowChain.per_indep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T01:29:48.878855+00:00
-- url     : https://prove2.me/submissions/8b38aeb9-4a28-4b27-8934-0f321dcf3dda

import Mathlib
import Definitions.hex_40.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_QEqColPer
import Definitions.hex_b7.hex_92.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ChainDownEqLiftAlongPath
import Definitions.hex_52.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselPeriodCorankOneLessEqTopBesselLevelPeriod
import Definitions.hex_41.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocalVectorsRowAndColumnPaths
import Definitions.hex_a6.hex_47.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlippedFiniteTensorOfRepresentingOppositePath
import Definitions.hex_4f.hex_26.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselPeriodCorankConvergesColumn
import Definitions.hex_28.hex_23.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridVertexMeasureEqOfSameNormalisation
import Definitions.hex_c2.hex_85.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsThetaFunctionFockVectorRightwardArrow
import Definitions.hex_f6.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ErrorExponentStatement
import Definitions.hex_c0.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselColumnScalarFunctionContinuousLeftInvariant
import Definitions.hex_99.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ColconSplitFamAppend
import Definitions.hex_4c.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LiftTOppTens
import Definitions.hex_cb.hex_95.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevJGridSuccIndep
import Definitions.hex_1a.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsIteratedInvariantIntegralLinearAndCongr
import Definitions.hex_ca.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsClosedOfLocallyCompactSpace
import Definitions.hex_49.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IterationAndLinearityCuspidal
import Theorems.hex_d2.hex_21.Thm_GlobalTheory_RowChain_unitN_unique
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_2a.hex_e2.Thm_Formalism_L2_Col_ciXiUnitG_unit
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_79.hex_9a.Thm_Formalism_MainNotions_ExistsIdealDenominator_PerI_per
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_69.hex_4f.Thm_GlobalTheory_Core_Mi_PerCmp_besPer_domA
import Theorems.hex_25.hex_97.Thm_GlobalTheory_Core_Mi_PerCmp_besPer_domN
import Theorems.hex_a3.hex_ab.Thm_GlobalTheory_Core_Mi_PerCmp_hyp_linIndep
import Theorems.hex_1f.hex_c7.Thm_GlobalTheory_FinWeilO_IsLatRep_unit
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_1e.hex_b8.Thm_GlobalTheory_GeneratorLaw_Rep_unit
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_17.hex_4b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_StandardFourierShortSpan_StdFourier_unit
import Theorems.hex_dc.hex_2e.Thm_GlobalTheory_MixModel_cT_sig
import Theorems.hex_3d.hex_8f.Thm_PI_PinHostLoc_UnitaryGroupMassFormula_unit
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField
open Formalism.IndefR Formalism.IndefR.Links Formalism.L2.DIV GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RowChain
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
variable {D : D7}
variable {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc}
namespace GlobalTheory.RowChain
theorem _root_.solution {ρ : ℕ} (B : GlobalTheory.Unf.BesLev D ρ) {ψ : AddChar (AF D.host.F) ℂ} (hψ : IsCharAF D.host.F ψ)
    {μ : Measure (GA D B.A)} (hA : μ = B.vA.μ) {𝓕 : Set (GA D B.A)} (h2 : IsFundamentalDomain (GQ B.A) 𝓕 μ)
    {ν : Measure (flagN B.d)} {𝓝 : Set (flagN B.d)} (hu : GlobalTheory.Per.IsUnitN B.V B.d.e ν 𝓝) (φ : GA D B.A → ℂ) (f : GA D B.V → ℂ)
    (hφ : ∀ γ ∈ GQ B.A, ∀ g, φ (γ * g) = φ g) (hf : ∀ γ ∈ GQ B.V, ∀ g, f (γ * g) = f g) :
    besPer ψ 1 B.d B.o B.ζ μ 𝓕 ν 𝓝 φ f = B.per ψ φ f := by
  have hI : IsIsoSub B.V B.d.e := ⟨GlobalTheory.Core.Mi.PerCmp.hyp_linIndep B.d, by rw [cT_sig]; exact B.d.ee⟩
  obtain rfl : ν = B.vN.ν := unitN_unique hI hu B.vN.unit
  subst hA
  rw [GlobalTheory.Core.Mi.PerCmp.besPer_domN B.d B.o B.ζ hψ 1 _ _ B.vN.ν B.vN.unit.1 hu.2.1 B.vN.unit.2.1 φ f hf]
  exact GlobalTheory.Core.Mi.PerCmp.besPer_domA B hψ h2 φ f hφ hf
end GlobalTheory.RowChain
