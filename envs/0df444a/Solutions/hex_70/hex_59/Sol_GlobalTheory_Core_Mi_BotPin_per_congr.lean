-- Prove2me | solution 1 for GlobalTheory.Core.Mi.BotPin.per_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T21:00:37.056858+00:00
-- url     : https://prove2.me/submissions/bdb80eaa-8e83-4434-9cb3-d8c3a2883d40

import Mathlib
import Definitions.hex_2d.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsTransportAdelicCorrection
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_d2.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__DiscreteSeriesClassificationIff_9075060b63dba916
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_69.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselColumnFormCentralTranslationStatement
import Definitions.hex_be.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DictionaryColumnScalarFormEqTraceColumnFormStatement
import Definitions.hex_64.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FourierCoefficientBesselStatement
import Definitions.hex_12.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselGroupQuotientFundamentalDomainCocompactStatement
import Definitions.hex_2b.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselPeriodRightTranslationInvariantStatement
import Definitions.hex_9e.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselModelDoublingDataStatement
import Definitions.hex_2d.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PeriodSumHoldsStatement
import Definitions.hex_50.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsContAutRTrans
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.AutomorphicEvaluation Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.Core.Rk GlobalTheory.Core.Mi
open scoped TensorProduct InnerProductSpace Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Mi GlobalTheory.Core.Mi.BotPin
variable {D : D7}
namespace GlobalTheory.Core.Mi.BotPin
theorem _root_.solution {ρ : ℕ} {ψ : AddChar (AF D.host.F) ℂ} {B₁ B₂ : BesLev D ρ} (h : B₁ = B₂) (φ₁ : GA D B₁.A → ℂ)
    (φ₂ : GA D B₂.A → ℂ) (hφ : HEq φ₁ φ₂) (f₁ : GA D B₁.V → ℂ) (f₂ : GA D B₂.V → ℂ) (hf : HEq f₁ f₂) :
    B₁.per ψ φ₁ f₁ = B₂.per ψ φ₂ f₂ := by
  subst h; cases hφ; cases hf; rfl
end GlobalTheory.Core.Mi.BotPin
