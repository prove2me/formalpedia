-- Prove2me | solution 1 for GlobalTheory.T.besselMean_period_converges_continuous
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T05:34:08.407716+00:00
-- url     : https://prove2.me/submissions/aa593fe1-1f3e-4cfe-894e-41fe4d0c1e55

import Mathlib
import Definitions.hex_96.hex_30.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselMeanPeriodConvergesContinuous
import Definitions.hex_18.hex_56.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_PartFixed
import Definitions.hex_9c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsVacFOfIsVacVec
import Definitions.hex_fb.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselMeanPeriodConvergesContinuousStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_ba.hex_0a.Thm_GlobalTheory_BesMean_perAll_flBF_cont
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Asc
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ) (ρ : ℕ) (B : BesL D ρ) (J : JacL D ρ) (s : StBF ψ B J), ∀ (φ : GA D B.A → ℂ) (G : GA D J.W → ℂ) (Φ : WO B.V J.W → ℂ), RapidDec B.A φ → RapidDec J.W G → IsThetaFunO ψ B.V J.W Φ → (∀ h, AbsConv J.v0.μ J.v0.𝓕 J.vN.ν J.vN.𝓝 (fjAllFun ψ J.d B.o B.ζ s.om₀ B.vA.μ B.vA.𝓕 φ (rTrans h G) (flBF s (s.om (1, h) Φ)))) ∧ Continuous fun h => J.perAll ψ B s.om₀ φ (rTrans h G) (flBF s (s.om (1, h) Φ)) := by
  first | exact @GlobalTheory.BesMean.perAll_flBF_cont | exact GlobalTheory.BesMean.perAll_flBF_cont | (intros; apply GlobalTheory.BesMean.perAll_flBF_cont <;> assumption)
end _root_.GlobalTheory.T
