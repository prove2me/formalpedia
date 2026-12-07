-- Prove2me | solution 1 for GlobalTheory.Chain.LiftReg.cuspRapidDecay_of_sobolev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:30:55.020482+00:00
-- url     : https://prove2.me/submissions/4c03a8cc-6f69-4661-aa19-0394c0de8c5a

import Mathlib
import Definitions.hex_c6.hex_04.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TameOfHeisDer
import Definitions.hex_af.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegrableOnOfRapidDec
import Definitions.hex_e6.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegrationByPartsRightDerivativeAdelicQuotient
import Definitions.hex_3a.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsOpenLevelFixingThetaFunction
import Definitions.hex_ea.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemSmoothFunctionsOfClosedRightDerivatives
import Definitions.hex_6a.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CuspRapidDecayOfSobolev
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_8d.hex_04.Thm_GlobalTheory_Grow_rapidDec_iff_isRapidDecay
import Theorems.hex_fa.hex_9f.Thm_GlobalTheory_Grow_unifModGrowth_of_isUnifModerate
import Theorems.hex_33.hex_f8.Thm_GlobalTheory_Size_rapidDec_of_cuspDecaySobolev
import Theorems.hex_43.hex_17.Thm_GlobalTheory_SmoothForms_eq_expInf
import Theorems.hex_c9.hex_b7.Thm_GlobalTheory_SmoothForms_smooth_iff
import Theorems.hex_35.hex_ab.Thm_GlobalTheory_T_adelicUnitary_realPoints_structure_realPlaces
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.Grow GlobalTheory.Size GlobalTheory.Mem.AutSpace GlobalTheory.Mem.Lift GlobalTheory.IndefiniteRowSideFullHecke.RapidDecayLift GlobalTheory.IndefiniteRowSideFullHecke.ThetaKernelGrowth GlobalTheory.Chain.LiftConv
open scoped ENNReal NNReal Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Chain GlobalTheory.Chain.LiftReg
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D} {V W : HSp D} {χS χT : (AE D)ˣ →* Circle}
  {ω : GA D V × GA D W →* Module.End ℂ (WO V W → ℂ)} {ν : Measure (GA D W)} {𝓕 : Set (GA D W)}
  {f f' : WO V W → ℂ} {F : GA D W → ℂ} {A d : ℕ}
namespace GlobalTheory.Chain.LiftReg
theorem _root_.solution (hP : GlobalTheory.Published.CuspDecaySobolev) : GlobalTheory.Published.CuspRapidDecay := by
  intro D θ hθ V e he φ ha hs hg hc
  have R := (GlobalTheory.T.adelicUnitary_realPoints_structure_realPlaces D).2 θ hθ V
  obtain rfl := GlobalTheory.SmoothForms.eq_expInf R he
  exact ((rapidDec_iff_isRapidDecay hθ).1 (rapidDec_of_cuspDecaySobolev hP hθ ha
    ((GlobalTheory.SmoothForms.smooth_iff R φ).2 hs) (unifModGrowth_of_isUnifModerate hθ hg) hc)).2.2
end GlobalTheory.Chain.LiftReg
