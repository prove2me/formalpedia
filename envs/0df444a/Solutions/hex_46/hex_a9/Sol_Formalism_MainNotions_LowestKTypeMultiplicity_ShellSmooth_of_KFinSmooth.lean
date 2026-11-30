-- Prove2me | solution 1 for Formalism.MainNotions.LowestKTypeMultiplicity.ShellSmooth_of_KFinSmooth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:36:21.351938+00:00
-- url     : https://prove2.me/submissions/4be4d349-331d-44be-a621-54e7722a6381

import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_5e.hex_fa.Def_Formalism_FormalDegreeBessel_FinalBF
import Definitions.hex_23.hex_0b.Def_Formalism_FormalDegreeBessel_FinalDS
import Definitions.hex_e4.hex_89.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CompactHaarRightInvariantInst
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_f9.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LowestKTypeMultiplicity
import Theorems.hex_a5.hex_ad.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InLieN_add
import Theorems.hex_ba.hex_75.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InLieN_smul
import Theorems.hex_75.hex_50.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InLieN_zero
import Theorems.hex_d1.hex_51.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_smooth_smul
import Theorems.hex_9d.hex_67.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_smooth_zero
import Theorems.hex_22.hex_7e.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_smooth_add
import Theorems.hex_b9.hex_c3.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_kstable_Hpk
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_75.hex_03.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_smul
import Theorems.hex_17.hex_7b.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_zero
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal ContDiff
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LowestKTypeMultiplicity
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.BesselShellMomentBounds
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
namespace Formalism.MainNotions.LowestKTypeMultiplicity
theorem _root_.solution (D : D7) (h : KFinSmooth) : ShellSmooth D := by
  intro L P j hP w hw
  unfold shell at hw
  induction hw using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨Λ', ν, S, hS, hvS, _⟩ := hv
    exact h _ _ L.ε L.lam L.Hs L.σ L.hlam L.hσ v ⟨S, hS.1, hvS, kstable_Hpk hP hS.2.1⟩
  | zero => exact smooth_zero
  | add x y _ _ hx hy => exact smooth_add hx hy
  | smul c x _ hx => exact smooth_smul c hx
end Formalism.MainNotions.LowestKTypeMultiplicity
