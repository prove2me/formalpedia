-- Prove2me | solution 2 for Ad3.GA.unipotentTranslateContinuity.val_lowM
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T23:56:00.82861+00:00
-- url     : https://prove2.me/submissions/2cb67996-0da0-45d8-8f1f-7b8532de849f

import Definitions.hex_29.hex_53.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_AdelicGaussians_UpperRightUnipotentInvariance
import Definitions.hex_73.hex_a3.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_AdelicGaussians_HeisenbergLowerCommuteMiddle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.FourierWhittaker (vecDomain vecMeasure pair)
open scoped NumberField.AdeleRing
open Ad3 Ad3.GA Ad3.GA.unipotentTranslateContinuity
local notation "𝔞" => algebraMap ℚ 𝔸[ℚ]
theorem solution (c : 𝔸[ℚ]) :
    ((lowM c : G3) : Matrix (Fin 3) (Fin 3) 𝔸[ℚ]) = !![1, 0, 0; c, 1, 0; 0, 0, 1] := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
