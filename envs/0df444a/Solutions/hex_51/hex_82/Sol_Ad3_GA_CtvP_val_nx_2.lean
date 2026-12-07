-- Prove2me | solution 2 for Ad3.GA.CtvP.val_nx
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:58:52.416076+00:00
-- url     : https://prove2.me/submissions/e3f31288-95e6-427d-a782-e0860ad26f52

import Definitions.hex_73.hex_a3.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_AdelicGaussians_HeisenbergLowerCommuteMiddle
import Definitions.hex_17.hex_cc.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_AdelicGaussians_InverseLowerLeftNeZero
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
open Ad3 Ad3.GA Ad3.GA.CtvP
open Ad3.GA.unipotentTranslateContinuity
local notation "𝔞" => algebraMap ℚ 𝔸[ℚ]
theorem solution (v : Multiplicative ℚ) :
    ((nx v : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) = !![1, v.toAdd; 0, 1] := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
