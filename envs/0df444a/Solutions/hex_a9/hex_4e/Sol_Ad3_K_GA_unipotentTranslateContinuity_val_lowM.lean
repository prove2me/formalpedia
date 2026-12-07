-- Prove2me | solution 1 for Ad3.K.GA.unipotentTranslateContinuity.val_lowM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:08:14.483025+00:00
-- url     : https://prove2.me/submissions/43f9fe46-335e-45ef-86bb-22a2c767b7c1

import Definitions.hex_e2.hex_68.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteAdelicGaussians_UpperRightUnipotentInvariance
import Definitions.hex_05.hex_bd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteAdelicGaussians_HeisenbergLowerCommuteMiddle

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
open Ad3 Ad3.K Ad3.K.GA Ad3.K.GA.unipotentTranslateContinuity
variable {K : Type} [Field K] [NumberField K]
local notation "𝔞" => algebraMap K 𝔸[K]
namespace Ad3.K.GA.unipotentTranslateContinuity
theorem _root_.solution (c : 𝔸[K]) :
    ((lowM c : G3K K) : Matrix (Fin 3) (Fin 3) 𝔸[K]) = !![1, 0, 0; c, 1, 0; 0, 0, 1] := rfl
end Ad3.K.GA.unipotentTranslateContinuity
