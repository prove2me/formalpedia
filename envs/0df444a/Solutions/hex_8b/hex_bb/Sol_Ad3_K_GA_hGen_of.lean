-- Prove2me | solution 1 for Ad3.K.GA.hGen_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:54:11.824709+00:00
-- url     : https://prove2.me/submissions/047c4c33-2d7c-4dce-9a55-27c8b30f9778

import Definitions.hex_05.hex_bd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteAdelicGaussians_HeisenbergLowerCommuteMiddle
import Definitions.hex_e3.hex_d5.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteAdelicGaussians_InverseLowerLeftNeZero
import Theorems.hex_08.hex_61.Thm_P2M_Ad3_K_GA_CtvP_hGen_of__eac0076d25df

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
open scoped NumberField.AdeleRing Classical
open Ad3 Ad3.K Ad3.K.GA
variable {K : Type} [Field K] [NumberField K]
namespace Ad3.K.GA
theorem _root_.solution (h1 : MajU K) (h1' : MajV K) (h2 : ContW K) : HGen K := CtvP.hGen_of' h1 h1' h2
end Ad3.K.GA
