-- Prove2me | solution 1 for Ad3.K.GA.CtvP.out_rel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:10:44.908691+00:00
-- url     : https://prove2.me/submissions/a69c1246-652a-4c85-881f-9c2d70afbff9

import Definitions.hex_05.hex_bd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteAdelicGaussians_HeisenbergLowerCommuteMiddle
import Definitions.hex_e3.hex_d5.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteAdelicGaussians_InverseLowerLeftNeZero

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
open Ad3 Ad3.K Ad3.K.GA Ad3.K.GA.CtvP
variable {K : Type} [Field K] [NumberField K]
open Ad3.K.GA.unipotentTranslateContinuity
local notation "𝔞" => algebraMap K 𝔸[K]
namespace Ad3.K.GA.CtvP
theorem _root_.solution (γ : GL (Fin 2) K) : γ * ((Quotient.mk _ γ : NQ K).out)⁻¹ ∈ (nU K) :=
  QuotientGroup.rightRel_apply.1 (Quotient.exact (Quotient.out_eq (Quotient.mk _ γ : NQ K)))
end Ad3.K.GA.CtvP
