-- Prove2me | solution 2 for GlobalTheory.T.thetaLocusDecomposesOverCoefRing_of_chebotarev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:51:30.526739+00:00
-- url     : https://prove2.me/submissions/734cf45e-f6d3-47a5-862d-fc11c2f7c8f3

import Mathlib
import Definitions.hex_3e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaLocusDecomposesOverCoefRingOfChebotarev
import Definitions.hex_99.hex_56.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsWildInertiaCyclotomicElement
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_88.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemisimpleOfInjective
import Definitions.hex_68.hex_ff.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverStd
import Definitions.hex_80.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaLocusDecomposesOverCoefRingOfChebotarevStatement
import Theorems.hex_66.hex_06.Thm_GlobalTheory_ZDecompAt_zDecomp_of_cheb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 NumberField IsDedekindDomain Polynomial GlobalTheory.EtaJoin GlobalTheory.CoefDuty
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.TwSys.Cheb → ∀ (D : D7), GlobalTheory.BlockComplement.GaloisRepsCusp D → ∀ i : D.nd.Loc, ZDecomp D.nd i := by
  first | exact @GlobalTheory.ZDecompAt.zDecomp_of_cheb | exact GlobalTheory.ZDecompAt.zDecomp_of_cheb | (intros; apply GlobalTheory.ZDecompAt.zDecomp_of_cheb <;> assumption)
end _root_.GlobalTheory.T
