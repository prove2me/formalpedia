-- Prove2me | solution 2 for GlobalTheory.T.thetaLift_goodRow_point_good
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:23:25.650537+00:00
-- url     : https://prove2.me/submissions/f692a41b-8f39-4ed8-9dc5-042b159094ff

import Mathlib
import Definitions.hex_b0.hex_80.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaLiftGoodRowPointGood
import Definitions.hex_99.hex_56.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsWildInertiaCyclotomicElement
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_88.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemisimpleOfInjective
import Definitions.hex_68.hex_ff.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverStd
import Definitions.hex_0f.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaLiftGoodRowPointGoodStatement
import Theorems.hex_82.hex_05.Thm_GlobalTheory_GoodLiftPoint_good_of_lift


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
theorem _root_.solution : ∀ (D : D7), SumRepresentations.Conclusion42 D → ∀ (i : D.nd.Loc) (σ : D.what₂.FT) (P : D.naut.AV i) (x : D.nd.X i), D.nd.goodRow σ → thetaOf D.nd D.naut i σ P → D.naut.ptV i P = some x → x ∈ ZgoodN D.nd D.naut i ∧ AtM D.nd D.naut i σ := by
  first | exact @GlobalTheory.GoodLiftPoint.good_of_lift | exact GlobalTheory.GoodLiftPoint.good_of_lift | (intros; apply GlobalTheory.GoodLiftPoint.good_of_lift <;> assumption)
end _root_.GlobalTheory.T
