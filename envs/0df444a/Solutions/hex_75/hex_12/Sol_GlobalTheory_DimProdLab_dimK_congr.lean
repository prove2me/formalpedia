-- Prove2me | solution 1 for GlobalTheory.DimProdLab.dimK_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T03:43:27.897621+00:00
-- url     : https://prove2.me/submissions/4a2a26e3-6c90-4fb7-9c2b-889b46d07e9c

import Mathlib
import Definitions.hex_5d.hex_81.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_OneMeasureSizes
import Definitions.hex_98.hex_63.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_ParabolicAtStandardWeylElement
import Definitions.hex_1d.hex_63.Def_Development_AbelianVarietyTheory_Counterexamples_TwistSurvey_ConjModelCast
import Definitions.hex_e0.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdLowestKTypeDimsIndepComplexEmbedding

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.DimProdLab
namespace GlobalTheory.DimProdLab
theorem _root_.solution {R : Ranks} (hc : HCParam R) {a b : ℕ × ℕ} (e : a = b) :
    dimK a.1 a.2 (Formalism.L2.NTheta.kapW hc a.1 a.2) = dimK b.1 b.2 (Formalism.L2.NTheta.kapW hc b.1 b.2) := by
  subst e; rfl
end GlobalTheory.DimProdLab
