-- Prove2me | solution 1 for P2M_GlobalTheory_Sandwich__D_smulA_af58782e419e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T04:41:27.933262+00:00
-- url     : https://prove2.me/submissions/132ebe79-49a7-4093-9c8f-c9fa2836c643

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_13.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusIntegralityTensorAinfCoefficientsStatement
import Definitions.hex_d9.hex_56.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeSandwichAinf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
open TensorProduct Module
noncomputable section
open GlobalTheory GlobalTheory.Sandwich
variable (S : Sit) (E : S.Comparison₂)
namespace GlobalTheory.Sandwich
theorem _root_.solution (T : LocLat S.G S.Qp S.LL S.O) (a : LetA S.O S.n) (y : S.W.DD T) :
    S.W.φD T (a • y) = S.W.φA a • S.W.φD T y := by
  rw [← algebraMap_smul S.W.EE a y, S.W.φD_smul, S.W.φE_ext, algebraMap_smul]
  rfl
end GlobalTheory.Sandwich
