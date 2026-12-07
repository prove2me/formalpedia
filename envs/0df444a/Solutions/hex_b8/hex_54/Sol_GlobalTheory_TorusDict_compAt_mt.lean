-- Prove2me | solution 1 for GlobalTheory.TorusDict.compAt_mt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-07T21:09:33.022014+00:00
-- url     : https://prove2.me/submissions/7ab93f8f-43dc-4e54-859a-ad9f57fd2d7b

import Mathlib
import Definitions.hex_87.hex_79.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__WeilThetaConvergence_fa24687589fc1f8b
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_fc.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RealSizeNonneg
import Definitions.hex_65.hex_64.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WittFrameTorusEqLeviElement
import Definitions.hex_f3.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelTorusElementRealComponentsOfFrame
import Theorems.hex_33.hex_3f.Thm_GlobalTheory_AdelicU_eq_infProj
import Theorems.hex_91.hex_52.Thm_GlobalTheory_Doubling_infProj_fst
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.TorusDict
open GlobalTheory.AdelicU
namespace GlobalTheory.TorusDict
theorem _root_.solution {D : D7} {θ : InfFam D} (hθ : IsInfFam θ) (V : HSp D) (a : GA D V) (τ : D.what₂.Tau) :
    Formalism.IndefR.Datum.compAt θ τ (Formalism.L2.Theta.mt V a) =
      GlobalTheory.Orb.archMat D.sp.cm.sig V.gram (embOverOf D τ) (projArch D.sp.cm.sig V.gram (placeOf D τ) a) := by
  refine Matrix.ext fun i j => ?_
  change θ τ (infPart D (Formalism.L2.Theta.mt V a i j)) = _
  rw [eq_infProj hθ (embOverOf D τ) rfl]
  exact GlobalTheory.Doubling.infProj_fst (embOverOf D τ) _
end GlobalTheory.TorusDict
