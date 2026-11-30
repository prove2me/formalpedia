-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Dx1.LZ.foldr_positioned
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T18:59:27.77873+00:00
-- url     : https://prove2.me/submissions/1bee66b6-abee-4007-a101-98f1a5aa8793

import Definitions.hex_ac.hex_9f.Def_Formalism_HermitianCurvature_StatementD
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] PI.QnWCellW.cN_val



set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.D Formalism.REAL Formalism.QuantumDeterminants MeasureTheory
open scoped ComplexConjugate Matrix
open Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Dx1 Formalism.FourierDecayAlt.P.Dx1.LZ
noncomputable section
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
namespace Formalism.FourierDecayAlt.P.Dx1.LZ
theorem _root_.solution {X : Type} (G : ℂ → X → X) (w : List C.Letter) (F : X) :
    (positionted w).reverse.foldr (fun l H => G l.pt H) F = w.reverse.foldr (fun a H => G (a.2 : ℂ) H) F := by
  have e : (positionted w).map (fun l => l.pt) = w.map (fun a => (a.2 : ℂ)) := by
    simp only [positionted, List.map_ofFn]
    apply List.ext_getElem <;> simp
  have h1 : ∀ L : List (Wd.Letter ℂ (Fin w.length)),
      L.reverse.foldr (fun l H => G l.pt H) F = (L.map (fun l => l.pt)).reverse.foldr G F := by
    intro L
    simp [List.foldl_map]
  have h2 : w.reverse.foldr (fun a H => G (a.2 : ℂ) H) F = (w.map (fun a => (a.2 : ℂ))).reverse.foldr G F := by
    simp [List.foldl_map]
  rw [h1, h2, e]
end Formalism.FourierDecayAlt.P.Dx1.LZ
