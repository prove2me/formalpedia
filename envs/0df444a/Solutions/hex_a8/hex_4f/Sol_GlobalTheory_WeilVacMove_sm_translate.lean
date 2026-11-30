-- Prove2me | solution 1 for GlobalTheory.WeilVacMove.sm_translate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T16:03:42.865968+00:00
-- url     : https://prove2.me/submissions/b5fa6736-daf7-44b5-a018-2192d053defe

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_2a.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsInverseChart
import Definitions.hex_4a.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SymplecticRealPartVanish
import Definitions.hex_dd.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SmoothIffRealCoordinatesAndRealLines
import Definitions.hex_1b.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ContinuousOfHeisenbergLevelAndSmooth
import Definitions.hex_c8.hex_76.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HasDerivAtZeroAndIsTheta
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ContDiff Topology
open GlobalTheory GlobalTheory.WeilVacMove
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FockCompare
variable {G R : Type} [AddCommGroup G] [NormedAddCommGroup R] [NormedSpace ℝ R]
namespace GlobalTheory.WeilVacMove
theorem _root_.solution (ι : R →+ G) (φ : G →+ ℂ) (hφ : ContDiff ℝ ∞ fun x => φ (ι x)) (f : G → ℂ) (hf : Sm ι f) (v : G) :
    Sm ι fun w => Complex.exp (φ w) * f (w + v) := by
  intro w
  have e : (fun x : R => Complex.exp (φ (w + ι x)) * f (w + ι x + v)) = fun x : R =>
      Complex.exp (φ w + φ (ι x)) * f (w + v + ι x) := by
    funext x
    rw [map_add φ, add_right_comm]
  show ContDiff ℝ ∞ fun x : R => Complex.exp (φ (w + ι x)) * f (w + ι x + v)
  rw [e]
  exact (contDiff_const.add hφ).cexp.mul (hf _)
end GlobalTheory.WeilVacMove
