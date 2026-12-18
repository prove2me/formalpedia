-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.R2.hom_ext_wW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T00:13:30.113939+00:00
-- url     : https://prove2.me/submissions/7a8f3b1e-c8d2-47b2-87b2-5ca9d88eeb41

import Definitions.hex_97.hex_2e.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_UnitaryActions_CellGeneric
import Definitions.hex_34.hex_5c.Def_GroundTheory_HeightsAndTheta_Theta_Weil_Birational
import Definitions.hex_76.hex_64.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_UnitaryActions_HomCommTrivial
import Theorems.hex_be.hex_40.Thm_UpperTheory_ConvolutionTheory_R2_eq_top_of_nU_wW

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open Neutral.B1 Formalism.L2.Host GlobalTheory.CuspRep UpperTheory.V UpperTheory.V.Published GroundTheory.Global GroundTheory.Automorphic.GJMatrix
open scoped Classical
open UpperTheory UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.R2
variable {F : Type} [Field F] [NumberField F]
namespace UpperTheory.ConvolutionTheory.R2
theorem _root_.solution {M : Type*} [Monoid M] {Φ Ψ : G1 F →* M} (hn : ∀ b, Φ (nU b) = Ψ (nU b)) (hw : Φ (wW F) = Ψ (wW F)) :
    Φ = Ψ := by
  have h := eq_top_of_nU_wW (Φ.toHomUnits.eqLocus Ψ.toHomUnits) (fun b => Units.ext (hn b)) (Units.ext hw)
  ext g
  exact congrArg Units.val (show g ∈ Φ.toHomUnits.eqLocus Ψ.toHomUnits from h ▸ Subgroup.mem_top g)
end UpperTheory.ConvolutionTheory.R2
