-- Prove2me | solution 1 for Formalism.IndefR.Fock.DRho.map_hO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T00:10:32.919531+00:00
-- url     : https://prove2.me/submissions/50c79982-a463-42e8-be67-f17eb81632a9

import Definitions.hex_f2.hex_a1.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_UnitBracket
import Definitions.hex_26.hex_b7.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_CharLem
import Definitions.hex_30.hex_87.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_InfFam
import Definitions.hex_c3.hex_09.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_ConjPurelyImaginaryGenerator
import Theorems.hex_4b.hex_44.Thm_Formalism_IndefR_Fin_hO_eq_trace


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Matrix
open scoped TensorProduct ContDiff ComplexOrder ComplexConjugate
open Formalism Formalism.IndefR Formalism.IndefR.Fock Formalism.IndefR.Fock.DRho
open Formalism.IndefR.Fock.Sk
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable (S T : HSp D)
namespace Formalism.IndefR.Fock.DRho
theorem _root_.solution {R : Type} [CommRing R] (φ : AE D →+* R) (a y : WO S T) :
    φ (hO S T a y) = ((Brg.GI S).map φ * ((y.map (cA D))ᵀ).map φ * (Brg.GG T).map φ * a.map φ).trace := by
  rw [Fin.hO_eq_trace]
  unfold Fin.hOM
  rw [← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_mul]
  unfold Matrix.trace
  exact map_sum φ _ _
end Formalism.IndefR.Fock.DRho
