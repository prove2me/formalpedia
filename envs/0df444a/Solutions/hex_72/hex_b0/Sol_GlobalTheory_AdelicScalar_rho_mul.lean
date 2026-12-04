-- Prove2me | solution 1 for GlobalTheory.AdelicScalar.rho_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T15:31:48.023044+00:00
-- url     : https://prove2.me/submissions/22a634e1-989d-4010-a2aa-6e2f2f8b5589

import Mathlib
import Definitions.hex_c4.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralEqClassSumOfHom
import Definitions.hex_d1.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearSection

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult
open scoped TensorProduct InnerProductSpace
open GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues
open GlobalTheory GlobalTheory.AdelicScalar
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {B Hf W : Type} [Group B] [Group Hf] [NormedAddCommGroup W] [InnerProductSpace ℂ W] (π : B →* Hf) (Γ : Subgroup B)
  (ρ : B →* Module.End ℂ W) {J : Subgroup Hf} {χ : J →* ℂˣ}
namespace GlobalTheory.AdelicScalar
theorem _root_.solution (a b : B) (w : W) : ρ (a * b) w = ρ a (ρ b w) := by rw [map_mul]; rfl
end GlobalTheory.AdelicScalar
