-- Prove2me | solution 1 for GlobalTheory.WeilUnramifiedCompare.vacSignOf_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:33:59.5048+00:00
-- url     : https://prove2.me/submissions/84f1fd32-33d9-4502-8f3c-c6a09a14fb7e

import Mathlib
import Definitions.hex_8e.hex_bf.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedWeilUnr
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_04.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_ShiftMapsUpDown
import Definitions.hex_44.hex_3b.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_SymplHAddRight
import Definitions.hex_43.hex_28.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsResolution
import Definitions.hex_23.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MemHermitianStandardLatticeIffPairingIntegral
import Theorems.hex_4b.hex_0b.Thm_GlobalTheory_WeilUnramifiedCompare_hHom_smul_right

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta IsDedekindDomain NumberField
open scoped TensorProduct nonZeroDivisors
open GlobalTheory GlobalTheory.WeilUnramifiedCompare
open GlobalTheory.IndefiniteRowSideFullHecke.ShiftMapsUpDown (offS homInt homLat latFin latFinAA mapUp mapDown locPart gramFin AEf vacSign vacSignOf theta0
  HyperspecialFixesVacuum HomLatSelfDual mapUp_add mapUp_neg mapUp_zero)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.WeilUnramifiedCompare
theorem _root_.solution (ψ : AddChar (AF D.host.F) ℂ) (θ : D.host.E) (V W : HSp D) (l : WA V W) :
    vacSignOf ψ θ V W l = ψ (symplH V W (incA D θ • l) l) := by
  rw [vacSignOf, symplH, sympl, hHom_smul_right, RingHom.map_mul, ← mul_assoc (incA D D.host.xi0),
    mul_comm (incA D D.host.xi0)]
end GlobalTheory.WeilUnramifiedCompare
