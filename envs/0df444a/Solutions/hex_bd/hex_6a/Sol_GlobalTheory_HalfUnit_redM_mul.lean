-- Prove2me | solution 1 for GlobalTheory.HalfUnit.redM_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T06:54:49.371321+00:00
-- url     : https://prove2.me/submissions/a21ab288-df2c-46c6-ae38-8b8c74cb1134

import Mathlib
import Definitions.hex_3a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConstMemBddAut
import Definitions.hex_46.hex_88.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIntegralInverseAtSplitPlacesOfUnitsStatement
import Definitions.hex_6e.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralIdempotentMulOfUnitTopBlockReductions
import Theorems.hex_f6.hex_59.Thm_GlobalTheory_HalfUnit_redM_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum GlobalTheory.LFun GlobalTheory.AdelicU GlobalTheory.PRep GlobalTheory.FinZeta GlobalTheory.AdelicScalar GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues GlobalTheory.LiftRows
open Formalism.IndefR.Lev (levG levChi IsBaseFrame)
open Formalism.UG (IsUnifV qV IsUnramInv GU KU IsInertAt Hecke dosetInd IsCommensurated)
open Formalism.MainNotions.SchurIrreducible (IsSplit)
open GlobalTheory.LGrp (IsUnitarisable IsIrrSmooth bcParam)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.HalfUnit
variable {D : D7}
local notation "SI" => Formalism.L2.Herm.intAf D.host.F D.host.E
namespace GlobalTheory.HalfUnit
theorem _root_.solution (PP : Formalism.L2.DIV.Pl D.host.E) {c b a : ℕ} {A : Matrix (Fin c) (Fin b) (EAf D)}
    {B : Matrix (Fin b) (Fin a) (EAf D)} (hA : IsIntM A) (hB : IsIntM B) :
    redM PP (A * B) = redM PP A * redM PP B := by
  rw [← liftI_map A hA, ← liftI_map B hB, ← Matrix.map_mul, redM_map, redM_map, redM_map, Matrix.map_mul]
end GlobalTheory.HalfUnit
