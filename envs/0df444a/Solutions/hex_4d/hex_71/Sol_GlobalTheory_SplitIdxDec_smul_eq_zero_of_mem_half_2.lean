-- Prove2me | solution 2 for GlobalTheory.SplitIdxDec.smul_eq_zero_of_mem_half
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T20:44:50.870659+00:00
-- url     : https://prove2.me/submissions/6cba78a0-486c-44bd-8831-375b16f6a3f1

import Mathlib
import Definitions.hex_53.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HalfLat
import Definitions.hex_df.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RelIndexMovedHomLatticeEqProdHalvesSplitPlace
import Theorems.hex_ef.hex_f5.Thm_GlobalTheory_PlaceModel_mem_half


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
open GlobalTheory.SplitHecke GlobalTheory.LFun.ConjPlace GlobalTheory.AdelicU GlobalTheory.LFun.SplitTie
noncomputable section
open GlobalTheory GlobalTheory.SplitIdxDec
open GlobalTheory.PlaceModel GlobalTheory.FinWeilO
variable {D : D7} {S T : HSp D}
namespace GlobalTheory.SplitIdxDec
theorem _root_.solution {e f : AE D} (hef : e * f = 0) {x : WO S T} (hx : x ∈ half S T f) :
    e • x = 0 := by
  rw [← (mem_half S T).1 hx, smul_smul, hef, zero_smul]
end GlobalTheory.SplitIdxDec
