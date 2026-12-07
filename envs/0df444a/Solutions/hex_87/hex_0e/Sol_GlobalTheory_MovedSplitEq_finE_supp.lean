-- Prove2me | solution 1 for GlobalTheory.MovedSplitEq.finE_supp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:19:13.216264+00:00
-- url     : https://prove2.me/submissions/34bb8aba-c8af-491a-8d4b-bda491bb60af

import Mathlib
import Definitions.hex_f2.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitOff
import Definitions.hex_03.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VertexLatticeEqAtMulSplitSupported
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.RowClaim
open Formalism.L2.Host (HChar)
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.RowEx
open Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
open scoped TensorProduct
open GlobalTheory.MovedDict Formalism.L2.Ker GlobalTheory.SignedHC
open scoped TensorProduct
open GlobalTheory.MovedDict Formalism.L2.Ker GlobalTheory.SignedHC
noncomputable section
open GlobalTheory GlobalTheory.MovedSplitEq
open Matrix
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
namespace GlobalTheory.MovedSplitEq
theorem _root_.solution {D : D7} (V : HSp D) (e : Formalism.L2.Theta.AE D) (α : Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af D.host.F)
    (hsum : e + cA D e = algebraMap (AF D.host.F) (Formalism.L2.Theta.AE D) (pairA D.host.F 0 α)) (g : Formalism.L2.Theta.GA D V)
    (hs : SuppAt e V g) :
    ((1 : D.host.E) ⊗ₜ[D.host.F] α : Formalism.IndefR.Lev.EAf D) • ((Formalism.IndefR.Lev.finE V g).1 - 1) = (Formalism.IndefR.Lev.finE V g).1 - 1 := by
  have h0 : Formalism.IndefR.Datum.toEAf D (algebraMap (AF D.host.F) (Formalism.L2.Theta.AE D) (pairA D.host.F 0 α)) =
    (1 : D.host.E) ⊗ₜ[D.host.F] α := rfl
  have h1 : (Formalism.IndefR.Lev.finE V g).1 - 1 = (Formalism.IndefR.Datum.toEAf D).mapMatrix (Formalism.L2.Theta.mt V g - 1) := by
    rw [map_sub, map_one]; rfl
  rw [h1]
  refine Matrix.ext fun i j => ?_
  show _ * Formalism.IndefR.Datum.toEAf D _ = Formalism.IndefR.Datum.toEAf D _
  rw [← h0, ← map_mul, ← hsum, hs i j]
end GlobalTheory.MovedSplitEq
