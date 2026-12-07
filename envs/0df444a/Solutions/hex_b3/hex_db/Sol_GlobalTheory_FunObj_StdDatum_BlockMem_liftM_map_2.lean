-- Prove2me | solution 2 for GlobalTheory.FunObj.StdDatum.BlockMem.liftM_map
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T11:39:20.533504+00:00
-- url     : https://prove2.me/submissions/1e17e9cc-2f03-47ea-9ad2-b0d8cdac1abb

import Mathlib
import Definitions.hex_3f.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetVecEq
import Definitions.hex_64.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemBlockCongruenceLevelSubgroupIffStabilizerEntr
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Pointwise
open Formalism.BasicNotions Formalism.IndefR.Links IsDedekindDomain NumberField
open Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
open Formalism.L2.Host (HChar)
open GlobalTheory.ChiGrid GlobalTheory.LeafRestExamples GlobalTheory.FunObj.SqNum GlobalTheory.NormSum GlobalTheory.FunObj.StdDatum
open GlobalTheory.Mem.Col2.SplitChar (finIdl)
noncomputable section
open GlobalTheory GlobalTheory.FunObj GlobalTheory.FunObj.StdDatum GlobalTheory.FunObj.StdDatum.BlockMem
variable {D : D7}
theorem solution {d : ℕ} (g : Matrix (Fin d) (Fin d) (AE D)) (hg : ∀ i j, g i j ∈ OhE D) :
    (liftM g hg).map (OhE D).subtype = g := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
