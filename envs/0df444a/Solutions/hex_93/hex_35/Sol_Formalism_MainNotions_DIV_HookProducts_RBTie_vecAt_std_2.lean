-- Prove2me | solution 2 for Formalism.MainNotions.DIV.HookProducts.RBTie.vecAt_std
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:32:22.518893+00:00
-- url     : https://prove2.me/submissions/85695629-b02a-4908-97f2-14e75e645288

import Mathlib
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_bd.hex_02.Def_Formalism_SharpRestriction_Divisibility_HookProducts_RBTieFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField Module
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.HookProducts Formalism.MainNotions.DIV.HookProducts.RBTie
variable {K : Type} [Field K] [NumberField K] [StarRing K]
  {V W : Type} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
theorem solution {d : ℕ} (v : InfinitePlace K) (x : Fin d → K) :
    Formalism.HermitianLatticesTheory.vecAt (Pi.basisFun K (Fin d)) v x = fun l => v.embedding (x l) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
