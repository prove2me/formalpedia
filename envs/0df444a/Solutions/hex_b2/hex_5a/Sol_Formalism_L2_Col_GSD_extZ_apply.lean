-- Prove2me | solution 1 for Formalism.L2.Col.GSD.extZ_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T11:19:15.15261+00:00
-- url     : https://prove2.me/submissions/593e148b-51eb-4f04-9846-c59dcdf8a8ed

import Mathlib
import Definitions.hex_b1.hex_4b.Def_Formalism_LocalToGlobal_Columns_BrzColLatOneLattice
import Definitions.hex_d2.hex_3a.Def_Formalism_LocalToGlobal_Columns_BrzoPairAtZeroRight
import Theorems.hex_63.hex_58.Thm_Formalism_L2_Col_GSD_resFree_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.HermitianLattices.TraceIntegrality Formalism.HermitianLatticesTheory
variable {K : Type} [Field K] [NumberField K] [StarRing K] (S : GSD K) (h : S.Ok) (hf : S.Free)
open Classical
namespace Formalism.L2.Col
namespace GSD
theorem _root_.solution (c c' : S.Cl) (x : S.V) :
    ((S.extZ h hf c x : S.EqFun) : S.D → S.V) (S.outSec.rep c') = if c' = c then x else 0 := by
  have h1 := congrFun ((S.resFree h S.outSec hf).apply_symm_apply (Pi.single c x)) c'
  rw [GSD.resFree_apply] at h1
  rw [Pi.single_apply] at h1
  exact h1
end GSD
end Formalism.L2.Col
