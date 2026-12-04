-- Prove2me | solution 1 for Formalism.L2.Col.GFamS.PosH.met
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T16:23:58.298522+00:00
-- url     : https://prove2.me/submissions/99836cb9-af31-47f0-b0a6-62dedffc5918

import Mathlib
import Definitions.hex_ab.hex_35.Def_Formalism_LocalToGlobal_Columns_FiniteDimensionalForms
import Definitions.hex_31.hex_37.Def_Formalism_LocalToGlobal_Columns_GFamS
import Definitions.hex_97.hex_da.Def_Formalism_LocalToGlobal_Columns_GFamSH
import Theorems.hex_0b.hex_34.Thm_Formalism_L2_DIV_frameOfSpec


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
open Formalism.BasicNotions Formalism.DivisionValues Formalism.L2.DIV Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.HermitianLatticesTheory
open Formalism.L2.Col.GFamS
variable {K : Type} [Field K] [NumberField K] [StarRing K] (F : GFamS K)
variable {F}
namespace Formalism.L2.Col.GFamS
namespace PosH
theorem _root_.solution {h : F.Ok} (hp : F.PosH h) (v : InfinitePlace K) :
    metOf (stdFrame (F.hGram h) v) = (F.hGram h).map v.embedding := (frameOfSpec _ _ (hp v)).2
end PosH
end Formalism.L2.Col.GFamS
