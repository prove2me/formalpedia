-- Prove2me | solution 1 for Formalism.L2.Col.GFam.subMat_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T12:07:31.23516+00:00
-- url     : https://prove2.me/submissions/b950d7fb-5fce-4a5a-aa02-e5f3231894c7

import Mathlib
import Definitions.hex_f3.hex_2b.Def_Formalism_LocalToGlobal_Columns_ToHLat
import Definitions.hex_bf.hex_77.Def_Formalism_LocalToGlobal_Columns_ToHLatLemmas
import Definitions.hex_ab.hex_35.Def_Formalism_LocalToGlobal_Columns_FiniteDimensionalForms
import Theorems.hex_df.hex_d7.Thm_Formalism_L2_DIV_subspace_image_spec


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
open Formalism.L2.Col.GFam
variable {K : Type} [Field K] [NumberField K] [StarRing K] (F : GFam K)
namespace Formalism.L2.Col.GFam
theorem _root_.solution (h : F.Ok) (U : Submodule K F.Forms) : Function.Injective (F.subMat h U).mulVec :=
  (subspace_image_spec K _ (F.subZ h U)).1
end Formalism.L2.Col.GFam
