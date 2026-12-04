-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.class_rep_group_elem_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T06:39:34.063897+00:00
-- url     : https://prove2.me/submissions/63058b38-503b-4157-b949-83c57ad8845a

import Definitions.hex_12.hex_d6.Def_Formalism_LocalToGlobal_Columns_SliceIntegralDeltaNeBot
import Definitions.hex_45.hex_c7.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_RamifiedLatticePropsOfModel
import Definitions.hex_d6.hex_64.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_RamifiedLatticeOfRankSlopeLength
import Definitions.hex_ba.hex_c2.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_SlopeRamifiedInducedPrimeField
import Theorems.hex_c0.hex_64.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_class_rep_group_elem_spec
import Theorems.hex_c3.hex_f4.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_group_action_injective
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions Formalism.HN Formalism.HermitianLatticesTheory Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.L2.Col NumberField Module
variable {D : D7} {u : D.what₂.Word}
open Classical Formalism.L2.Forms
variable (Tf : FormsTied D u) (hE : DiamondElementsExist Tf)
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
theorem _root_.solution (hS : Formalism.MainNotions.product_first_zeroth_parts.admS D u) {g : ∀ v, t2sG D u v} {c : (D.mem u).C.cls 0}
    (h : t2sAc Tf hE g c = t2sRep Tf hE c) : g = t2sH Tf hE c :=
  group_action_injective Tf hE hS (h.trans (class_rep_group_elem_spec Tf hE c).symm)
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
