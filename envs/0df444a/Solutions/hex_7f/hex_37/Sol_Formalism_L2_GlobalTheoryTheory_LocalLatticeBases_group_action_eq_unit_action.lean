-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.group_action_eq_unit_action
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T20:25:46.560415+00:00
-- url     : https://prove2.me/submissions/d61beea0-5a63-40c0-bec6-eb6ef20ca21c

import Definitions.hex_12.hex_d6.Def_Formalism_LocalToGlobal_Columns_SliceIntegralDeltaNeBot
import Definitions.hex_45.hex_c7.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_RamifiedLatticePropsOfModel
import Definitions.hex_d6.hex_64.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_RamifiedLatticeOfRankSlopeLength
import Definitions.hex_ba.hex_c2.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_SlopeRamifiedInducedPrimeField
import Theorems.hex_52.hex_a4.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_t2sAc_single
import Theorems.hex_b0.hex_27.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_t2sPc_single
import Theorems.hex_36.hex_c9.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_group_action_mulSingle_eq_dilation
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
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
theorem _root_.solution [Fact (D.mem u).A.T.Prime] (Tf : FormsTied D u) (hE : DiamondElementsExist Tf) (g : ∀ v, t2sG D u v) :
    ∀ c, t2sAc Tf hE g c = t2xAc Tf hE (t2sPc g) c := by
  rw [← Finset.univ_prod_mulSingle g]
  refine Finset.prod_induction (fun i => Pi.mulSingle i (g i))
    (fun g : ∀ v, t2sG D u v => ∀ c, t2sAc Tf hE g c = t2xAc Tf hE (t2sPc g) c) ?_ ?_ ?_
  · intro a b ha hb c
    rw [group_action_mul, hb, ha, map_mul, map_mul]
    rfl
  · intro c
    rw [map_one, map_one, map_one]
  · intro v _ c
    rw [t2sAc_single, t2sPc_single, group_action_mulSingle_eq_dilation, MulEquiv.symm_apply_apply]
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
