-- Prove2me | solution 1 for Formalism.L2.SG.NGCut.NormalVectorPairings.flag_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T01:07:30.59404+00:00
-- url     : https://prove2.me/submissions/2bb7b38e-6214-4481-aae9-73da809e9d15

import Mathlib
import Definitions.hex_f1.hex_0b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_UnitaryNormalVectorCount
import Definitions.hex_6c.hex_9e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_TauExists
import Definitions.hex_52.hex_e8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SymmMemOfMem
import Theorems.hex_cd.hex_15.Thm_Formalism_L2_SG_NGCut_NormalVectorPairings_symm_mem_of_mem
import Theorems.hex_95.hex_2b.Thm_Formalism_L2_SG_NGCut_NormalVectorPairings_flag_pres
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_26.hex_53.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_Carry_symm_8d5f0ee26747


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Module Matrix
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.FourierDecayAlt
  Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.NGCut Formalism.L2.SG.TermOp
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NGCut Formalism.L2.SG.NGCut.NormalVectorPairings
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {T : D.host.E} (F : LFlag (VS D) D.R.rS T)
namespace Formalism.L2.SG.NGCut.NormalVectorPairings
theorem _root_.solution {s : (VS D).V ≃ₗ[D.host.E] (VS D).V} (hs : ∀ j, ∀ x ∈ Xflag F (j + 1), s x - x ∈ Xflag F j) :
    ∀ j, ∀ x ∈ Xflag F (j + 1), s.symm x - x ∈ Xflag F j := by
  intro j x hx
  have hy : s.symm x ∈ Xflag F (j + 1) :=
    symm_mem_of_mem s (Xflag F (j + 1)) (flag_pres F hs (j + 1)) x hx
  have h1 := hs j (s.symm x) hy
  rw [LinearEquiv.apply_symm_apply] at h1
  have h2 := Submodule.neg_mem _ h1
  rwa [neg_sub] at h2
end Formalism.L2.SG.NGCut.NormalVectorPairings
