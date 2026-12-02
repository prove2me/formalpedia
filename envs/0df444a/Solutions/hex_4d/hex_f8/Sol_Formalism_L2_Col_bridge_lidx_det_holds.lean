-- Prove2me | solution 1 for Formalism.L2.Col.bridge_lidx_det_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T10:35:30.122029+00:00
-- url     : https://prove2.me/submissions/0ef21734-d34d-468f-9683-ffd8ff9a9925

import Definitions.hex_eb.hex_6b.Def_Formalism_LocalToGlobal_Columns_AlgebraMapMemMaximalIdealPowIff
import Definitions.hex_db.hex_35.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_ExistsNsmulMem
import Definitions.hex_6d.hex_b0.Def_Formalism_SizeWindowBrackets_SBrDiv
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_e2.hex_c1.Def_Formalism_LocalRingCardinality_DataForms
import Definitions.hex_ca.hex_55.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Places
import Definitions.hex_78.hex_6c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IndexBasic
import Definitions.hex_66.hex_41.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_InvariantKernelTraceVanishes
import Definitions.hex_15.hex_69.Def_Formalism_LocalRingCardinality_DataIdx
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_c6.hex_61.Def_Formalism_SizeWindowBrackets_JointCSlopeExists
import Definitions.hex_9b.hex_3e.Def_Formalism_LocalToGlobal_GlobalTheory_IsResidueClassZero
import Definitions.hex_2f.hex_54.Def_Formalism_LocalToGlobal_Columns_LocWLemmas
import Theorems.hex_4f.hex_14.Thm_Formalism_L2_Col_lidxW_eq_vAdd_det
import Theorems.hex_7b.hex_79.Thm_Formalism_L2_Col_atW_map
import Theorems.hex_e2.hex_5d.Thm_Formalism_L2_Col_atW_restrictScalars
import Theorems.hex_64.hex_91.Thm_Formalism_L2_Col_lidxW_eq_lidx


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
variable {K : Type} [Field K] [NumberField K]
open Formalism.BasicNotions (vAdd)
variable {V : Type} [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
namespace Formalism.L2.Col
theorem _root_.solution : Formalism.BasicNotions.bridge_lidx_det := by
  intro K V _ _ _ _ _ _ _ w A B γ hA h
  rw [← lidxW_eq_lidx]
  refine lidxW_eq_vAdd_det w A B γ hA.fg hA.span_eq_top ?_
  rw [← atW_map]
  apply Submodule.restrictScalars_injective (𝓞 K)
  rw [atW_restrictScalars, atW_restrictScalars]
  exact h
end Formalism.L2.Col
