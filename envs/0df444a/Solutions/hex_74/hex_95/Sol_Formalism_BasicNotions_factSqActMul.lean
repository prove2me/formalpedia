-- Prove2me | solution 1 for Formalism.BasicNotions.factSqActMul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T05:02:19.262422+00:00
-- url     : https://prove2.me/submissions/be391f01-9328-494e-88da-8ab5301bacb5

import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_9f.hex_94.Def_Formalism_ThetaLiftIndependence_FinalThetaLiftAMFKIndep
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_bf.hex_30.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameCyclicGenerator
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_34.hex_6a.Def_Formalism_GradedWeylDivisibility_FinalB
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_0a.hex_ee.Def_Formalism_GradedWeylDivisibility_StatementE
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Theorems.hex_ea.hex_03.Thm_Formalism_BasicNotions_detPow_mul
import Theorems.hex_10.hex_a4.Thm_Formalism_BasicNotions_rowAct_tr_eq
import Theorems.hex_07.hex_1e.Thm_Formalism_BasicNotions_invTr_mul
import Theorems.hex_e8.hex_4e.Thm_Formalism_UG_Final_DwActMul
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions
open NumberField IsDedekindDomain
namespace Formalism.BasicNotions
theorem _root_.solution : FactSqActMul := by
  intro R _ N lam g h f
  have hmul := Formalism.UG.Final.DwActMul R N N
  refine ⟨?_, ?_⟩
  · unfold sqAct
    rw [rowAct_tr_eq, rowAct_tr_eq, rowAct_tr_eq, invTr_mul, (hmul _ _).1, AlgHom.comp_apply,
      map_smul, smul_smul, detPow_mul]
  · unfold roundAct
    rw [(hmul g h).1, AlgHom.comp_apply, map_smul, smul_smul, detPow_mul]
end Formalism.BasicNotions
