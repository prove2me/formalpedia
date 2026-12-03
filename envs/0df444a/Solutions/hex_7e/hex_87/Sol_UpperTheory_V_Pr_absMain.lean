-- Prove2me | solution 1 for UpperTheory.V.Pr.absMain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T21:38:16.504235+00:00
-- url     : https://prove2.me/submissions/f26e0259-4437-442c-bff9-4225a6512280

import Definitions.hex_8c.hex_bf.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_SecondThirdPrimeConditionTransferAlt
import Definitions.hex_22.hex_7b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_PxIsCont
import Definitions.hex_74.hex_b2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_FinLamOf
import Definitions.hex_13.hex_8e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_FirstPrimeConditionTransfer
import Definitions.hex_aa.hex_58.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_SecondThirdPrimeConditionTransfer
import Definitions.hex_75.hex_60.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_SeedOf
import Definitions.hex_7a.hex_3b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_GoodPtOf
import Definitions.hex_70.hex_11.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_ComponentsGoodRankTwo
import Definitions.hex_46.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_PropagationTheoremGL3
import Definitions.hex_f0.hex_ef.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_FinPtOf
import Definitions.hex_70.hex_4e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_AbsMain
import Theorems.hex_2f.hex_f5.Thm_UpperTheory_V_Pr_components_good_rank_three
import Theorems.hex_c4.hex_c5.Thm_UpperTheory_V_Pr_components_good_rank_two
import Theorems.hex_26.hex_19.Thm_UpperTheory_V_Pr_finLamOf
import Theorems.hex_1e.hex_91.Thm_UpperTheory_V_Pr_finPtOf
import Theorems.hex_73.hex_45.Thm_UpperTheory_V_Pr_goodPtOf
import Theorems.hex_66.hex_f0.Thm_UpperTheory_V_Pr_p1Of
import Theorems.hex_73.hex_9d.Thm_UpperTheory_V_Pr_phiEx
import Theorems.hex_ea.hex_81.Thm_UpperTheory_V_Pr_rankThree_deformationSetup_splitting_condition
import Theorems.hex_2a.hex_01.Thm_UpperTheory_V_Pr_seedOf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace UpperTheory.V.Pr
theorem _root_.solution :
    UpperTheory.V.Pr.AbsMain := by
  intro l _ O _ _ _ _ _ F T₂ T₃ J₂ J₃ m₂ m₃
  obtain ⟨Φ₂, hΦ₂, hs₂⟩ := UpperTheory.V.Pr.phiEx l O F 2 T₂
  obtain ⟨Φ₃, hΦ₃, hs₃⟩ := UpperTheory.V.Pr.phiEx l O F 3 T₃
  obtain ⟨Λ₂, hΛ₂⟩ := m₂.fin
  obtain ⟨Λ₃, hΛ₃⟩ := m₃.fin
  have fl₂ := UpperTheory.V.Pr.finLamOf l O F 2 T₂ Φ₂ hΦ₂ hs₂ Λ₂ J₂ hΛ₂
  have fl₃ := UpperTheory.V.Pr.finLamOf l O F 3 T₃ Φ₃ hΦ₃ hs₃ Λ₃ J₃ hΛ₃
  have p₂ := UpperTheory.V.Pr.p1Of l O F 2 T₂ Φ₂ hΦ₂ m₂.n4 J₂ m₂.p1
  have p₃ := UpperTheory.V.Pr.p1Of l O F 3 T₃ Φ₃ hΦ₃ m₃.n4 J₃ m₃.p1
  have q₃ := UpperTheory.V.Pr.rankThree_deformationSetup_splitting_condition l O F T₃ Φ₃ hΦ₃ m₃.n4 J₃ m₃.p3
  have s₂ := UpperTheory.V.Pr.seedOf l O F 2 T₂ Φ₂ hΦ₂ J₂ m₂.unr m₂.dim m₂.seed
  have s₃ := UpperTheory.V.Pr.seedOf l O F 3 T₃ Φ₃ hΦ₃ J₃ m₃.unr m₃.dim m₃.seed
  have g₂ := UpperTheory.V.Pr.components_good_rank_two l O F T₂.C₀ T₂.ok T₂.big T₂.S _ fl₂ p₂ s₂
  obtain ⟨g₃, off⟩ := UpperTheory.V.Pr.components_good_rank_three l O F T₃.C₀ T₃.ok T₃.big T₂.S _ fl₂ g₂ T₃.S _ fl₃ p₃ q₃ s₃
  exact ⟨UpperTheory.V.Pr.goodPtOf l O F 2 T₂ Φ₂ hΦ₂ J₂ g₂,
    UpperTheory.V.Pr.goodPtOf l O F 3 T₃ Φ₃ hΦ₃ J₃ g₃,
    UpperTheory.V.Pr.finPtOf l O F T₃.C₀ T₃.ok T₃.S off⟩
end UpperTheory.V.Pr
