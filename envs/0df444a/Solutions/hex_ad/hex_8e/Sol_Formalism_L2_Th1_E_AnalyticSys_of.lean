-- Prove2me | solution 1 for Formalism.L2.Th1.E.AnalyticSys_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T05:40:51.854824+00:00
-- url     : https://prove2.me/submissions/97ea7c37-7286-4cc9-90ef-eee5625d2b16

import Definitions.hex_dc.hex_5a.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementA
import Definitions.hex_10.hex_93.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_IsogenyFormulaInstance
import Definitions.hex_f0.hex_88.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_AnalyticIdentityTheorems_TaylorSigma
import Definitions.hex_04.hex_89.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_AnalyticIdentityTheorems_Bridge
import Definitions.hex_13.hex_46.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_BridgeTwoMore
import Definitions.hex_91.hex_ba.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_FinalB
import Definitions.hex_e8.hex_a0.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_BaseChangeCompatible
import Definitions.hex_ac.hex_c1.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_AnaSys
import Theorems.hex_75.hex_7b.Thm_Formalism_L2_Th1_E_AnaSys_cc_gT
import Theorems.hex_a4.hex_b9.Thm_Formalism_L2_Th1_E_AnaSys_opU_zero_ne
import Theorems.hex_20.hex_a6.Thm_Formalism_L2_Th1_E_AnaSys_gT_mem
import Theorems.hex_9a.hex_a3.Thm_Formalism_L2_Th1_E_AnaSys_ptOf_zero_iff
import Theorems.hex_a1.hex_61.Thm_Formalism_L2_Th1_E_AnaSys_prod_notMem
import Theorems.hex_83.hex_d1.Thm_Formalism_L2_Th1_E_AnaSys_prod_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.E
namespace Formalism.L2.Th1.E
theorem _root_.solution (hT : TransWpBridge) : AnalyticSys := by
  intro l _ L ι π hπ
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    rw [hπ] at ht
    exact AnaSys.gT_mem l L ι t ((AnaSys.ptOf_zero_iff l L ι t).1 ht)
  · intro t ht
    rw [hπ] at ht
    rw [AnaSys.cc_gT]
    intro h
    have h' : Formalism.L2.Th1.F.opU L t (Formalism.L2.Th1.F.sgStar L) 0 = 0 := by
      apply ι.injective
      rw [h, map_zero]
    exact AnaSys.opU_zero_ne L t (fun hm => ht ((AnaSys.ptOf_zero_iff l L ι t).2 hm)) h'
  · intro P Q hQ
    rw [hπ] at hQ
    have hQ' : Q ∉ L.lattice := fun hm => hQ ((AnaSys.ptOf_zero_iff l L ι Q).2 hm)
    rw [hπ Q, hπ P]
    by_cases hP : P ∈ L.lattice
    · exact AnaSys.prod_mem l L ι P Q hQ' hP
    · exact AnaSys.prod_notMem l L ι hT P Q hQ' hP
end Formalism.L2.Th1.E
