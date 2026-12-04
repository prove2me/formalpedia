-- Prove2me | solution 1 for GlobalTheory.EtaInt.etVal_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T15:13:37.783132+00:00
-- url     : https://prove2.me/submissions/f320e885-7a18-4d94-bf2b-d7f0c24a3526

import Mathlib
import Definitions.hex_1b.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_TorusSections_IsTorusOf
import Definitions.hex_b7.hex_9d.Def_Formalism_LocalToGlobal_ProjectiveLattices_EtArch
import Definitions.hex_eb.hex_29.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridge
import Definitions.hex_8f.hex_61.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostSize
import Definitions.hex_32.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompHt
import Definitions.hex_6e.hex_1b.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegularityR1ValuedPoints
import Definitions.hex_da.hex_24.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ETExSt
import Definitions.hex_43.hex_ed.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_SupBoundPageRows
import Definitions.hex_4e.hex_68.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_FormAtOfClause
import Definitions.hex_ed.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_EtValIntegral
import Theorems.hex_06.hex_29.Thm_Formalism_L2_PjFree_nonneg_iff_of_liesTotal
import Theorems.hex_ac.hex_d0.Thm_Formalism_L2_Pj_In66_liesTotal
import Theorems.hex_e4.hex_66.Thm_Formalism_L2_Pj_nonneg_iff_of_liesTotal
import Theorems.hex_e1.hex_96.Thm_Formalism_L2_Pj_recPJ_vAt_inc
import Theorems.hex_67.hex_2f.Thm_GlobalTheory_EtaValuationTest_mem_Mlat
import Theorems.hex_e3.hex_5f.Thm_GlobalTheory_EtaValuationTest_phiC_nonneg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.EtaForm GlobalTheory.EtaAn
open GlobalTheory GlobalTheory.EtaInt
namespace GlobalTheory.EtaInt
theorem _root_.solution :
    ∀ (D : D7) (T : Top D) (h : LawsP T) (j : ℕ) (hj : InR D j) (i : ℕ) (η : (recB h.toLawsCore).Cusp j (wEt D j i)), (Formalism.MainNotions.ModuliIntegralCharts.H1.EtVal (recPJ h j hj) i η ↔ Formalism.L2.Pj.EtVal h j hj i η) ∧ (∀ la (y : (recPJ h j hj).Pt la), 0 ≤ (recPJ h j hj).phiC la y) ∧ (Formalism.L2.Pj.EtVal h j hj i η → IntAlg η.1 ∧ η ∈ (recB h.toLawsCore).Mlat j (wEt D j i)) := by
  intro D T h j hj i η
  refine ⟨Iff.rfl, GlobalTheory.EtaValuationTest.phiC_nonneg _, fun hv => ?_⟩
  have hm : η ∈ (recB h.toLawsCore).Mlat j (wEt D j i) :=
    GlobalTheory.EtaValuationTest.mem_Mlat (recPJ h j hj) i η hv
  refine ⟨?_, hm⟩
  have h0 := ((recPJ h j hj).Mlat_eq _ η).1 hm
  refine (nonneg_iff_of_liesTotal (T.G.liesTotal h.points_condition h.bc66 hj) η.1).2 fun la y => ?_
  exact le_of_le_of_eq (h0 la y) (recPJ_vAt_inc h j hj la y _ η)
end GlobalTheory.EtaInt
