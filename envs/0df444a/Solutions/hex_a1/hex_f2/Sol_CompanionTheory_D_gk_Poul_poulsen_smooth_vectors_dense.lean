-- Prove2me | solution 1 for CompanionTheory.D.gk.Poul.poulsen_smooth_vectors_dense
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T07:12:30.003231+00:00
-- url     : https://prove2.me/submissions/f08ba27d-9351-459c-93f2-dd67320fac51

import Definitions.hex_02.hex_71.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_HaarBumpFunctions_ExistsIsBump
import Definitions.hex_f9.hex_c7.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_SmoothCyclicVectors_SmoothCyc
import Definitions.hex_8c.hex_c4.Def_CompanionTheory_AutomorphicTheory_SchurLimitBounds_SchurOrthogonality_SchurH
import Definitions.hex_b0.hex_29.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FormalDegreeSquareIntegrable_Unimod
import Definitions.hex_b2.hex_a5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightUniqueness_HpkMulMulHpkApply
import Definitions.hex_7d.hex_13.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeries__Poulsen_b54a5a55a6942064
import Definitions.hex_d6.hex_e1.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_HaarBumpFunctions_PoulsenSmoothVectorsDense
import Theorems.hex_e8.hex_f7.Thm_CompanionTheory_D_gk_Poul_exists_op
import Theorems.hex_f8.hex_4f.Thm_CompanionTheory_D_gk_Poul_vanish_or_equiv
import Theorems.hex_34.hex_4a.Thm_CompanionTheory_D_gk_Poul_IsInv_exists_op
import Theorems.hex_d4.hex_ea.Thm_CompanionTheory_LimBd_SchurHpk_isIrredOn_of_ds
import Theorems.hex_a0.hex_5b.Thm_CompanionTheory_LimBd_SchurHpk_isURepOn_of_ds
import Theorems.hex_f4.hex_71.Thm_CompanionTheory_LimBd_SchurHpk_toURep_irred
import Theorems.hex_bd.hex_ac.Thm_CompanionTheory_LimBd_URep_UnitaryRep_IsIrreducible_exists_eq_smul_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology Set MeasureTheory MeasureTheory.Measure
open scoped InnerProductSpace
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.Poul
open PI PI.UpqRep CompanionTheory.D.Upq.ModEx CompanionTheory.D.Upq.Sm CompanionTheory.D.gk.admitted CompanionTheory.LimBd
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
namespace CompanionTheory.D.gk.Poul
theorem _root_.solution : BranchingSupport.Poulsen := by
  intro k r ε mu mu' R R' hR hR'
  refine ⟨fun B hB => ?_, fun B hB => vanish_or_equiv hR hR' hB⟩
  obtain ⟨T, hT, hTB⟩ := exists_op hR hR hB
  obtain ⟨P, hP, hDS⟩ := id hR.2
  have := hDS.2.1
  obtain ⟨c, hc⟩ := (SchurHpk.toURep_irred hP.1 R.σ (SchurHpk.isURepOn_of_ds hR.2)
    (SchurHpk.isIrredOn_of_ds hR.2)).exists_eq_smul_one (T := T) fun g v => hT _ (SchurHpk.iota_mem hP.1 g) v
  refine ⟨star c, fun x hx y hy => ?_⟩
  rw [hTB x hx y hy, hc]
  show ⟪c • y, x⟫_ℂ = _
  rw [inner_smul_left]
  rfl
end CompanionTheory.D.gk.Poul
