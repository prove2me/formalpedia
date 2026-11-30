-- Prove2me | solution 1 for GlobalTheory.ModelLatticeCheck.intersectionNumber_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T15:23:52.946574+00:00
-- url     : https://prove2.me/submissions/a5908324-62c6-45fe-a81b-31575188e85c

import Mathlib
import Definitions.hex_ec.hex_f5.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_ArcWitnessExistence_DataXOfModel
import Definitions.hex_bb.hex_ed.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_ModelLatIn
import Definitions.hex_84.hex_76.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsRankOneCuspLatticeDataOfPrincipal
import Definitions.hex_b8.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CoreArithmeticGroupContainsPrincipalCongruence
import Definitions.hex_33.hex_5f.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_LatticeAndConstantUnique
import Theorems.hex_0f.hex_16.Thm_GlobalTheory_ModelLatticeCheck_holds_by_value
import Theorems.hex_45.hex_71.Thm_GlobalTheory_ModelLatticeCheck_log_absNorm_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj
open GlobalTheory GlobalTheory.ModelLatticeCheck
namespace GlobalTheory.ModelLatticeCheck
theorem _root_.solution (D : D7) (T : Top D) (j : ℕ) : Formalism.L2.Pj.QAt.DataXOfModelSt T j := by
  intro h _ hj large₂ w hrows _ σ hσ k
  obtain ⟨X, ⟨h1, h2, h3⟩, -, hA, hC⟩ := holds_by_value D T.toCore h j hj σ hσ k
  refine ⟨X, h1, h2, ?_, ?_, h3⟩
  · rw [hA]; exact log_absNorm_le D
  · rw [hC]; exact hrows.2.2.2.1
end GlobalTheory.ModelLatticeCheck
