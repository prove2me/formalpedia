-- Prove2me | solution 1 for P2M_CrystallineSemistableComparison_Pb_G3_perC_h_k_1809b2bc0e0b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-19T01:51:30.760578+00:00
-- url     : https://prove2.me/submissions/84f73dc6-0dd0-4507-b923-2f59288fc2ae

import Mathlib
import Definitions.hex_48.hex_e5.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusWittActions_TeichmullerCongruence
import Definitions.hex_aa.hex_a9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_StmtPhi
import Definitions.hex_aa.hex_83.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_TiltSectionUnits_FcIsUnitSub
import Definitions.hex_45.hex_d6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusWittActions_FrobeniusNormBounds_MapFrobW
import Definitions.hex_05.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusWittActions_FrobeniusNormBounds_NormLLtOne
import Definitions.hex_9c.hex_05.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusWittActions_FrobeniusNormBounds_FrobAlg
import Theorems.hex_25.hex_7b.Thm_CrystallineSemistableComparison_Pb_G3_perC_hk
import Theorems.hex_4a.hex_13.Thm_CrystallineSemistableComparison_Pb_G3_k_ext
import Theorems.hex_d4.hex_29.Thm_CrystallineSemistableComparison_Pb_G3_frob_alg
import Theorems.hex_25.hex_3a.Thm_CrystallineSemistableComparison_Pb_G3_w_phi
import Theorems.hex_18.hex_70.Thm_CrystallineSemistableComparison_factsC
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TensorProduct GroundTheory.PAdicHodge
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.G3
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
namespace CrystallineSemistableComparison.Pb.G3
theorem _root_.solution (r : Res l K) (x : Wc.K₀ l r.k) : r.perC.φ (r.perC.k x) = r.perC.k (Wc.frob₀ l r.k x) := by
  have hF := (factsC l K r).1
  refine k_ext r (r.perC.φ.comp r.perC.k) (r.perC.k.comp (WittVector.FractionRing.frobeniusRingHom l r.k)) (fun w => ?_) x
  exact (congrArg r.perC.φ (perC_hk r w)).trans ((hF.φ_c _).trans ((congrArg r.perC.c (w_phi r w)).trans
    ((perC_hk r _).symm.trans (congrArg r.perC.k (frob_alg r w).symm))))
end CrystallineSemistableComparison.Pb.G3
