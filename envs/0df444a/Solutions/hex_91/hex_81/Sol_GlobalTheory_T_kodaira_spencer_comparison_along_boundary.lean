-- Prove2me | solution 1 for GlobalTheory.T.kodaira_spencer_comparison_along_boundary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T15:55:12.709352+00:00
-- url     : https://prove2.me/submissions/8a95bfe3-e7fe-4968-bf73-5cd8869483da

import Definitions.hex_44.hex_9e.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_HodgeBundleWeights_TamagawaNumberSpecialUnitary
import Definitions.hex_cd.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KodairaSpencerComparison
import Definitions.hex_e4.hex_98.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_HodgeBundleWeights_Hypotheses2
import Definitions.hex_9e.hex_db.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_HodgeBundleWeights_ExistsConstantCechKodairaSpencerValue
import Definitions.hex_a1.hex_da.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_HodgeBundleWeights_KodairaSpencerMapCompatibilities
import Definitions.hex_99.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KodairaSpencerComparisonStatement
import Definitions.hex_19.hex_f3.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_HodgeBundleWeights_ExistsKodairaSpencerComparisonLogPole
import Theorems.hex_0c.hex_70.Thm_GlobalTheory_LogPole_exists_kodaira_spencer_comparison_log_pole
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Vanishing GlobalTheory.CompHS
open GlobalTheory.FlagMod (ev frX frVec)
open GlobalTheory.FlagTan (psiSet HIx VIx TIx IsDef IsVert KSIso)
open ReciprocityTheory.ChartRestriction.G.PullbackSections (tv)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory.LogPole
open scoped Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : _root_.GlobalTheory.CovTop.Hypotheses'' → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (TF : TorFlag Xo c), ∃ s : ℚ, s ≠ 0 ∧ KSCompare TF s := by
  first | exact @_root_.GlobalTheory.LogPole.exists_kodaira_spencer_comparison_log_pole | exact _root_.GlobalTheory.LogPole.exists_kodaira_spencer_comparison_log_pole | (intros; apply _root_.GlobalTheory.LogPole.exists_kodaira_spencer_comparison_log_pole <;> assumption)
end _root_.GlobalTheory.T
