-- Prove2me | solution 1 for GlobalTheory.T.thetaLine_dual_degree_of_keyFormulaPowerForm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:47:00.748776+00:00
-- url     : https://prove2.me/submissions/526b0145-ecbe-4da8-b88a-208b5c08bb72

import Mathlib
import Definitions.hex_48.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ThetaLineDualDegreeOfKeyFormulaPowerForm
import Definitions.hex_ba.hex_11.Def_Formalism_LocalToGlobal_CMDeterminantIdeals_LambdaLowerBound
import Definitions.hex_72.hex_65.Def_ReciprocityTheory_SemistableReduction_LemmaH
import Definitions.hex_6d.hex_9d.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_KeyFormulaPowOfKeyFormula
import Definitions.hex_3d.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ThetaLineDualDegreeOfKeyFormulaPowerFormStatement
import Theorems.hex_bd.hex_f2.Thm_GlobalTheory_thetaLine_dual_deg_of_keyFormulaPow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory IsLocalRing Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.LamCM
open scoped nonZeroDivisors ComplexOrder
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.KeyFormulaPow → ∀ (K : Type) [Field K] [NumberField K] (x : KeyIn K) (T abelian₂ : MLine K), T.Good → abelian₂.Good → (∀ p, KeyLocAt x T abelian₂ p) → (∀ σ, KeyArchAt x T abelian₂ σ) → T.dual.deg = (1 / 2) * abelian₂.dual.deg + (x.P.g : ℝ) / 4 * (Module.finrank ℚ K : ℝ) * Real.log (2 * Real.pi) := by
  first | exact @GlobalTheory.thetaLine_dual_deg_of_keyFormulaPow | exact GlobalTheory.thetaLine_dual_deg_of_keyFormulaPow | (intros; apply GlobalTheory.thetaLine_dual_deg_of_keyFormulaPow <;> assumption)
end _root_.GlobalTheory.T
