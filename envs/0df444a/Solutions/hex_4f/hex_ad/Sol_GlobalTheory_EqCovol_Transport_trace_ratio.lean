-- Prove2me | solution 1 for GlobalTheory.EqCovol.Transport.trace_ratio
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T01:52:42.743067+00:00
-- url     : https://prove2.me/submissions/5b5e0c21-1a95-4f91-8d8e-d33833cc4c23

import Mathlib
import Definitions.hex_38.hex_73.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FirstIndexEqOfUnfolded
import Definitions.hex_f3.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSelfDualTr
import Definitions.hex_b9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CovolumeEqOfRealUnitaryConj
import Definitions.hex_aa.hex_df.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FiniteResidueFieldAdicCompletionIntegers
import Definitions.hex_8c.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LandherrStOfHasseNormSt
import Definitions.hex_88.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HasseNormTheoremQuadraticExtension
import Definitions.hex_8b.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTransportSelfDualDataOneHermitianSpace
import Theorems.hex_66.hex_76.Thm_P2M_GlobalTheory_EqCovol_Transport___mul_ratio_0a7f705d8ffd
import Theorems.hex_2c.hex_cd.Thm_GlobalTheory_AmpleLocal_Sc_ratio
import Theorems.hex_50.hex_d4.Thm_GlobalTheory_GenDescent_Compat_ratio
import Theorems.hex_f9.hex_50.Thm_GlobalTheory_ThetaFamily_IsFibreFrame_ratio
import Theorems.hex_de.hex_8a.Thm_GlobalTheory_UT_CoefField_HE_ratio


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped ENNReal Matrix nonZeroDivisors
open GlobalTheory GlobalTheory.EqCovol GlobalTheory.EqCovol.Transport
open GlobalTheory.CovolConj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
namespace GlobalTheory.EqCovol.Transport
theorem _root_.solution (X Y : Data E r) (a : E) :
    (∃ n : ℤ, Algebra.trace ℚ E (-Y.ξ0 * (ratio X Y * a)) = n) ↔ ∃ n : ℤ, Algebra.trace ℚ E (-X.ξ0 * a) = n := by
  rcases ξ_mul_ratio X Y with e | e
  · rw [← e]; ring_nf
  · have : -Y.ξ0 * (ratio X Y * a) = -(-X.ξ0 * a) := by linear_combination (-a) * e
    rw [this, map_neg]
    exact ⟨fun ⟨n, h⟩ => ⟨-n, by push_cast; linarith⟩, fun ⟨n, h⟩ => ⟨-n, by push_cast; linarith⟩⟩
end GlobalTheory.EqCovol.Transport
