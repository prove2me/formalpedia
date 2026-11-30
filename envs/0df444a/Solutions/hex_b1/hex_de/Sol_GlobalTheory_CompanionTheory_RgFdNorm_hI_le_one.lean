-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgFdNorm.hI_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T17:14:37.661591+00:00
-- url     : https://prove2.me/submissions/0165e2fb-c625-45a0-be33-c015e954a12e

import Mathlib
import Definitions.hex_ab.hex_62.Def_Development_WeilBound_RepresentationTheoryGL_FormalDegree_FormalDegreeHilbert_HlamStable
import Definitions.hex_65.hex_6a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Exists
import Definitions.hex_94.hex_ba.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_KSchur
import Definitions.hex_49.hex_2f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_PolarHaar
import Definitions.hex_9d.hex_65.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_FdConsA
import Definitions.hex_ee.hex_17.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarMirror
import Definitions.hex_97.hex_15.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_ExpInPPosDef
import Definitions.hex_08.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormInductionOfEstimates
import Theorems.hex_ff.hex_b5.Thm_GlobalTheory_CompanionTheory_RgFdNorm_cK_le_one
import Theorems.hex_36.hex_64.Thm_GlobalTheory_CompanionTheory_RgFdNorm_posDef_pP
import Theorems.hex_06.hex_00.Thm_GlobalTheory_CompanionTheory_RgFdNorm_phiK_le_one
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_87.hex_ca.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_b2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset
open scoped InnerProductSpace ENNReal ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgFdNorm
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7 PositivityTheory.RgFd
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.RgFdNorm
theorem _root_.solution (hP : HsPol) (hM : PhiMul) (hL : PhiLe) {ε : Fin n → Bool} {Λ : Fin n → ℝ}
    (T : KType ε Λ) (g : UJ ε) (p : KG ε × KG ε) : hI T (Dz n) (pP (toM g)) p ≤ 1 := by
  have hx := posDef_pP hP g
  have a1 := (hM n ε (Dz n) 0 _ hx p.1).1
  have a2 := (hM n ε (Dz n) 0 _ hx p.2).1
  have b1 := phiK_le_one hP hL g p.1
  have b2 := phiK_le_one hP hL g p.2
  have c0 : 0 ≤ cK T (p.1⁻¹ * p.2) := norm_nonneg _
  have c1 := cK_le_one T (p.1⁻¹ * p.2)
  unfold hI
  have e1 : phiK (Dz n) (pP (toM g)) p.1 * phiK (Dz n) (pP (toM g)) p.2 ≤ 1 :=
    mul_le_one₀ b1 a2.le b2
  have e2 : cK T (p.1⁻¹ * p.2) ^ 2 ≤ 1 := pow_le_one₀ c0 c1
  exact mul_le_one₀ e1 (by positivity) e2
end GlobalTheory.CompanionTheory.RgFdNorm
