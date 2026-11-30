-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.SmoothExt.proj_diag_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:44:41.116138+00:00
-- url     : https://prove2.me/submissions/49741cbb-62de-4b88-a1d6-9765f5aeb64b

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_39.hex_04.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_AgreementIffGuarded
import Definitions.hex_fd.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PHermExtend
import Definitions.hex_53.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedA
import Definitions.hex_f7.hex_22.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedB
import Definitions.hex_cd.hex_39.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SmoothFunctionAsDegreeZeroMetric
import Theorems.hex_f6.hex_09.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermExtend_blkSq_pos_d9d62fdd0810


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ContDiff
set_option maxSynthPendingDepth 1
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB
open GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Manifold
local notation "𝕟" => ((⊤ : ℕ∞) : WithTop ℕ∞)
open GlobalTheory.CompanionTheory.Ar.PB.SmoothExt
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GlobalTheory.CompanionTheory.Ar.PB.SmoothExt
theorem _root_.solution {p : (k : K) → ι k} {z : (Σ k, ι k) → ℂ} (hz : ∀ k, z ⟨k, p k⟩ ≠ 0) (k : K) :
    HermExtend.proj z ⟨k, (p k, p k)⟩ ≠ 0 := by
  have hb : z ∈ HermExtend.blocksNe ι := fun k => ⟨p k, hz k⟩
  have hn : ((HermExtend.blkSq z k : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (HermExtend.blkSq_pos hb k).ne'
  exact mul_ne_zero (mul_ne_zero (hz k) ((map_ne_zero _).2 (hz k))) (inv_ne_zero hn)
end GlobalTheory.CompanionTheory.Ar.PB.SmoothExt
