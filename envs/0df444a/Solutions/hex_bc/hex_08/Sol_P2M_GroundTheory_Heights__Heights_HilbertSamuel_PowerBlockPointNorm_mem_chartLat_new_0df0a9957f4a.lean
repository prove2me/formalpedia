-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockPointNorm_mem_chartLat_new_0df0a9957f4a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:46:04.214136+00:00
-- url     : https://prove2.me/submissions/a7181608-a05d-4e8b-9aaa-e0d48330e574

import Mathlib
import Definitions.hex_5f.hex_38.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPowerBlockPointNorm
import Definitions.hex_25.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionPointValue
import Definitions.hex_e3.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLocalRep
import Definitions.hex_a4.hex_81.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPowerBlockPointNorm
import Theorems.hex_dd.hex_00.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockPointNorm_pn_aeval_mem_afd2350f445f
import Theorems.hex_03.hex_04.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockPointNorm_aeval_scale_new_906bbf79c4a6

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.PowerBlockPointNorm
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.PowerBlockPointNorm
theorem _root_.solution {y : (Σ k, ι k) → Ω} {a : K → ℤ} {m N q : ℕ} {v : Fin N → Ω}
    (hv : ∀ j, v j ∈ chartLat y a m) {F : MRing (addIdx ι N)} (hF : IsMultiHomog F (blockDeg (none : Option K) q)) :
    aeval (addBlock y v) F ∈ chartLat y a (m * q) := by
  refine fun c hc => ?_
  have hpow : ∏ k, y ⟨k, c k⟩ ^ (-(((m * q : ℕ) : ℤ) * a k)) = (∏ k, y ⟨k, c k⟩ ^ (-((m : ℤ) * a k))) ^ q := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [← zpow_natCast, ← zpow_mul]
    congr 1
    push_cast
    ring
  rw [hpow, mul_comm, ← aeval_scale_new hF (newSubst fun j => (∏ k, y ⟨k, c k⟩ ^ (-((m : ℤ) * a k))) * v j)
    (addBlock y v) _ fun j => rfl]
  refine pn_aeval_mem _ _ (fun p => ?_) F
  rcases p with ⟨_ | k, i⟩
  · show (∏ k, y ⟨k, c k⟩ ^ (-((m : ℤ) * a k))) * v i ∈ chartRingZ y c
    rw [mul_comm]
    exact hv i c hc
  · exact zero_mem _
end GroundTheory.Heights₂.Heights.HilbertSamuel.PowerBlockPointNorm
