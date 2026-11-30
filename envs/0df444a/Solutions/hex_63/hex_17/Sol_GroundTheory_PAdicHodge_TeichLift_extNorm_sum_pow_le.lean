-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.extNorm_sum_pow_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:43:52.38894+00:00
-- url     : https://prove2.me/submissions/098b417e-5c12-45d9-b398-9527c18fa354

import Mathlib
import Definitions.hex_c0.hex_3d.Def_GroundTheory_PAdicHodge_ExtRobbaEigenStep
import Definitions.hex_31.hex_0f.Def_GroundTheory_PAdicHodge_ExtRobbaEigen
import Theorems.hex_17.hex_63.Thm_GroundTheory_PAdicHodge_TeichLift_max_pow_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open Laurent Filter Topology UniformSpace
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution {σ : Set.Ioo (0 : ℝ) 1} (ρ : Set.Ioc (0 : ℝ) σ) {ι : Type*} (s : Finset ι)
    (f : ι → T.RobbaExt σ) {q : ℕ} (hq : q ≠ 0) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ i ∈ s, T.extNorm σ ρ (f i) ^ q ≤ M) : T.extNorm σ ρ (∑ i ∈ s, f i) ^ q ≤ M := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, extNorm_zero, zero_pow hq]; exact hM
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (pow_le_pow_left₀ (T.extNorm_nonneg _ _) (T.extNorm_add_le ρ _ _) _).trans
      (max_pow_le (T.extNorm_nonneg _ _) (T.extNorm_nonneg _ _) (h i (Finset.mem_insert_self i s))
        (ih fun j hj => h j (Finset.mem_insert_of_mem hj)))
end GroundTheory.PAdicHodge.TeichLift
