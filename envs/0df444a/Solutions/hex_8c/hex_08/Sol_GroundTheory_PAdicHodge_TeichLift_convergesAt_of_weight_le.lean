-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.convergesAt_of_weight_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T07:49:05.362305+00:00
-- url     : https://prove2.me/submissions/776e771e-b853-4862-a1d9-b7d9469d4c02

import Mathlib
import Definitions.hex_ee.hex_3d.Def_GroundTheory_PAdicHodge_ExtRobbaUnion
import Definitions.hex_b2.hex_c9.Def_GroundTheory_PAdicHodge_ExtRobbaUnits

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
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
variable {ρ1 : Set.Ioo (0 : ℝ) 1}
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution {X : Γ} {ρ ρ' C' : ℝ} (hρ : 0 < ρ) (hρρ' : ρ < ρ')
    (h : ∀ m : ℕ, ‖T.coeff X m‖ * ρ' ^ (m : ℤ) ≤ C') : ConvergesAt (T.zcoeff X) ρ := by
  have hρ' : 0 < ρ' := hρ.trans hρρ'
  have hq : ρ / ρ' < 1 := (div_lt_one hρ').2 hρρ'
  have hq0 : 0 ≤ ρ / ρ' := by positivity
  refine convergesAt_of_eventually hρ (T.zcoeff_neg_exists X) fun ε hε => ?_
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (show 0 < ε / (|C'| + 1) by positivity) hq
  refine ⟨K, fun n hn => ?_⟩
  lift n to ℕ using (by omega)
  have hKn : K ≤ n := by exact_mod_cast hn
  rw [zcoeff_natCast]
  calc ‖T.coeff X n‖ * ρ ^ (n : ℤ) = (‖T.coeff X n‖ * ρ' ^ (n : ℤ)) * (ρ / ρ') ^ n := by
        rw [zpow_natCast, zpow_natCast, div_pow, mul_assoc, mul_div_assoc',
          mul_div_cancel_left₀ _ (pow_pos hρ' n).ne']
    _ ≤ (|C'| + 1) * (ε / (|C'| + 1)) := by
        refine mul_le_mul ((h n).trans ((le_abs_self _).trans (by linarith)))
          ((pow_le_pow_of_le_one hq0 hq.le hKn).trans hK.le) (by positivity) (by positivity)
    _ = ε := by field_simp
end GroundTheory.PAdicHodge.TeichLift
