-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BaseAcris.awayW_inv_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:56:48.691581+00:00
-- url     : https://prove2.me/submissions/37d987da-2eeb-47f3-a535-a92b2de57737

import Mathlib
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
import Definitions.hex_e1.hex_76.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_GaloisTwistIdentitySection
import Definitions.hex_75.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PeriodRingComparisonOfBase
import Theorems.hex_87.hex_56.Thm_GlobalTheory_CompanionTheory_BaseAcris_map_xi_invS
import Theorems.hex_09.hex_45.Thm_GroundTheory_PAdicHodge_IsAdicSum_add
import Theorems.hex_e4.hex_18.Thm_GroundTheory_PAdicHodge_IsAdicSum_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.PAlg
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BaseAcris
variable {l : ℕ} [Fact l.Prime] (A : PAlg l)
namespace GlobalTheory.CompanionTheory.BaseAcris
theorem _root_.solution (h : IsBase l A) {y : WL l A.A} (hy : y ∈ A.Acr0) :
    awayW (invS A h) y ∈ ACris.ACrisZero ℂ_[l] l := by
  induction hy using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨k, rfl⟩ := hy
    have e := awayW_dpw (invS A h) k (A.isUnit_natCast k.factorial_ne_zero) A.xi
    rw [map_xi_invS] at e
    exact Set.mem_of_eq_of_mem e (ACris.dpow_mem xi0_mem k)
  | algebraMap x => rw [awayW_algebraMap]; exact Subalgebra.algebraMap_mem _ _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
end GlobalTheory.CompanionTheory.BaseAcris
