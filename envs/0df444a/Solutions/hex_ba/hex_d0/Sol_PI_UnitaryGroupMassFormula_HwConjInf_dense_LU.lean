-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.HwConjInf.dense_LU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T09:39:46.503414+00:00
-- url     : https://prove2.me/submissions/a575ee0e-839a-4ce4-9f1a-d551c61402b5

import Definitions.hex_58.hex_d0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_DetLowUni
import Definitions.hex_7e.hex_cc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_GLDense
import Theorems.hex_0b.hex_6d.Thm_PI_UnitaryGroupMassFormula_HwConjInf_det_add_smul_eventually
import Theorems.hex_98.hex_43.Thm_PI_UnitaryGroupMassFormula_HwConjInf_blk_cc
import Theorems.hex_30.hex_ce.Thm_PI_UnitaryGroupMassFormula_HwConjInf_blk_cl
import Theorems.hex_2b.hex_c8.Thm_PI_UnitaryGroupMassFormula_HwConjInf_blk_lc
import Theorems.hex_a3.hex_26.Thm_PI_UnitaryGroupMassFormula_HwConjInf_blk_ll
import Theorems.hex_59.hex_a8.Thm_PI_UnitaryGroupMassFormula_HwConjInf_exists_LU
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] PI.UnitaryGroupMassFormula.HwConjInf.blk_cc
attribute [local simp] PI.UnitaryGroupMassFormula.HwConjInf.blk_cl
attribute [local simp] PI.UnitaryGroupMassFormula.HwConjInf.blk_lc
attribute [local simp] PI.UnitaryGroupMassFormula.HwConjInf.blk_ll



set_option autoImplicit false
noncomputable section
open Matrix Filter Topology
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.HwConjInf
namespace PI.UnitaryGroupMassFormula.HwConjInf
theorem _root_.solution {n : ℕ} (g : Matrix (Fin n) (Fin n) ℂ) :
    ∀ᶠ x in 𝓝[≠] (0 : ℂ), (g + x • (1 : Matrix (Fin n) (Fin n) ℂ)).det ≠ 0 ∧
      ∃ L U : Matrix (Fin n) (Fin n) ℂ, LowUni L ∧ UpTri U ∧ g + x • (1 : Matrix (Fin n) (Fin n) ℂ) = L * U := by
  have hsub : ∀ (x : ℂ) (m : ℕ) (hm : m ≤ n),
      (g + x • (1 : Matrix (Fin n) (Fin n) ℂ)).submatrix (Fin.castLE hm) (Fin.castLE hm) =
        g.submatrix (Fin.castLE hm) (Fin.castLE hm) + x • (1 : Matrix (Fin m) (Fin m) ℂ) := by
    intro x m hm
    simp only [Matrix.submatrix_add, Matrix.submatrix_smul, Pi.add_apply, Pi.smul_apply]
    rw [Matrix.submatrix_one _ (Fin.castLE_injective hm)]
  have hmin : ∀ᶠ x in 𝓝[≠] (0 : ℂ), ∀ m : Fin (n + 1),
      (g.submatrix (Fin.castLE (Nat.lt_succ_iff.mp m.2)) (Fin.castLE (Nat.lt_succ_iff.mp m.2)) +
        x • (1 : Matrix (Fin m) (Fin m) ℂ)).det ≠ 0 :=
    Filter.eventually_all.2 fun m => det_add_smul_eventually _
  filter_upwards [det_add_smul_eventually g, hmin] with x hdet hm
  refine ⟨hdet, PI.UnitaryGroupMassFormula.HwConjInf.exists_LU n _ (fun k hk => ?_)⟩
  rw [hsub]
  exact hm ⟨_, by omega⟩
end PI.UnitaryGroupMassFormula.HwConjInf
