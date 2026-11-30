-- Prove2me | solution 1 for GlobalTheory.EtaValueBound.zeta_le_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T00:43:29.588144+00:00
-- url     : https://prove2.me/submissions/7fead4c8-6bbd-4574-ab99-29e3caa26b77

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_cb.hex_0d.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_SumWeightsOverPrimeLeHalfDegree
import Definitions.hex_e6.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LValEtaBounds
import Theorems.hex_ee.hex_ba.Thm_GlobalTheory_EtaValueBound_summable_zeta
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks



set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.EtaValueBound
namespace GlobalTheory.EtaValueBound
theorem _root_.solution (M : ℕ) (hM : 2 ≤ M) : ∑' m : ℕ, 1 / ((m : ℝ) + 1) ^ M ≤ 2 := by
  have h2 : ∑' m : ℕ, 1 / ((m : ℝ) + 1) ^ 2 = Real.pi ^ 2 / 6 := by
    have h := hasSum_zeta_two
    have h' := (hasSum_nat_add_iff' 1).2 h
    simpa using h'.tsum_eq
  have h3 : ∑' m : ℕ, 1 / ((m : ℝ) + 1) ^ M ≤ ∑' m : ℕ, 1 / ((m : ℝ) + 1) ^ 2 := by
    refine (summable_zeta M hM).tsum_le_tsum (fun m => ?_) (summable_zeta 2 le_rfl)
    have h1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by have := (Nat.cast_nonneg m : (0 : ℝ) ≤ m); linarith
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ h1 hM)
  have h4 := Real.pi_lt_d2
  have h5 := Real.pi_pos
  rw [h2] at h3
  nlinarith
end GlobalTheory.EtaValueBound
