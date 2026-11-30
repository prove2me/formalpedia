-- Prove2me | solution 1 for GlobalTheory.DensityProductCompare.eulerInv_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T00:36:25.450122+00:00
-- url     : https://prove2.me/submissions/8822d4e0-2aa6-4faa-9e0c-07b0233fd857

import Mathlib
import Definitions.hex_c9.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_LocalDualIndex
import Definitions.hex_be.hex_21.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_LocalDensityEuler
import Definitions.hex_cb.hex_0d.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_SumWeightsOverPrimeLeHalfDegree
import Definitions.hex_93.hex_28.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MultipliableEulerFac

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DensityProductCompare
open scoped TensorProduct
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
variable (F : Type) [Field F] [NumberField F]
variable (E : Type) [Field E] [Algebra F E]
namespace GlobalTheory.DensityProductCompare
theorem _root_.solution (M : ℕ) (hM : 1 ≤ M) (v : HeightOneSpectrum (𝓞 F)) :
    0 < IndefiniteRowSideFullHecke.LocalDualIndex.eulerInv F E M v := by
  unfold IndefiniteRowSideFullHecke.LocalDualIndex.eulerInv
  have hq : 1 < IndefiniteRowSideFullHecke.LocalDualIndex.resCard F v := by
    unfold IndefiniteRowSideFullHecke.LocalDualIndex.resCard
    have h0 : Ideal.absNorm v.asIdeal ≠ 0 := by
      rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
    have h1 : Ideal.absNorm v.asIdeal ≠ 1 := by
      rw [Ne, Ideal.absNorm_eq_one_iff]; exact v.isPrime.ne_top
    omega
  have hq' : (1 : ℝ) < (IndefiniteRowSideFullHecke.LocalDualIndex.resCard F v : ℝ) := by exact_mod_cast hq
  have h1 : (IndefiniteRowSideFullHecke.LocalDualIndex.resCard F v : ℝ) ^ (-(M : ℤ)) < 1 :=
    zpow_lt_one_of_neg₀ hq' (by omega)
  have h0 : 0 < (IndefiniteRowSideFullHecke.LocalDualIndex.resCard F v : ℝ) ^ (-(M : ℤ)) := zpow_pos (by linarith) _
  have he : IndefiniteRowSideFullHecke.LocalDualIndex.etaV F E v ^ M ≤ 1 := by
    refine (le_abs_self _).trans ?_
    rw [abs_pow]
    unfold IndefiniteRowSideFullHecke.LocalDualIndex.etaV
    split_ifs <;> simp
  nlinarith
end GlobalTheory.DensityProductCompare
