-- Prove2me | solution 1 for GlobalTheory.SnMass.VolN.Covol.sum_UTr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T04:35:13.87552+00:00
-- url     : https://prove2.me/submissions/58236aba-591d-40b0-8c59-9965b3adbbf2

import Definitions.hex_68.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsVolData
import Definitions.hex_5f.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentRadicalBlockCovolumesProd
import Theorems.hex_f9.hex_fd.Thm_GlobalTheory_SnMass_VolN_Covol_sum_UTr_fst
import Theorems.hex_89.hex_5f.Thm_GlobalTheory_SnMass_VolN_Covol_sum_UTr_snd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.SnMass GlobalTheory.SnMass.VolN
open scoped TensorProduct ENNReal nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.SnMass GlobalTheory.SnMass.VolN GlobalTheory.SnMass.VolN.Covol
namespace GlobalTheory.SnMass.VolN.Covol
theorem _root_.solution (r : ℕ) (u v : Fin r → ℝ) :
    ∑ p : UTr r, (u p.1.1 + v p.1.2) =
      ∑ a : Fin r, (((r - 1 - (a : ℕ) : ℕ) : ℝ) * u a + ((a : ℕ) : ℝ) * v a) := by
  rw [Finset.sum_add_distrib, sum_UTr_fst, sum_UTr_snd, ← Finset.sum_add_distrib]
end GlobalTheory.SnMass.VolN.Covol
