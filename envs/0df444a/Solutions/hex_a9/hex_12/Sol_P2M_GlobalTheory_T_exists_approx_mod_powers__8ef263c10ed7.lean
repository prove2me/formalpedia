-- Prove2me | solution 1 for P2M_GlobalTheory_T_exists_approx_mod_powers__8ef263c10ed7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T17:16:50.572166+00:00
-- url     : https://prove2.me/submissions/e43a6144-9b5d-4587-82d5-8bfbf4f4341f

import Mathlib
import Definitions.hex_85.hex_68.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsApproxModPowers
import Definitions.hex_ef.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_MemPowSub
import Definitions.hex_74.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsApproxModPowersStatement
import Theorems.hex_dc.hex_f9.Thm_GlobalTheory_CNorm_exists_approx_mod_powers


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial GlobalTheory.QNorm GlobalTheory.CNorm
open scoped WithZero TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F))) (y : ∀ v : HeightOneSpectrum (𝓞 F), v.adicCompletion F), 0 < p → (∀ v, y v ≠ 0) → ∃ x : F, x ≠ 0 ∧ ∀ v ∈ S, ∃ r : v.adicCompletion F, algebraMap F (v.adicCompletion F) x = y v * r ^ p := by
  first | exact @GlobalTheory.CNorm.exists_approx_mod_powers | exact GlobalTheory.CNorm.exists_approx_mod_powers | (intros; apply GlobalTheory.CNorm.exists_approx_mod_powers <;> assumption)
end _root_.GlobalTheory.T
