-- Prove2me | solution 1 for GlobalTheory.T.exists_unit_not_localKummerNorm_of_not_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T19:39:40.370242+00:00
-- url     : https://prove2.me/submissions/8886c59e-dffd-467c-8f5a-28a238ccf261

import Mathlib
import Definitions.hex_0f.hex_05.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUnitNotLocalKummerNormOfNotPow
import Definitions.hex_ef.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_MemPowSub
import Definitions.hex_38.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUnitNotLocalKummerNormOfNotPowStatement
import Theorems.hex_24.hex_70.Thm_GlobalTheory_CNorm_exists_local_nonnorm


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
theorem _root_.solution : ∀ (p : ℕ) (F : Type) [Field F] [NumberField F] (ζ δ : F) (v : HeightOneSpectrum (𝓞 F)), p.Prime → IsPrimitiveRoot ζ p → (∀ r : v.adicCompletion F, r ^ p ≠ algebraMap F (v.adicCompletion F) δ) → ∃ c : (v.adicCompletion F)ˣ, c ∉ kNorm p (RingHom.id (v.adicCompletion F)) (algebraMap F (v.adicCompletion F) δ) := by
  first | exact @GlobalTheory.CNorm.exists_local_nonnorm | exact GlobalTheory.CNorm.exists_local_nonnorm | (intros; apply GlobalTheory.CNorm.exists_local_nonnorm <;> assumption)
end _root_.GlobalTheory.T
