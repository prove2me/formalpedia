-- Prove2me | solution 2 for GlobalTheory.T.exists_prime_pow_smul_le_of_localizations_eq_away
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:52:41.225034+00:00
-- url     : https://prove2.me/submissions/f8696e37-4ed1-4250-91c2-5616eef62a31

import Mathlib
import Definitions.hex_d1.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPrimePowSmulLeOfLocalizationsEqAway
import Mathlib
import Definitions.hex_95.hex_1c.Def_Formalism_LocalToGlobal_Columns_HeckeInertComm
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Definitions.hex_85.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PatchAtSelf
import Definitions.hex_0b.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPrimePowSmulLeOfLocalizationsEqAwayStatement
import Theorems.hex_ed.hex_74.Thm_GlobalTheory_InertExchange_exists_pow_smul_le_of_locP_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Formalism.L2.Col GlobalTheory.InertExchange
open Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} (P : HeightOneSpectrum (𝓞 E)) (A B : Submodule (𝓞 E) (Sp E n)), Submodule.IsLattice E A → Submodule.IsLattice E B → (∀ Q : HeightOneSpectrum (𝓞 E), Q ≠ P → localization₂ Q.asIdeal A = localization₂ Q.asIdeal B) → ∃ k : ℕ, P.asIdeal ^ k • A ≤ B ∧ P.asIdeal ^ k • B ≤ A := by
  first | exact @GlobalTheory.InertExchange.exists_pow_smul_le_of_locP_eq | exact GlobalTheory.InertExchange.exists_pow_smul_le_of_locP_eq | (intros; apply GlobalTheory.InertExchange.exists_pow_smul_le_of_locP_eq <;> assumption)
end _root_.GlobalTheory.T
