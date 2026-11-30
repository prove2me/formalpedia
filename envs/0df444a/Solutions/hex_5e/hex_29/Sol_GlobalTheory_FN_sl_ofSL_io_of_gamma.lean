-- Prove2me | solution 1 for GlobalTheory.FN.sl_ofSL_io_of_gamma
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:08:29.653028+00:00
-- url     : https://prove2.me/submissions/6c747b0e-8539-4516-8fc0-f9347a4b8e6b

import Mathlib
import Definitions.hex_56.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaActRefl
import Definitions.hex_72.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemRingOfInR
import Definitions.hex_7b.hex_33.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModQPrin
import Definitions.hex_ee.hex_96.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModJTau
import Definitions.hex_77.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmpPropsStatement
import Definitions.hex_3e.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GammaLeOfDvdStatement
import Definitions.hex_cf.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemModularFunctionRingOverIffHasSomeLevelOverStatement
import Definitions.hex_cb.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FractionFieldExistsGammaLevel
import Theorems.hex_17.hex_fa.Thm_GlobalTheory_T_cmp_mul_ofSL_and_up_cmp_eq_up_mob


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups ModularForm Manifold BigOperators
open GlobalTheory.QFam GlobalTheory.WpFam GlobalTheory.KZ GlobalTheory.FN
open ReciprocityTheory.ChartRestriction.L1 (DD jT IsMF)
open ModularForm (E₄ E₆)
open GlobalTheory GlobalTheory.FN
namespace GlobalTheory.FN
theorem _root_.solution {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ} (T : Frac Ω ε) (a : ring ε.range) (M : ℕ)
    (ha : ∀ γ ∈ CongruenceSubgroup.Gamma M, ∀ τ : ℍ, (a : ℍ → ℂ) (γ • τ) = (a : ℍ → ℂ) τ)
    (γ : SL(2, ℤ)) (hγ : γ ∈ CongruenceSubgroup.Gamma M) : T.sl (ofSL γ) (T.io a) = T.io a := by
  apply T.sl_io
  rw [GlobalTheory.T.cmp_mul_ofSL_and_up_cmp_eq_up_mob.2.2.1 γ a]
  funext τ
  exact (ha γ hγ τ).symm
end GlobalTheory.FN
