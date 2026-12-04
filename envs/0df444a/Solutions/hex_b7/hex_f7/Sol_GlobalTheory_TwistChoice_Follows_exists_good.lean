-- Prove2me | solution 1 for GlobalTheory.TwistChoice.Follows.exists_good
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T23:59:49.231052+00:00
-- url     : https://prove2.me/submissions/53ba4aa9-b1b4-47aa-aa22-38d05083777e

import Mathlib
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_9f.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsNeSame
import Definitions.hex_aa.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTiedChoiceOfReads
import Theorems.hex_43.hex_33.Thm_GlobalTheory_TwistChoice_Records_good
import Theorems.hex_6c.hex_cc.Thm_GlobalTheory_TwistChoice_exists_heq
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_73.hex_9d.Thm_GlobalTheory_TwistChoice_SameExport_good
import Theorems.hex_b8.hex_5b.Thm_GlobalTheory_TwistChoice_same_basic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions
open scoped TensorProduct
open GlobalTheory GlobalTheory.TwistChoice
variable {D : D7}
variable {D₀ D₁ : D7} {E₀ : IntegralHeckeForms.XD D₀} {E₁ : IntegralHeckeForms.XD D₁} {E : IntegralHeckeForms.XD D}
namespace GlobalTheory.TwistChoice
namespace Follows
theorem _root_.solution (h : Follows D₀ E₀ D E) (N₀ : D₀.ntw.Tw → ℕ) (S₀) :
    ∃ N S, ∀ (p₀ : TwPack D₀) (p : TwPack D), HEq p₀ p → GoodPack ⟨E₀, N₀, S₀⟩ p₀ → GoodPack ⟨E, N, S⟩ p := by
  obtain ⟨h1, -, h2, -⟩ := same_basic h.1.gal h.1.set h.1.frm
  obtain ⟨N, hN⟩ := exists_heq (congrArg (· → ℕ) h1) N₀
  obtain ⟨S, hS⟩ := exists_heq h2 S₀
  exact ⟨N, S, fun p₀ p hp hg => h.1.good (I := ⟨E₀, N₀, S₀⟩) (I' := ⟨E, N, S⟩) h.2.1 hN hS hp hg⟩
end Follows
end GlobalTheory.TwistChoice
