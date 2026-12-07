-- Prove2me | solution 2 for GlobalTheory.TwistChoice.twists_good
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:51:25.352528+00:00
-- url     : https://prove2.me/submissions/da62def0-8f37-4035-aa92-812bc7b94998

import Mathlib
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_9f.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsNeSame
import Definitions.hex_aa.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTiedChoiceOfReads
import Theorems.hex_77.hex_3f.Thm_GlobalTheory_TwistChoice_good_of_madeFrom
import Theorems.hex_e1.hex_67.Thm_GlobalTheory_TwistChoice_Rebuild_tied
import Theorems.hex_a7.hex_ca.Thm_GlobalTheory_TwistChoice_TwoSteps_mono
import Theorems.hex_18.hex_1d.Thm_GlobalTheory_TwistChoice_exists_madeFrom
import Theorems.hex_19.hex_a8.Thm_GlobalTheory_TwistChoice_FamBuilt_twGood
import Theorems.hex_3a.hex_da.Thm_GlobalTheory_TwistChoice_exists_famBuilt
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_53.hex_7c.Thm_Formalism_L2_Col_MapsI_mono
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono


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
theorem _root_.solution :
    (∀ (D₀ : D7) (E₀ : IntegralHeckeForms.XD D₀) (N₀ : D₀.ntw.Tw → ℕ) (A : Finset ℕ) (𝒬 : ∀ D : D7, IntegralHeckeForms.XD D → Prop),
      FirstInputs D₀ E₀ N₀ → TwoSteps (fun D₁ E₁ V => ReadElsewhere D₁ ∧ Rebuild 𝒬 D₁ E₁ V) A D₀ E₀ →
      ∃ (D : D7) (C : NChoice D) (E : IntegralHeckeForms.XD D), 𝒬 D E ∧ NChTie D C ∧ MadeFrom D₀ E₀ N₀ A D C E ∧
        TwConjAt D C ∧ ∃ N S, TwGoodAt D C ⟨E, N, S⟩) ∧
    (∀ (D₀ : D7) (E₀ : IntegralHeckeForms.XD D₀) (N₀ : D₀.ntw.Tw → ℕ) (A : Finset ℕ) (𝒬 : ∀ D : D7, NChoice D → IntegralHeckeForms.XD D → Prop),
      FirstInputs D₀ E₀ N₀ → TwoSteps (RebuildTied 𝒬) A D₀ E₀ →
      ∃ (D : D7) (C : NChoice D) (E : IntegralHeckeForms.XD D), 𝒬 D C E ∧ NChTie D C ∧ MadeFrom D₀ E₀ N₀ A D C E ∧
        TwConjAt D C ∧ ∃ N S, TwGoodAt D C ⟨E, N, S⟩) ∧
    (∀ (D₀ : D7) (E₀ : IntegralHeckeForms.XD D₀) (N₀ : D₀.ntw.Tw → ℕ) (A : Finset ℕ) (D : D7) (C : NChoice D) (E : IntegralHeckeForms.XD D),
      FirstInputs D₀ E₀ N₀ → MadeFrom D₀ E₀ N₀ A D C E → NChTie D C → IsGalois ℚ ↥D.LL0 →
      TwConjAt D C ∧ ∃ N S, TwGoodAt D C ⟨E, N, S⟩) ∧
    (∀ (eps : ℝ) (Fm : FamP eps), FamBuilt Fm → TwGood Fm) ∧
    (∀ 𝒞 : FamClass, Closed 𝒞 (fun Fm _ => FamBuilt Fm) → Closed 𝒞 fun Fm _ => TwGood Fm) ∧
    ∀ (𝒞 : FamClass) (eps x0 : ℝ) (J : ℝ → Type) (𝒬 : ∀ x, J x → ∀ D : D7, NChoice D → IntegralHeckeForms.XD D → Prop),
      (∀ x, x0 ≤ x → ∀ j, ∃ (D₀ : D7) (E₀ : IntegralHeckeForms.XD D₀) (N₀ : D₀.ntw.Tw → ℕ) (A : Finset ℕ),
        FirstInputs D₀ E₀ N₀ ∧ TwoSteps (RebuildTied (𝒬 x j)) A D₀ E₀) → Assembles 𝒞 eps x0 J 𝒬 →
      ∃ Fm : FamP eps, 𝒞 Fm ∧ FamBuilt Fm ∧ TwGood Fm := by
  refine ⟨fun D₀ E₀ N₀ A 𝒬 h1 h2 => ?_, fun D₀ E₀ N₀ A 𝒬 h1 h2 => ?_, fun _ _ _ _ _ _ _ => good_of_madeFrom,
    fun _ _ => FamBuilt.twGood, fun _ h => h.imp fun _ _ _ => FamBuilt.twGood, fun _ _ _ _ _ h h' => ?_⟩
  · obtain ⟨D, C, E, h3, h4, h5, h6⟩ := exists_madeFrom h1 (h2.mono fun _ _ _ h => h.2.tied h.1)
    exact ⟨D, C, E, h3, h4, h6, good_of_madeFrom h1 h6 h4 h5⟩
  · obtain ⟨D, C, E, h3, h4, h5, h6⟩ := exists_madeFrom h1 h2
    exact ⟨D, C, E, h3, h4, h6, good_of_madeFrom h1 h6 h4 h5⟩
  · obtain ⟨Fm, h1, h2⟩ := exists_famBuilt h h'
    exact ⟨Fm, h1, h2, h2.twGood⟩
end GlobalTheory.TwistChoice
