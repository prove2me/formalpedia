-- Prove2me | solution 2 for GlobalTheory.SummandDual.ann_stable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:31:26.13213+00:00
-- url     : https://prove2.me/submissions/7ac89b18-7b54-4576-8d0a-33776f755eb8

import Mathlib
import Definitions.hex_17.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSummandTw
import Definitions.hex_f7.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PotentiallyCrystallineModuleEqCrystallineRestric
import Definitions.hex_f4.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistedDualFamiliesContinuous
import Definitions.hex_d7.hex_35.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_BaseFont
import Definitions.hex_c0.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankEqOfNondegenerate
import Definitions.hex_9d.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PotentialFamilySummandRestriction
import Theorems.hex_dd.hex_4f.Thm_GlobalTheory_SummandDual_pr_equiv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass Formalism.MainNotions.PairedCharacterCondition GlobalTheory.Pass.LocDual
noncomputable section
open GlobalTheory GlobalTheory.SummandDual
variable {LL : Type} [Field LL] {a n : ℕ}
variable {G : Type} [Group G] (T U : Fin a → (G →* Matrix (Fin n) (Fin n) LL)) (χ : G → LL)
namespace GlobalTheory.SummandDual
theorem _root_.solution (hU : ∀ b g, U b g = χ g • (T b g⁻¹).transpose) (C : Submodule LL (Fin a → Fin n → LL))
    (hC : ∀ g, ∀ u ∈ C, (fun b => (T b g).mulVec (u b)) ∈ C) (g : G) (u' : Fin a → Fin n → LL)
    (hu' : u' ∈ ann C) : (fun b => (U b g).mulVec (u' b)) ∈ ann C := by
  intro u hu
  have e : u = fun b => (T b g).mulVec ((T b g⁻¹).mulVec (u b)) := by
    funext b
    rw [Matrix.mulVec_mulVec, ← map_mul, mul_inv_cancel, map_one, Matrix.one_mulVec]
  rw [e, pr_equiv T U χ hU, hu' _ (hC g⁻¹ u hu), mul_zero]
end GlobalTheory.SummandDual
