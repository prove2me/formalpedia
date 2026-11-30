-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.RF.WeightHomogeneousLetters.isWH_aeval
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-25T01:20:46.064551+00:00
-- url     : https://prove2.me/submissions/84ccea94-8cca-4d5b-8e78-f2c8db664574

import Definitions.hex_f9.hex_68.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieMemCInv
import Definitions.hex_1c.hex_63.Def_Formalism_LocalToGlobal_CharacterGerms_NormOneRowDegrees
import Definitions.hex_6a.hex_3d.Def_Formalism_LocalToGlobal_CharacterGerms_IsWHLetterMinorK
import Theorems.hex_db.hex_a2.Thm_Formalism_BaseCaseIdentities_OrdGE_mul
import Theorems.hex_aa.hex_42.Thm_Formalism_BaseCaseIdentities_OrdGE_pow
import Theorems.hex_fc.hex_59.Thm_Formalism_BaseCaseIdentities_OrdGE_sum
import Theorems.hex_d3.hex_c3.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_mul
import Theorems.hex_66.hex_df.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_pow
import Theorems.hex_c2.hex_ac.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_prod
import Theorems.hex_2c.hex_e5.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.RF
open Formalism.IncomingBounds Formalism.L2.Pj MvPolynomial
open Formalism.L2.FormalSeriesBounds.RF.WeightHomogeneousLetters
open WeightHomogeneousMinors
variable {R : Type} [CommRing R]
namespace Formalism.L2.FormalSeriesBounds.RF.WeightHomogeneousLetters
theorem _root_.solution {σ τ : Type} {w : τ → ℕ} {w' : σ → ℕ} (f : σ → MvPolynomial τ R)
    (hf : ∀ x, IsWeightedHomogeneous w (f x) (w' x)) {p : MvPolynomial σ R} {D : ℕ}
    (hp : IsWeightedHomogeneous w' p D) : IsWeightedHomogeneous w (aeval f p) D := by
  rw [aeval_def, eval₂_eq]
  apply IsWeightedHomogeneous.sum
  intro m hm
  have h1 : IsWeightedHomogeneous w (∏ i ∈ m.support, f i ^ m i) (∑ i ∈ m.support, m i • w' i) :=
    IsWeightedHomogeneous.prod _ _ _ fun i _ => (hf i).pow (m i)
  have h2 : (∑ i ∈ m.support, m i • w' i) = D := by
    rw [← hp (mem_support_iff.1 hm), Finsupp.weight_apply]
    rfl
  have h3 := (isWeightedHomogeneous_C w (coeff m p)).mul h1
  rw [zero_add, h2] at h3
  exact h3
end Formalism.L2.FormalSeriesBounds.RF.WeightHomogeneousLetters
