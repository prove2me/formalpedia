-- Prove2me | solution 1 for GlobalTheory.AdelicU.Model.not_moderateGrowth_exp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:01:09.044143+00:00
-- url     : https://prove2.me/submissions/85634809-266f-4d99-b1ef-e41f6bab9713

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_5f.hex_50.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsSelfDualAtScaled
import Theorems.hex_94.hex_af.Thm_GlobalTheory_AdelicU_Model_height_unbounded
import Theorems.hex_ac.hex_e6.Thm_GlobalTheory_AdelicU_one_le_height


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdelicU GlobalTheory.AdelicU.Model
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
namespace GlobalTheory.AdelicU.Model
theorem _root_.solution : ¬ ModerateGrowth σ (hyp E) fun g => Real.exp (height σ (hyp E) g) := by
  rintro ⟨C, N, h⟩
  have ht := (Real.tendsto_exp_div_pow_atTop N).eventually_gt_atTop C
  obtain ⟨c, hc⟩ := Filter.eventually_atTop.1 ht
  obtain ⟨g, hg⟩ := height_unbounded σ c
  have h1 := hc _ hg
  have h2 := h g
  have h3 : (0 : ℝ) < (height σ (hyp E) g : ℝ) ^ N :=
    pow_pos (lt_of_lt_of_le one_pos (by exact_mod_cast one_le_height σ _ g)) N
  rw [lt_div_iff₀ h3] at h1
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at h2
  linarith
end GlobalTheory.AdelicU.Model
