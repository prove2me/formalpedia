-- Prove2me | solution 1 for GlobalTheory.Orb.conv_tensor_of_continuous
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T11:15:46.95585+00:00
-- url     : https://prove2.me/submissions/d88ef02a-d8cc-4fbf-883f-c557732b88bc

import Mathlib
import Definitions.hex_ab.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAuxiliaryPlaceNotMemFinset
import Definitions.hex_3e.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralTensorOfIntegrable
import Theorems.hex_aa.hex_e8.Thm_GlobalTheory_Orb_IsFinFamily_mul_translate
import Theorems.hex_87.hex_14.Thm_GlobalTheory_Orb_integral_tensor_of_integrable
import Theorems.hex_83.hex_eb.Thm_GlobalTheory_Orb_tensor_mul_translate
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_35.hex_f5.Thm_GlobalTheory_AdelicU_IsRestrictedProd_eventually_eq_one
import Theorems.hex_44.hex_80.Thm_GlobalTheory_AdelicU_IsRestrictedProd_haar_arch
import Theorems.hex_28.hex_c3.Thm_GlobalTheory_AdelicU_ModerateGrowth_mul_right
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_55.hex_56.Thm_GlobalTheory_SplitHecke_GInt_mul
import Theorems.hex_ac.hex_8d.Thm_GlobalTheory_SplitHecke_IntM_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter GlobalTheory.AdelicU GlobalTheory.SplitWeil NumberField IsDedekindDomain
open GlobalTheory.AutomorphicL2Unitary (conv)
noncomputable section
open GlobalTheory GlobalTheory.Orb
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {L : Submodule (𝓞 E) (Fin n → E)}
  [Submodule.IsLattice E L] {μa : ∀ w, Measure (GArch σ J w)} {μf : ∀ v, Measure (GLoc σ J v)}
  {μ : Measure (GAd σ J)} {fa fa' : ∀ w, GArch σ J w → ℂ} {ff ff' : ∀ v, GLoc σ J v → ℂ}
namespace GlobalTheory.Orb
theorem _root_.solution (hμ : IsRestrictedProd σ J L μa μf μ) (ha : ∀ w, Continuous (fa w))
    (hc : ∀ w, HasCompactSupport (fa w)) (ha' : ∀ w, Continuous (fa' w))
    (hf : IsFinFamily σ J L ff) (hf' : IsFinFamily σ J L ff') :
    (∀ y, Integrable (fun x => tensor σ J fa ff x * tensor σ J fa' ff' (x⁻¹ * y)) μ) ∧
      IsFinFamily σ J L (fun v => conv (μf v) (ff v) (ff' v)) ∧
      conv μ (tensor σ J fa ff) (tensor σ J fa' ff') =
        tensor σ J (fun w => conv (μa w) (fa w) (fa' w)) fun v => conv (μf v) (ff v) (ff' v) := by
  have := hμ.haar_arch
  have key := fun y => integral_tensor_of_integrable hμ
    (fa := fun w x => fa w x * fa' w (x⁻¹ * projArch σ J w y))
    (fun w => ((ha w).mul ((ha' w).comp (by fun_prop))).integrable_of_hasCompactSupport (hc w).mul_right)
    (hf.mul_translate hf' y)
  refine ⟨fun y => ?_, hf.conv hf' hμ.eventually_eq_one, funext fun y => ?_⟩
  · rw [tensor_mul_translate hf hf']
    exact (key y).1
  · rw [conv, tensor_mul_translate hf hf', (key y).2]
    rfl
end GlobalTheory.Orb
