-- Prove2me | solution 1 for GlobalTheory.SphEisModel.isLv_lv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T17:07:28.676566+00:00
-- url     : https://prove2.me/submissions/43e80751-f321-402f-acb5-9462fb1b0350

import Mathlib
import Definitions.hex_56.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLv
import Definitions.hex_9c.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ContinuousLvMat
import Theorems.hex_84.hex_6a.Thm_GlobalTheory_SphEisModel_continuous_lvMat
import Theorems.hex_26.hex_b0.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_sum
import Theorems.hex_0d.hex_2f.Thm_Formalism_L2_Host_IsDelta_unitary
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_e3.hex_4a.Thm_GlobalTheory_AdelicU_isEmbedding_matHom
import Theorems.hex_29.hex_d3.Thm_GlobalTheory_Eis_Conv_Bdd_comp
import Theorems.hex_a7.hex_85.Thm_GlobalTheory_GaugeEx_HermMod_Scales_comp
import Theorems.hex_72.hex_d6.Thm_GlobalTheory_Mem_AnisoQuotient_cT_mul
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_df.hex_65.Thm_GlobalTheory_SiegelSet_sigma_sigma
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet
open Formalism.UG (cT bc)
open scoped TensorProduct NNReal
open GlobalTheory GlobalTheory.SphEisModel
open GlobalTheory.SphEis
open Formalism.UG (cT_mul cT_one)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n j m : ℕ} {J : Matrix (Fin n) (Fin n) E} {C D : Matrix (Fin n) (Fin j) E}
  {Z : Matrix (Fin n) (Fin m) E} {J₀ : Matrix (Fin m) (Fin m) E}
namespace GlobalTheory.SphEisModel
theorem _root_.solution (f : Fr σ J C D Z J₀) : IsLv σ J C D Z (lv f) := by
  haveI : IsModuleTopology (AF F) (AF F ⊗[F] E) := ⟨rfl⟩
  haveI : IsTopologicalRing (AF F ⊗[F] E) := IsModuleTopology.isTopologicalRing (AF F) _
  refine ⟨?_, fun α => (lvMat_frame f α).1, fun α => (lvMat_frame f α).2.2, fun α => (lvMat_frame f α).2.1, fun δ => ?_⟩
  · refine (isEmbedding_matHom (AF F) σ J).continuous_iff.2 (Units.continuous_iff.2 ⟨continuous_lvMat f, ?_⟩)
    exact (continuous_lvMat f).comp continuous_inv
  · have h := fun C' D' Z' => carry_frame (C' := C') (D' := D') (Z' := Z') (gram_rat f) (inv_mul₀ f)
    set M := carry (σ : E →+* E) J C D Z J₀⁻¹ (C * δ.1) (D * cT (σ : E →+* E) (δ⁻¹).1) Z with hM
    have hu : cT (σ : E →+* E) M * J * M = J :=
      unitary (gram_rat f) (gram_levi (sigma_sigma f.cm) (gram_rat f) δ) f.sum (h _ _ _).1 (h _ _ _).2.1 (h _ _ _).2.2
    have hd : M.det ≠ 0 := fun e => f.herm.2 (by rw [← hu, Matrix.det_mul, e, mul_zero])
    refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero M hd, hu, Units.ext ?_⟩
    change adMat F M = carry _ _ _ _ _ _ (adMat F C * adMat F δ.1) (adMat F D * cT _ (adMat F (δ⁻¹).1)) _
    rw [hM, ad_carry, ← ad_cT, ← Matrix.map_mul, ← Matrix.map_mul]
end GlobalTheory.SphEisModel
