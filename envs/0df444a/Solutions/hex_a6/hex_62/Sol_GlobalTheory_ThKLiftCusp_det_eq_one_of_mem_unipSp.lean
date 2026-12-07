-- Prove2me | solution 1 for GlobalTheory.ThKLiftCusp.det_eq_one_of_mem_unipSp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:29:02.967481+00:00
-- url     : https://prove2.me/submissions/06cfbc68-8eb9-4794-a802-20ed7dfffa52

import Mathlib
import Definitions.hex_d5.hex_a7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnipotentCocompact_IsReducedInfiniteAdeleRing
import Definitions.hex_09.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_EqZeroOfForallLTensorEqZero
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ae.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCuspW
import Definitions.hex_3f.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRegFamConst
import Definitions.hex_84.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelEisensteinDoubled_03f092312831c73b
import Definitions.hex_25.hex_34.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelWeilAnisotropicHermitian_e6c9af4f652c6ec5
import Definitions.hex_43.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentDetEqOne
import Theorems.hex_fa.hex_fc.Thm_GlobalTheory_ThKLiftCusp_det_one_add_of_pow_eq_zero
import Theorems.hex_76.hex_c9.Thm_GlobalTheory_ThKLiftCusp_gen_sub_one_pow_three
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_d3.hex_35.Thm_GlobalTheory_ReducedAlg_isReduced_tensor
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling
open GlobalTheory GlobalTheory.ThKLiftCusp
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.ThKLiftCusp
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (d : ℕ) (W : Spc F E d) (j : ℕ) (Y : Matrix (Fin d) (Fin j) E),
    ∀ n ∈ GlobalTheory.ThKLiftCusp.unipSp σ W Y, Matrix.GeneralLinearGroup.det n.1 = 1 := by
  intro F E _ _ _ _ _ σ d W j Y
  have hle : unipSp σ W Y ≤ (Matrix.GeneralLinearGroup.det.comp (Subgroup.subtype _)).ker := by
    unfold unipSp
    rw [Subgroup.closure_le]
    rintro u ⟨h1, h2, h3⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker]
    apply Units.ext
    have hred : IsReduced (AE F E) := GlobalTheory.ReducedAlg.isReduced_tensor (k := F) (AF F) E
    have key := det_one_add_of_pow_eq_zero (mat u - 1) 3 (gen_sub_one_pow_three W Y u h1 h2 h3)
    rw [add_sub_cancel] at key
    exact key
  intro n hn
  exact hle hn
end GlobalTheory.ThKLiftCusp
