-- Prove2me | solution 1 for GlobalTheory.LeviModulus.absE_det_UA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:54:08.123487+00:00
-- url     : https://prove2.me/submissions/570fb146-c735-4ab4-9ca7-be56e43bb97b

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_92.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemImLine
import Definitions.hex_aa.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AddHaarLeftRightMulAdelicMatricesModule
import Definitions.hex_fb.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRestrictScalarsMatrixLeftRightMulAdeleTens
import Definitions.hex_33.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicAutomorphismMeasureScaling
import Theorems.hex_98.hex_c3.Thm_GlobalTheory_LeviModulus_sigR_eq_cA
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_5e.hex_35.Thm_GlobalTheory_Doubling_absE_conjUnit
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_d7.hex_f5.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_sq
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.LeviModulus
namespace GlobalTheory.LeviModulus
theorem _root_.solution (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E) {b : ℕ} (J₁ : Matrix (Fin b) (Fin b) E) (hJ : J₁.det ≠ 0) (g : UA σ J₁) :
    absE F E (Matrix.GeneralLinearGroup.det (g : GL (Fin b) (AE F E))) = 1 := by
  have hM : ((g : GL (Fin b) (AE F E)) : Matrix (Fin b) (Fin b) (AE F E))ᵀ * incM F J₁ *
      ((g : GL (Fin b) (AE F E)) : Matrix (Fin b) (Fin b) (AE F E)).map (cA σ) = incM F J₁ := g.2
  have hdet := congrArg Matrix.det hM
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at hdet
  have hmap : (((g : GL (Fin b) (AE F E)) : Matrix (Fin b) (Fin b) (AE F E)).map (cA σ)).det =
      cA σ ((g : GL (Fin b) (AE F E)) : Matrix (Fin b) (Fin b) (AE F E)).det :=
    (RingHom.map_det (cA σ).toRingHom _).symm
  have hJu : IsUnit (incM F J₁).det := by
    have : (incM F J₁).det = inclR (F := F) (AF F) J₁.det := (RingHom.map_det _ _).symm
    rw [this]
    exact (isUnit_iff_ne_zero.2 hJ).map _
  rw [hmap] at hdet
  have key : cA σ ((g : GL (Fin b) (AE F E)) : Matrix (Fin b) (Fin b) (AE F E)).det *
      ((g : GL (Fin b) (AE F E)) : Matrix (Fin b) (Fin b) (AE F E)).det = 1 := by
    have e2 : cA σ ((g : GL (Fin b) (AE F E)) : Matrix (Fin b) (Fin b) (AE F E)).det *
        ((g : GL (Fin b) (AE F E)) : Matrix (Fin b) (Fin b) (AE F E)).det * (incM F J₁).det =
        1 * (incM F J₁).det := by
      rw [one_mul]; nth_rewrite 2 [← hdet]; ring
    exact hJu.mul_right_cancel e2
  have hu : GlobalTheory.Doubling.conjUnit σ (Matrix.GeneralLinearGroup.det (g : GL (Fin b) (AE F E))) *
      Matrix.GeneralLinearGroup.det (g : GL (Fin b) (AE F E)) = 1 := by
    ext
    show sigR (AF F) σ _ * _ = 1
    rw [sigR_eq_cA]
    exact key
  have h2 := congrArg (absE F E) hu
  rw [map_mul, GlobalTheory.Doubling.absE_conjUnit, map_one, ← sq] at h2
  exact (pow_eq_one_iff_of_nonneg (by positivity) two_ne_zero).1 h2
end GlobalTheory.LeviModulus
