-- Prove2me | solution 1 for GlobalTheory.BlockRealLine.exists_place_of_prim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T06:51:48.39766+00:00
-- url     : https://prove2.me/submissions/218fdac7-4383-4f5c-bfbc-1e91e8e17fb8

import Mathlib
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_99.hex_b9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsGenericIffIsGenericFor_8a4406ca3ef79c9c
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_a6.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviBlockSizesSum
import Definitions.hex_52.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittRankLeSkewSignature
import Definitions.hex_3b.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsSplitChartSplitChart
import Definitions.hex_ca.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasureFundDomLtTop
import Definitions.hex_77.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripSizesSum
import Definitions.hex_a2.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBlockEmb
import Definitions.hex_80.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExpGLiAddSmul
import Definitions.hex_b5.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_InducedSectionZFinite
import Definitions.hex_12.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousOfIsBlockEmb
import Definitions.hex_6c.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineToGAdDerivative
import Definitions.hex_2d.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplMapSplitProj
import Definitions.hex_e1.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspBlockConstantTermVanishing
import Definitions.hex_03.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRealLineBlockEmbeddingExpInfinitePlace
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_57.hex_0c.Thm_GlobalTheory_AutFunCompare_sgW_mul
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_8b.hex_04.Thm_GlobalTheory_Mem_PosDirichlet_congr
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.LeviBlockExponent GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
  GlobalTheory.UAut GlobalTheory.SiegelSet GlobalTheory.ThK.SquareIntegrability GlobalTheory.CuspBlock GlobalTheory.LFun.SplitTie
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.BlockRealLine
open Matrix
open scoped TensorProduct
open Formalism.UG (cT bc)
open GlobalTheory.CuspRep (Cinf infEq sInf infGL expGLi)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
omit [NumberField E]
namespace GlobalTheory.BlockRealLine
theorem _root_.solution {R : Type} [CommRing R] (j : Ainf F ⊗[F] E ≃+* R) (e : R) (he : e * e = e)
    (hp : ∀ f : R, f * f = f → f * e = f → f = 0 ∨ f = e) (y : Ainf F ⊗[F] E) (hy : j y = e) :
    ∃ w : InfinitePlace F, ∀ w', w' ≠ w → infComp w' y = 0 := by
  classical
  have hyy : y * y = y := j.injective (by rw [map_mul, hy, he])
  by_contra hne
  push_neg at hne
  obtain ⟨w0⟩ : Nonempty (InfinitePlace F) := inferInstance
  obtain ⟨w1, -, h1⟩ := hne w0
  obtain ⟨w2, h12, h2⟩ := hne w1
  let δ : Ainf F ⊗[F] E := (GlobalTheory.AutFunCompare.sgW w1 (1 : w1.Completion)) ⊗ₜ[F] (1 : E)
  have hδ1 : infComp w1 δ = 1 := by
    change (GlobalTheory.AutFunCompare.evW w1 (GlobalTheory.AutFunCompare.sgW w1 (1 : w1.Completion))) ⊗ₜ[F] (1 : E) = 1
    rw [show GlobalTheory.AutFunCompare.evW w1 (GlobalTheory.AutFunCompare.sgW w1 (1 : w1.Completion)) = 1 from Pi.single_eq_same w1 _]
    rfl
  have hδ2 : infComp w2 δ = 0 := by
    change (GlobalTheory.AutFunCompare.evW w2 (GlobalTheory.AutFunCompare.sgW w1 (1 : w1.Completion))) ⊗ₜ[F] (1 : E) = 0
    rw [show GlobalTheory.AutFunCompare.evW w2 (GlobalTheory.AutFunCompare.sgW w1 (1 : w1.Completion)) = 0 from Pi.single_eq_of_ne h12 _]
    exact TensorProduct.zero_tmul _ _
  have hδδ : δ * δ = δ := by
    change _ ⊗ₜ[F] _ * _ ⊗ₜ[F] _ = _
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← GlobalTheory.AutFunCompare.sgW_mul, mul_one]
  rcases hp (j (y * δ)) (by
      rw [← map_mul]; congr 1
      calc y * δ * (y * δ) = (y * y) * (δ * δ) := by ring
        _ = y * δ := by rw [hyy, hδδ]) (by
      rw [← hy, ← map_mul]; congr 1
      calc y * δ * y = (y * y) * δ := by ring
        _ = y * δ := by rw [hyy]) with h | h
  · apply h1
    have e0 : y * δ = 0 := j.injective (h.trans (map_zero j).symm)
    have := congrArg (infComp w1) e0
    rwa [map_mul, hδ1, mul_one, map_zero] at this
  · apply h2
    have e0 : y * δ = y := j.injective (h.trans hy.symm)
    have := congrArg (infComp w2) e0
    rwa [map_mul, hδ2, mul_zero, eq_comm] at this
end GlobalTheory.BlockRealLine
