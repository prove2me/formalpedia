-- Prove2me | solution 1 for PositivityTheory.ThKOwn.KPol.act_fix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:23:41.777915+00:00
-- url     : https://prove2.me/submissions/3f692748-0cdb-4356-a78d-00ddadd7acea

import Mathlib
import Definitions.hex_b0.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_PureEqPureA
import Definitions.hex_69.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzHeisLine
import Definitions.hex_0a.hex_20.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FiniteAdeleTopology
import Definitions.hex_18.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_SchurTranslationsCharacters
import Definitions.hex_7c.hex_67.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_WeilRepresentationQuadraticDatum
import Definitions.hex_80.hex_44.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_BoundMulTranslate
import Definitions.hex_60.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAddCharSymplecticLocalLatticeEqOne
import Definitions.hex_7b.hex_ac.Def_Development_WeilBound_ThetaLifts_SchwartzMoments_SchwartzDqTendsto
import Definitions.hex_74.hex_85.Def_Development_WeilBound_ThetaLifts_SchwartzMoments_PolynomialFunctionalEvalContinuous
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_f9.hex_6c.Thm_Formalism_L2_NT_IsTeich_injective
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_72.hex_02.Thm_GlobalTheory_SplitHecke_IntM_transpose
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun
open scoped TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.CompanionTheory.Ar.RT.Inj
open scoped SchwartzMap LineDeriv
noncomputable section
open PositivityTheory PositivityTheory.ThKOwn PositivityTheory.ThKOwn.KPol
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.RT
variable {F : Type} [Field F] [NumberField F]
variable {E : Type} [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {n d : ℕ} {Y : Spc F E n} {W : Spc F E d}
variable {M : Model σ Y W} {ψ : AddChar (AF F) ℂ} {om : Rep σ Y W} {k : UA σ W.J}
namespace PositivityTheory.ThKOwn.KPol
theorem _root_.solution (M : Model σ Y W) (hk : k ∈ UAt σ W (evI F)) (p q : Fin n × Fin d → Af F) :
    M.co.e.symm (iot p, iot q) * (mat k).transpose = M.co.e.symm (iot p, iot q) := by
  set w := M.co.e.symm (iot p, iot q) with hwd
  have h0 : evI F (pairA F 0 1) = 0 := map_zero (InfiniteAdeleRing.ringEquiv_mixedSpace F)
  have hi : ∀ p : Fin n × Fin d → Af F, pairA F 0 1 • iot p = iot p := fun p => by
    funext i
    exact Prod.ext (mul_zero (0 : Ainf F)) (one_mul (p i))
  have hw : pairA F 0 1 • w = w := by
    apply M.co.e.injective
    rw [map_smul, hwd, LinearEquiv.apply_symm_apply]
    exact Prod.ext (hi p) (hi q)
  have hK : pairA F 0 1 • (mat k - 1) = 0 := hk _ h0
  have hK' : pairA F 0 1 • mat k = pairA F 0 1 • (1 : Matrix (Fin d) (Fin d) (AE F E)) := by
    rw [smul_sub] at hK
    exact sub_eq_zero.1 hK
  calc w * (mat k).transpose = (pairA F 0 1 • w) * (mat k).transpose := by rw [hw]
    _ = w * (pairA F 0 1 • (mat k).transpose) := by rw [Matrix.smul_mul, Matrix.mul_smul]
    _ = w * (pairA F 0 1 • mat k).transpose := by rw [Matrix.transpose_smul]
    _ = w := by
      rw [hK', Matrix.transpose_smul, Matrix.transpose_one, Matrix.mul_smul, Matrix.mul_one, hw]
end PositivityTheory.ThKOwn.KPol
