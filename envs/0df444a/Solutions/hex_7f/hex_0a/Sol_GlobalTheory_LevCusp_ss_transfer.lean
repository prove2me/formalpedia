-- Prove2me | solution 1 for GlobalTheory.LevCusp.ss_transfer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T21:02:17.026917+00:00
-- url     : https://prove2.me/submissions/ee3da573-3ae2-4885-8e27-70597a0f7a6a

import Mathlib
import Definitions.hex_2c.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CongModRefl
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_f4.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelCoverComplexModelsComponentsIsometriesDegreStatement
import Definitions.hex_45.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelCoverPullbackReadingEqUnitConstPowMul
import Definitions.hex_e6.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_SiegelSpaceAlgebraHolds
import Definitions.hex_21.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MemCuspFormsOfMultipleRationalIsometryMove
import Definitions.hex_76.hex_7f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MaximumBoundField
import Definitions.hex_be.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeanZeroCompSmulPeriodicFundamentalDomainStatement
import Definitions.hex_9e.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPosNatSmulMemOfSpanningNumberFieldLatticeStatement
import Definitions.hex_3d.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspFormIffLevelCoverPullback
import Theorems.hex_87.hex_07.Thm_GlobalTheory_LevCusp_mem_dom_isom
import Theorems.hex_4a.hex_85.Thm_GlobalTheory_LevCusp_mem_SS_of_isom
import Theorems.hex_5e.hex_fe.Thm_Formalism_L2_Pj_LieAlg_herm
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_d5.hex_48.Thm_GlobalTheory_AnalyticHom_val_mul
import Theorems.hex_8b.hex_dc.Thm_GlobalTheory_AnalyticHom_val_one
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_89.hex_37.Thm_GlobalTheory_FlatLine_ConstSec_ext
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_8b.hex_67.Thm_GlobalTheory_KeyRoot_IsValAt_map
import Theorems.hex_c2.hex_f3.Thm_GlobalTheory_KeyRoot_IsVal_map
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_d5.hex_97.Thm_GlobalTheory_PullIso_val_mul
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_c8.hex_bf.Thm_GlobalTheory_ThFr_IsSamePt_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_67.hex_72.Thm_GlobalTheory_WeilExp_val_mul
import Theorems.hex_67.hex_8c.Thm_GlobalTheory_ZH_RatModel_val_mul
import Theorems.hex_38.hex_4a.Thm_GlobalTheory_ZH_RatModel_val_one
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_0a.hex_b8.Thm_P2M_GlobalTheory_SW_Nbr_Int__symm_b5c59deb8a7e
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.L2.Theta Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.AllWt GlobalTheory.LevGeo GlobalTheory.LevPull GlobalTheory.FieldBC
open scoped ENNReal
noncomputable section
open GlobalTheory GlobalTheory.LevCusp
open GlobalTheory.Dict (castFr)
open scoped Matrix
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
namespace GlobalTheory.LevCusp
theorem _root_.solution (X₂ X : Data E r) (hΨ : ∀ τ, τ ∈ X₂.Ψ ↔ τ ∈ X.Ψ) (hG : X₂.Gm = X.Gm) (hp : X₂.p0 = X.p0)
    (δ : GL (Fin r) E)
    (hδ : ∀ v w, herm X₂.Gm ((δ : Matrix (Fin r) (Fin r) E).mulVec v) ((δ : Matrix (Fin r) (Fin r) E).mulVec w) =
      herm X₂.Gm v w)
    (la₂ : Wt X₂.Ψ r) (la : Wt X.Ψ r) (hla : ∀ τ (h₂ : τ ∈ X₂.Ψ) (h : τ ∈ X.Ψ) i, la₂ ⟨τ, h₂⟩ i = la ⟨τ, h⟩ i)
    (P₂ : Frame X₂.Ψ r → ℂ) (P : Frame X.Ψ r → ℂ) (t : ℂ) (ht : ‖t‖ = 1)
    (hrel : ∀ x ∈ X₂.dom, ∀ x' : Frame X.Ψ r, (∀ τ (h₂ : τ ∈ X₂.Ψ) (h : τ ∈ X.Ψ),
      mat x' ⟨τ, h⟩ = (δ : Matrix (Fin r) (Fin r) E).map τ * mat x ⟨τ, h₂⟩) → P₂ x = t * P x') (hξ : X₂.ξ0 = X.ξ0) (hP₂ : X₂.IsSec la₂ P₂) (hP : X.IsSec la P) :
    P₂ ∈ X₂.SS la₂ ↔ P ∈ X.SS la := by
  have hψ : X₂.Ψ = X.Ψ := Finset.ext hΨ
  have ht0 : t ≠ 0 := norm_ne_zero_iff.1 (by rw [ht]; exact one_ne_zero)
  have hiso : ∀ u v, herm X.Gm ((δ : Matrix (Fin r) (Fin r) E) *ᵥ u) ((δ : Matrix (Fin r) (Fin r) E) *ᵥ v) =
      herm X₂.Gm u v := fun u v => by rw [← hG]; exact hδ u v
  have hiso' : ∀ u v, herm X₂.Gm (((δ⁻¹ : GL (Fin r) E) : Matrix (Fin r) (Fin r) E) *ᵥ u)
      (((δ⁻¹ : GL (Fin r) E) : Matrix (Fin r) (Fin r) E) *ᵥ v) = herm X.Gm u v := fun u v => by
    have e := hδ (((δ⁻¹ : GL (Fin r) E) : Matrix (Fin r) (Fin r) E) *ᵥ u)
      (((δ⁻¹ : GL (Fin r) E) : Matrix (Fin r) (Fin r) E) *ᵥ v)
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Matrix.one_mulVec, Matrix.one_mulVec] at e
    rw [← e, hG]
  constructor
  · intro h2
    refine mem_SS_of_isom X X₂ δ⁻¹ hψ.symm hp.symm hξ.symm hiso' la la₂ (fun τ i => hla τ.1 τ.2 _ i) P P₂ t⁻¹ hP h2
      (fun y hy => ?_)
    have hx := mem_dom_isom hψ.symm hp.symm hiso' hy
    have e := hrel _ hx y (fun τ h₂ h => by
      show mat y ⟨τ, h⟩ = _ * ((((δ⁻¹ : GL (Fin r) E) : Matrix (Fin r) (Fin r) E).map τ) * mat y ⟨τ, _⟩)
      rw [← Matrix.mul_assoc, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← map_mul, ← Units.val_mul,
        mul_inv_cancel, Units.val_one, map_one, Matrix.one_mul])
    rw [e, ← mul_assoc, inv_mul_cancel₀ ht0, one_mul]
  · intro h1
    exact mem_SS_of_isom X₂ X δ hψ hp hξ hiso la₂ la (fun τ i => (hla τ.1 _ τ.2 i).symm) P₂ P t hP₂ h1
      (fun x hx => hrel x hx _ (fun τ h₂ h => rfl))
end GlobalTheory.LevCusp
