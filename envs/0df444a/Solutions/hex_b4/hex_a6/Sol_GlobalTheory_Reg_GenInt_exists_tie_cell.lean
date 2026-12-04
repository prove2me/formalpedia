-- Prove2me | solution 1 for GlobalTheory.Reg.GenInt.exists_tie_cell
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T08:27:27.312324+00:00
-- url     : https://prove2.me/submissions/49a162f7-76f5-4e5d-a1f9-746147282923

import Mathlib
import Definitions.hex_b6.hex_72.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_MatrixTwoByTwoCongr
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_94.hex_d8.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameCharts
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_2f.hex_fe.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsGenFrGenFr
import Definitions.hex_01.hex_77.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameChangeCommBaseChange
import Definitions.hex_93.hex_58.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameChangeExistsUniqueOfSamePoint
import Definitions.hex_1e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IntegralFrameChangeIntegralInvertibleMatrix
import Definitions.hex_31.hex_36.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_NonemptyLift
import Definitions.hex_e9.hex_06.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsModelChartGenericPointComponentStatement
import Definitions.hex_50.hex_09.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_TieBaseChange
import Definitions.hex_59.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsFrPtTie
import Definitions.hex_96.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_FramedPointIntegralIntegralCellAnyModelStatement
import Definitions.hex_87.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_LieBasisCoordinatesBijectiveTangent
import Definitions.hex_b9.hex_be.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_IsCombAtIffCoordinateCombination
import Definitions.hex_46.hex_99.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_IsEigenvectorIffLieBasisCoordinates
import Definitions.hex_fb.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsChartFiniteType
import Definitions.hex_94.hex_18.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsIntegralPivotDecomposition
import Definitions.hex_8a.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_GenericFrameIntegralOffFinitelyManyFunctions
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_a8.hex_cc.Thm_GlobalTheory_Reg_VecComb_isCombAt_iff_vec
import Theorems.hex_65.hex_96.Thm_GlobalTheory_Reg_exists_frPt_tie
import Theorems.hex_f1.hex_42.Thm_GlobalTheory_Reg_isEigAt_iff_eig
import Theorems.hex_ae.hex_a5.Thm_GlobalTheory_Reg_vec_bijective
import Theorems.hex_0a.hex_f3.Thm_GlobalTheory_SecGlue_Can_unique
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_b7.hex_20.Thm_GlobalTheory_exists_integral_pivot_decomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg GlobalTheory.Frames
noncomputable section
open GlobalTheory GlobalTheory.Reg GlobalTheory.Reg.GenInt
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
namespace GlobalTheory.Reg.GenInt
theorem _root_.solution (hT : Out.SecTwistSt) {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β}
    (M : MChart Y) {R : Type} [Field R] [Algebra c.F R] (f : Γ(Y.X, M.U) →+* R) (y : FrPt Xo c R)
    (Λ : M.Lift f y.x) : ∃ (ix : ∀ τ : E →+* ℂ, Fin (Dw.mult τ) ↪ Fin M.n)
      (u : ∀ τ : E →+* ℂ, Matrix (Fin M.n) (Fin (Dw.mult τ)) R) (y₀ : FrPt Xo c R),
      (∀ τ, InCell (ix τ) (u τ)) ∧ y₀.x = y.x ∧ M.Comparison₂ f u y₀ := by
  obtain ⟨b1, b2, b3⟩ := GlobalTheory.Reg.vec_bijective E H Dw l Xo c O β Y M R f y.x Λ
  have bc := GlobalTheory.Reg.VecComb.isCombAt_iff_vec E H Dw l Xo c O β Y M R f y.x Λ
  have be := GlobalTheory.Reg.isEigAt_iff_eig E H Dw l Xo c O β Y M R f y.x Λ
  choose cv hcv using fun τ i => (b3 _ (y.tan τ i)).exists
  let g : ∀ τ : E →+* ℂ, Matrix (Fin M.n) (Fin (Dw.mult τ)) R := fun τ => Matrix.of fun j i => cv τ i j
  have hg : ∀ τ a, (g τ).mulVec a = ∑ i, a i • cv τ i := fun τ a => by
    funext j
    simp [g, Matrix.mulVec, dotProduct, Finset.sum_apply, _root_.mul_comm]
  have hE : ∀ τ a, M.Eig f τ ((g τ).mulVec a) := fun τ a r => by
    rw [hg, Matrix.mulVec_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mulVec_smul, (be τ _ _ (hcv τ i)).1 (y.eig τ i) r, smul_comm]
  have hB : ∀ τ v, M.Eig f τ v → ∃! a : Fin (Dw.mult τ) → R, (g τ).mulVec a = v := fun τ v hv => by
    obtain ⟨w, hw, -⟩ := b1 v
    obtain ⟨a, ha, hau⟩ := y.basis τ w (b2 v w hw) ((be τ v w hw).2 hv)
    refine ⟨a, ?_, fun a' ha' => hau a' ((bc _ _ _ a' w (hcv τ)).2 ?_)⟩
    · show (g τ).mulVec a = v
      rw [hg]
      exact (b3 w (b2 v w hw)).unique ((bc _ _ _ a w (hcv τ)).1 ha) hw
    · rw [← hg, ha']; exact hw
  have hli : ∀ τ, LinearIndependent R (g τ).transpose := fun τ => by
    exact Matrix.mulVec_injective_iff.1 fun a a' h => (hB τ _ (hE τ a')).unique h rfl
  choose ix u b _ h0 h1 hb hd hub using fun τ =>
    GlobalTheory.exists_integral_pivot_decomposition R ⊤ _ _ (g τ) (hli τ)
  have hdet : ∀ τ, IsUnit (b τ).det := fun τ => by
    rw [Matrix.det_of_upperTriangular (hb τ)]
    exact (Finset.prod_ne_zero_iff.2 fun i _ => hd τ i).isUnit
  have hu : ∀ τ a, (u τ).mulVec a = (g τ).mulVec ((b τ)⁻¹.mulVec a) := fun τ a => by
    rw [hub, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (hdet τ), Matrix.mul_one]
  obtain ⟨y₀, hx, ht⟩ := GlobalTheory.Reg.exists_frPt_tie hT E H Dw l Xo c O β Y M R f y.x Λ u (fun τ i => by
      have e : (fun j => u τ j i) = (u τ).mulVec (Pi.single i 1) := by
        funext j; simp
      rw [e, hu]; exact hE τ _) (fun τ v hv => by
      obtain ⟨a, ha, hau⟩ := hB τ v hv
      refine ⟨(b τ).mulVec a, ?_, fun a' ha' => ?_⟩
      · show (u τ).mulVec ((b τ).mulVec a) = v
        rw [Matrix.mulVec_mulVec, ← hub]; exact ha
      · rw [← hau ((b τ)⁻¹.mulVec a') (by rw [← ha', hu]), Matrix.mulVec_mulVec,
          Matrix.mul_nonsing_inv _ (hdet τ), Matrix.one_mulVec])
  exact ⟨ix, u, y₀, fun τ => ⟨h0 τ, h1 τ⟩, hx, ht⟩
end GlobalTheory.Reg.GenInt
