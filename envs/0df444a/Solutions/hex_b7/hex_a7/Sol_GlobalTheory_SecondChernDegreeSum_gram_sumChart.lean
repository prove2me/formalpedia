-- Prove2me | solution 1 for GlobalTheory.SecondChernDegreeSum.gram_sumChart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-07T18:50:40.62542+00:00
-- url     : https://prove2.me/submissions/4b5b893a-e91b-427c-86fa-447fb291f835

import Mathlib
import Definitions.hex_c1.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsFlagModelHermSum
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_de.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsColimitCokernelCoforkBiprodMap
import Definitions.hex_f3.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBcFiniteOfIso
import Definitions.hex_92.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BcDensEqOfGram
import Definitions.hex_92.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResidueDegreeOfIsOpenImmersion
import Definitions.hex_ca.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullRegCoverIsCInf
import Definitions.hex_d6.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubmatrixSchurComplementCompatStatement
import Definitions.hex_74.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantMetricIsometricStatement
import Definitions.hex_9b.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrthogonalSumPullbackIsometricStatement
import Definitions.hex_e1.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCh2DegOrthSumOfExists
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_f6.hex_5f.Thm_GlobalTheory_FiniteCoh_biprod
import Theorems.hex_23.hex_da.Thm_GlobalTheory_HermFrame_conj_form
import Theorems.hex_74.hex_0c.Thm_GlobalTheory_HermFrame_posDef_subGram
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_c9.hex_e8.Thm_GlobalTheory_IsSymplecticBasisOfType_isUnit
import Theorems.hex_18.hex_41.Thm_GlobalTheory_Met_conj_form
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_44.hex_9f.Thm_GlobalTheory_ProjVar_PosCurrent_congr
import Theorems.hex_a2.hex_aa.Thm_GlobalTheory_ProjVar_Var_mPsh_congr
import Theorems.hex_5d.hex_fe.Thm_GlobalTheory_QCoh_IsFlatOver_biprod
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_4d.hex_99.Thm_GlobalTheory_VB_IsVB_biprod
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_57.hex_6b.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_gram


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB
open GlobalTheory GlobalTheory.SecondChernDegreeSum
open Limits VMetric
variable {k : Type} [CommRing k] {X : Scheme.{0}} {p : X ⟶ Sp k}
open VBExt HermFrame Filter Topology
open GlobalTheory.Twist (resM app_resM)
open scoped ComplexOrder
variable {S S' : ShortComplex X.Modules} {T : X.Modules} {r m s : ℕ}
  {u₁ : S'.X₁ ⟶ S.X₁} {u₂ : S'.X₂ ⟶ S.X₂} {v : T ⟶ S.X₁}
namespace GlobalTheory.SecondChernDegreeSum
theorem _root_.solution {σ : k →+* ℂ} (hS : S.ShortExact) (w : u₁ ≫ S.f = S'.f ≫ u₂)
    [IsIso (biprod.desc u₁ v)] (φ : S'.X₃ ≅ S.X₃) (hφ : S'.g ≫ φ.hom = u₂ ≫ S.g)
    {h : Met p σ S.X₂ (r + m + s)} {h' : Met p σ S'.X₂ (r + s)}
    (e₁ : ∀ (U : X.Opens) (a b : Γ(S'.X₂, U)), ∀ y ∈ ptsIn p σ U,
      h.form (u₂.app U a) (u₂.app U b) y = h'.form a b y)
    (e₂ : ∀ (U : X.Opens) (a : Γ(S'.X₂, U)) (t : Γ(T, U)), ∀ y ∈ ptsIn p σ U,
      h.form (u₂.app U a) ((v ≫ S.f).app U t) y = 0)
    (a : AdaptedChart S' r s) (f : Fin m → Γ(T, a.U)) (hf : IsFrame f) {y : CxPts p σ}
    (hy : y ∈ ptsIn p σ a.U) :
    let K := h.gram (sumChart (u₁ := u₁) (v := v) φ hφ a f hf).frame y
    let j : Fin r ⊕ Fin s → Fin (r + m) ⊕ Fin s := Sum.map (fun a => finSumFinEquiv (Sum.inl a)) id
    K.submatrix j j = h'.gram a.frame y ∧
      (∀ x (b : Fin m), K (j x) (Sum.inl (finSumFinEquiv (Sum.inr b))) = 0 ∧
        K (Sum.inl (finSumFinEquiv (Sum.inr b))) (j x) = 0) ∧ IsUnit (subGram K).det := by
  intro K j
  have f₁ (x) : (sumChart (u₁ := u₁) (v := v) φ hφ a f hf).frame (j x) = u₂.app a.U (a.frame x) := by
    rcases x with x | x
    · change S.f.app a.U (Sum.elim _ _ (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl x)))) = _
      rw [Equiv.symm_apply_apply]
      exact congr(($w).app a.U (a.e x))
    · rfl
  have f₂ (b : Fin m) : (sumChart (u₁ := u₁) (v := v) φ hφ a f hf).frame
      (Sum.inl (finSumFinEquiv (Sum.inr b))) = (v ≫ S.f).app a.U (f b) := by
    change S.f.app a.U (Sum.elim _ _ (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr b)))) = _
    rw [Equiv.symm_apply_apply]
    rfl
  have z (x) (b : Fin m) : K (j x) (Sum.inl (finSumFinEquiv (Sum.inr b))) = 0 :=
    (congrArg₂ (fun s t => h.form s t y) (f₁ x) (f₂ b)).trans (e₂ _ _ _ y hy)
  refine ⟨Matrix.ext fun x x' => (congrArg₂ (fun s t => h.form s t y) (f₁ x) (f₁ x')).trans
    (e₁ _ _ _ y hy), fun x b => ⟨z x b, ?_⟩,
    (posDef_subGram (h.posDef_gram_frame hS
      (sumChart (u₁ := u₁) (v := v) φ hφ a f hf) hy)).det_pos.ne'.isUnit⟩
  exact (h.conj_form _ _ y).symm.trans ((congrArg (starRingEnd ℂ) (z x b)).trans (map_zero _))
end GlobalTheory.SecondChernDegreeSum
