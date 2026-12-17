-- Prove2me | solution 1 for GlobalTheory.IndexIdeal.exists_isFrame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T10:09:04.035499+00:00
-- url     : https://prove2.me/submissions/7f84ed2f-4da5-4d28-a049-43e1f2f92b6b

import Mathlib
import Definitions.hex_67.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateModuleGramRelationsBlocksOrthogonal
import Definitions.hex_b5.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealNormEquationFromLocalAssociatesStatement
import Definitions.hex_47.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateLinearTensorModuleDecompositionStatement
import Definitions.hex_b9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExponentialLatticeEndomorphismLiftStatement
import Definitions.hex_30.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasisLatTQuotPure
import Theorems.hex_1f.hex_4e.Thm_GlobalTheory_IndexIdeal_exists_isFrame_complex
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_bf.hex_e6.Thm_GlobalTheory_GramAt_exists_patT_equiv
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.HTLat GlobalTheory.EigenSplit
open scoped TensorProduct NNReal
open GlobalTheory GlobalTheory.IndexIdeal
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CompHt GlobalTheory.CM GlobalTheory.FlatCM GlobalTheory.PointMap GlobalTheory.GramAt
attribute [local instance] Over.cartesianMonoidalCategory
variable {ℓ : ℕ} [Fact ℓ.Prime] {C : Type} [Field C] {v : Valuation C ℝ≥0} {O : Type} [CommRing O] [Algebra O C]
variable {E : Type} [Field E] [NumberField E]
variable [IsCMField E] {H : Host E} {K : Type} [Field K] [NumberField K] [IsAlgClosed C] [CharZero C]
  (hv : v.Integers O) (ε : Eps ℓ C) (i : K →+* C)
namespace GlobalTheory.IndexIdeal
theorem _root_.solution (T : PAT H (Sp (𝓞 K))) (κ : Type) [Fintype κ]
    (h : 2 * T.g = Fintype.card κ * Module.finrank ℚ E) : letI := H.starRing
    ∃ f : (κ → ℤ_[ℓ] ⊗[ℤ] 𝓞 E) ≃ₗ[ℤ_[ℓ]] (patPoint hv ε i T).T, IsFrame (patPoint hv ε i T) f := by
  classical
  letI := H.starRing
  obtain ⟨ε'⟩ : Nonempty (Eps ℓ ℂ) := inferInstance
  have hv' : (1 : Valuation ℂ ℝ≥0).Integers ℂ :=
    ⟨fun _ _ h => h, fun x => Valuation.one_apply_le_one x, fun {x} _ => ⟨x, rfl⟩⟩
  let i' : K →+* ℂ := (IsAlgClosed.lift (R := ℚ) (S := K) (M := ℂ)).toRingHom
  obtain ⟨e, he, -⟩ := exists_patT_equiv (H := H) hv' ε' i' hv ε i
  obtain ⟨f, hf⟩ := exists_isFrame_complex (patPoint hv' ε' i' T) κ h
  exact ⟨f.trans (e T), fun a r => (congrArg (e T) (hf a r)).trans (he T a _)⟩
end GlobalTheory.IndexIdeal
