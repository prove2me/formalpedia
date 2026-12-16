-- Prove2me | solution 1 for GlobalTheory.TorusRM.lbIso_lam_of_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T09:25:38.456785+00:00
-- url     : https://prove2.me/submissions/46851613-bcce-4109-97cd-7cf39f4a4afc

import Mathlib
import Definitions.hex_be.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HilbertKodairaSpencer_8676c4eff2219fde
import Definitions.hex_5f.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAHOfIsFactorAH
import Definitions.hex_1d.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaNonvanishingBundleGenerated
import Definitions.hex_85.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductAbelianUniformization
import Definitions.hex_fa.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_DifferentiableOnProdOfForall
import Definitions.hex_96.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LbIsoOfSameFactor
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_c6.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsFactorAHLamDiag
import Definitions.hex_50.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianFormsAddOfFactorProduct
import Theorems.hex_be.hex_1e.Thm_GlobalTheory_TorusRM_LamAdd_lamUnif_ex
import Theorems.hex_76.hex_47.Thm_GlobalTheory_TorusRM_LamAdd_Q_add
import Theorems.hex_df.hex_6e.Thm_GlobalTheory_TorusRM_LamAdd_lam_shift
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_c0.hex_d9.Thm_Formalism_L2_Pj_ex_add
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_47.hex_30.Thm_GlobalTheory_GenericIso_GenericRel_comm
import Theorems.hex_58.hex_f2.Thm_GlobalTheory_HolUnifSec_hasGen_of_periodic
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker
import Theorems.hex_d8.hex_02.Thm_GlobalTheory_KeyKa_KoszulEx_Resolves_ex
import Theorems.hex_b3.hex_49.Thm_GlobalTheory_ProjSpace_isProjOver_pullback
import Theorems.hex_3f.hex_3d.Thm_GlobalTheory_SS_Translates_Ext_div
import Theorems.hex_1b.hex_f1.Thm_GlobalTheory_SectionCount_PolyHom_div
import Theorems.hex_dd.hex_81.Thm_GlobalTheory_SharpAdjoint_isLB_linComb
import Theorems.hex_af.hex_0a.Thm_GlobalTheory_Toroidal_TorModel_n3
import Theorems.hex_78.hex_42.Thm_GlobalTheory_WeightGen_HasGen_div
import Theorems.hex_82.hex_e4.Thm_GlobalTheory_ZH_RatModel_IsHom_div
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_10.hex_f4.Thm_GlobalTheory_top_le_preimage_inf
import Theorems.hex_38.hex_83.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_AbelianSchemeGerms_isAbelianScheme_tensor
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_c1.hex_30.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimB_ex_add
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_51.hex_e3.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_div
import Theorems.hex_7e.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_linComb
import Theorems.hex_b1.hex_9c.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_exp_add
import Theorems.hex_d4.hex_72.Thm_ReciprocityTheory_L2DbarEstimates_E_comm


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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory MonObj TensorProduct NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.RealMult GlobalTheory.TorusRM
open scoped nonZeroDivisors
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.TorusRM.LamAdd GlobalTheory.ProdUnifSq
namespace GlobalTheory.TorusRM
theorem _root_.solution : ∀ (g : ℕ) (A : Over (Sp ℂ)) [GrpObj A], IsAbelianScheme A → IsProjOver A.hom →
    ∀ (M₁ M₂ M₃ : LB A.left) (u₁ : HolUnif A M₁ g) (u₂ : HolUnif A M₂ g) (u₃ : HolUnif A M₃ g)
      (H₁ H₂ H₃ : Matrix (Fin g) (Fin g) ℂ) (χ₁ : u₁.Λ → ℂ) (χ₂ : u₂.Λ → ℂ) (χ₃ : u₃.Λ → ℂ),
    M₁.IsLB → M₂.IsLB → M₃.IsLB → u₂.ex = u₁.ex → u₃.ex = u₁.ex →
    IsFactorAH u₁ H₁ χ₁ → IsFactorAH u₂ H₂ χ₂ → IsFactorAH u₃ H₃ χ₃ → H₃ = H₁ + H₂ →
    LBIso (abelian₂ A M₂) (LB.div (abelian₂ A M₃) (abelian₂ A M₁)) := by
  intro g A _ hA hP M₁ M₂ M₃ u₁ u₂ u₃ H₁ H₂ H₃ χ₁ χ₂ χ₃ h1 h2 h3 he2 he3 f1 f2 f3 hH
  haveI : IsCommMonObj A := hA.comm
  have hl1 : (abelian₂ A M₁).IsLB := LB.isLB_linComb h1 _ _
  have hl2 : (abelian₂ A M₂).IsLB := LB.isLB_linComb h2 _ _
  have hl3 : (abelian₂ A M₃).IsLB := LB.isLB_linComb h3 _ _
  have hPP : IsProjOver (A ⊗ A).hom := GlobalTheory.ProjSpace.isProjOver_pullback hP hP
  refine GlobalTheory.HolUnifSec.hasGen_of_periodic (A ⊗ A) (AbelianSchemeGerms.isAbelianScheme_tensor A A hA hA) hPP _
    (LB.isLB_div (LB.isLB_div hl3 hl1) hl2) (g + g)
    (GlobalTheory.SameFactor.divUnif (lamUnif u₁ u₂ he2) (GlobalTheory.SameFactor.divUnif (lamUnif u₁ u₁ rfl) (lamUnif u₁ u₃ he3) rfl) rfl)
    (fun _ => 1) (differentiable_const _) (fun _ => one_ne_zero) ?_
  intro l hl p z hz
  obtain ⟨hz12, hz2⟩ := (GlobalTheory.top_le_preimage_inf _ _ _).1 hz
  obtain ⟨hz3, hz1⟩ := (GlobalTheory.top_le_preimage_inf _ _ _).1 hz12
  have hexl : (sqUnif A u₁).ex (z + l) = (sqUnif A u₁).ex z := by
    rw [(sqUnif A u₁).ex_add, ((sqUnif A u₁).ker l).2 hl, _root_.mul_one]
  have e1 := lam_shift u₁ u₁ rfl h1 f1 p.1.2 z l hl hz1
  have e2 := lam_shift u₁ u₂ he2 h2 f2 p.2 z l hl hz2
  have e3 := lam_shift u₁ u₃ he3 h3 f3 p.1.1 z l hl hz3
  have n1 := (lamUnif u₁ u₁ rfl).fr_ne p.1.2 (z + l) (by rw [lamUnif_ex, hexl]; exact hz1)
  have n2 := (lamUnif u₁ u₂ he2).fr_ne p.2 (z + l) (by rw [lamUnif_ex, hexl]; exact hz2)
  have n3 := (lamUnif u₁ u₃ he3).fr_ne p.1.1 (z + l) (by rw [lamUnif_ex, hexl]; exact hz3)
  show 1 * ((lamUnif u₁ u₃ he3).fr p.1.1 (z + l) * ((lamUnif u₁ u₁ rfl).fr p.1.2 (z + l))⁻¹ *
      ((lamUnif u₁ u₂ he2).fr p.2 (z + l))⁻¹) =
    1 * ((lamUnif u₁ u₃ he3).fr p.1.1 z * ((lamUnif u₁ u₁ rfl).fr p.1.2 z)⁻¹ * ((lamUnif u₁ u₂ he2).fr p.2 z)⁻¹)
  rw [e1, e2, e3, hH, Q_add, Complex.exp_add]
  have q1 := Complex.exp_ne_zero (Q H₁ z l)
  have q2 := Complex.exp_ne_zero (Q H₂ z l)
  field_simp
end GlobalTheory.TorusRM
