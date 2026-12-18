-- Prove2me | solution 1 for GlobalTheory.FlatModel.evR_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T06:39:15.843661+00:00
-- url     : https://prove2.me/submissions/570d6ebd-98a5-45e7-809f-e1a9fb0dd5fd

import Mathlib
import Definitions.hex_3f.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_P22
import Definitions.hex_70.hex_de.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsHorizontalGeneratorOfCharts_f0ad16e2bc421ec8
import Definitions.hex_25.hex_47.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactification_bcf75bfa1b1cbe2d
import Definitions.hex_57.hex_10.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__InjectiveOfSmulMemRange_2dd4f395430d1cd0
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapPairDetCovec
import Definitions.hex_e5.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTateKernelAtPointStatement
import Definitions.hex_65.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PropZStatementStatement
import Definitions.hex_60.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverStatementHoldsStatement
import Definitions.hex_a8.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartStatementHoldsStatement
import Definitions.hex_53.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectionStatementHoldsStatement
import Definitions.hex_32.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeStatementHoldsStatement
import Definitions.hex_2c.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTateLocalOfKernelAtPointStatement
import Definitions.hex_5b.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericStatementOfCanonicalExtensionStatement
import Definitions.hex_11.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComparisonStatementHoldsStatement
import Definitions.hex_c5.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistenceOfComparisonStatement
import Definitions.hex_de.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftingOfComparisonStatement
import Definitions.hex_49.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateStatementHoldsStatement
import Definitions.hex_f9.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValueStatementHoldsStatement
import Definitions.hex_fd.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundStatementHoldsStatement
import Definitions.hex_50.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointwiseOfTateValueBoundStatement
import Definitions.hex_2b.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnectednessStatementHoldsStatement
import Definitions.hex_44.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GluingOfConnectednessStatement
import Definitions.hex_1d.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PackingStatementHoldsStatement
import Definitions.hex_f4.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanSectionFlatWeight
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_b9.hex_84.Thm_Formalism_L2_Host_HChar_IsUnitary_inv
import Theorems.hex_6d.hex_1a.Thm_Formalism_L2_Host_HChar_LevelLe_inv
import Theorems.hex_9d.hex_77.Thm_Formalism_L2_Host_HChar_TrivOn_inv
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Host_HChar_UnrAt_inv
import Theorems.hex_fb.hex_b4.Thm_Formalism_L2_Pj_CompSplitPfB_cspB_evR_mul
import Theorems.hex_e8.hex_9f.Thm_Formalism_L2_Pj_LocFldPf_isAdicComplete
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_24.hex_a2.Thm_GlobalTheory_AdicCompl_isAdicComplete
import Theorems.hex_83.hex_0d.Thm_GlobalTheory_FlagBundle_Mat_mul_inv
import Theorems.hex_17.hex_9b.Thm_GlobalTheory_GeneratorLaw_Rep_inv
import Theorems.hex_57.hex_ab.Thm_GlobalTheory_GroupGlue_MulCompat_inv
import Theorems.hex_40.hex_c8.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ConjugatePlaceEigen_isAdicComplete
import Theorems.hex_8b.hex_10.Thm_GlobalTheory_IndefiniteRowSideFullHecke_EpsilonPairingZeta_IsIntegers_isAdicComplete
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_d5.hex_1f.Thm_GlobalTheory_PadicComplexHost_isAdicComplete
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_ac.hex_5b.Thm_GlobalTheory_RelExp_HolAt_inv
import Theorems.hex_35.hex_07.Thm_GlobalTheory_SS_ArcInf_Red_inv
import Theorems.hex_b3.hex_10.Thm_GlobalTheory_ShFam_Descent_BM_evR
import Theorems.hex_b0.hex_1c.Thm_GlobalTheory_SimilUnit_IsVal_inv
import Theorems.hex_94.hex_df.Thm_GlobalTheory_Specialise_Specializes_inv
import Theorems.hex_c7.hex_97.Thm_GlobalTheory_SymFrame_HasGen_inv
import Theorems.hex_ec.hex_e8.Thm_GlobalTheory_ThetaCompare_Reg_inv
import Theorems.hex_07.hex_9d.Thm_GlobalTheory_TorusCube_HasVal_inv
import Theorems.hex_8b.hex_48.Thm_GlobalTheory_TwistZero_Triv_inv
import Theorems.hex_9e.hex_35.Thm_GlobalTheory_UT_PhiOrder_Rep_inv
import Theorems.hex_7d.hex_b1.Thm_GlobalTheory_UT_SymFrame_GRep_inv
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_22.hex_34.Thm_GlobalTheory_WeightPoint_HasWtGen_inv
import Theorems.hex_51.hex_01.Thm_GlobalTheory_WeilIntegral_HasGen_inv
import Theorems.hex_58.hex_66.Thm_GlobalTheory_ZH_PowSec_Reg_inv
import Theorems.hex_e1.hex_6b.Thm_GlobalTheory_ZH_TorusVal_NormIs_inv
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_75.hex_79.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_LUPf_LowU_inv
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1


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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open NumberField IsDedekindDomain
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open Formalism.L2.Pj GlobalTheory.HTLat GlobalTheory.HTLat.OmegaRank GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.CompHt GlobalTheory.FlatCore GlobalTheory.LineNorm
attribute [local instance] Over.cartesianMonoidalCategory
attribute [local instance] algPadicInt algPadicField towerPadic factPadic GlobalTheory.PadicComplexHost.isAdicComplete
open GlobalTheory GlobalTheory.FlatModel
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
variable {l l' : Level H} {Xo : Moduli Dw l} {Xo' : Moduli Dw l'} {c : Coeff l} {c' : Coeff l'} {W : ValuationSubring ℂ}
  {Y : Model Xo' c' (c'.V W).subtype} {r : Xo'.XF c' ⟶ Xo.XF c} {ν : SABMap Y.oF.t Xo.univ.t (r ≫ pullback.fst _ _)}
  {hle : c.F ≤ c'.F} {r₀ : ℕ} {U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r₀} {x : ℝ} {Z : Comp Xo c} {τ : Psi H}
  {la : HeightOneSpectrum (𝓞 c.F)} {p : ℕ} [Fact p.Prime] {Xw : Y.X.Opens}
namespace GlobalTheory.FlatModel
theorem _root_.solution [StarRing (𝓞 E)] [Algebra c.F ℂ_[p]] (s : ArchSec U x Z (flatWt Dw τ)) (hc : IsCover Y r hle Z la p Xw)
    {yb yy} {P : PtP E p} {π ψ y} (ht : IsTest p Xw yb) (h : HTAt Y r ν yb yy P π ψ y) : evR Xo c s.sig y ≠ 0 := by
  have hZ : LiesOn Z y := fun z => by
    rw [h.2.2.1, Scheme.Hom.comp_apply]
    refine hc.2.2.2.2.2.2.1 _ (ht.2 ⟨z, ?_⟩)
    rw [h.1.1, Scheme.Hom.comp_apply]
  have h1 : evR Xo c s.sig y * evR Xo c s.inv y = 1 := by
    rw [← CompSplitPfB.cspB_evR_mul, s.mul_inv, evR_idem hZ h.2.1]
  exact left_ne_zero_of_mul_eq_one h1
end GlobalTheory.FlatModel
