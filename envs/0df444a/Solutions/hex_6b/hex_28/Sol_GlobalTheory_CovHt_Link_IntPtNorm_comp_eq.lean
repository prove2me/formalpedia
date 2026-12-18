-- Prove2me | solution 1 for GlobalTheory.CovHt.Link.IntPtNorm.comp_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-17T23:21:40.319319+00:00
-- url     : https://prove2.me/submissions/3e05eb6d-4e7e-44f7-9f77-052a2f1eaa69

import Mathlib
import Definitions.hex_51.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DrAtNonneg
import Definitions.hex_45.hex_40.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GrNormPosOfBasis
import Definitions.hex_59.hex_01.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DualGramInterpGram
import Definitions.hex_68.hex_47.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EigenframeGenericAffineOpen
import Definitions.hex_b5.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagComponentsBijectModuliComponents
import Definitions.hex_68.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PreimageConnectedComponentMem
import Definitions.hex_6e.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenframeCoordinateGradedNormStatement
import Definitions.hex_24.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagCompactificationSectionWeightStatement
import Definitions.hex_37.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralPointComplexTangentVectorStatement
import Definitions.hex_2e.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentVectorsIntegralCombinationStatement
import Definitions.hex_2f.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticSectionPadicBound
import Theorems.hex_99.hex_11.Thm_Formalism_BasicNotions_DGamMink_smooth
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_f9.hex_6c.Thm_Formalism_L2_NT_IsTeich_injective
import Theorems.hex_af.hex_4a.Thm_Formalism_L2_Pj_CompSplitPfD_cspD_comp_disj
import Theorems.hex_46.hex_d0.Thm_Formalism_L2_Pj_FrCov_Rl_uniq
import Theorems.hex_14.hex_8a.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_ExpUniqLoc_uniq
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_a0.hex_32.Thm_GlobalTheory_CovHt_Link_exists_equiv_over
import Theorems.hex_be.hex_55.Thm_GlobalTheory_Dec_IsZEigen_smooth
import Theorems.hex_6b.hex_39.Thm_GlobalTheory_Dec_IsZFinite_smooth
import Theorems.hex_8f.hex_e2.Thm_GlobalTheory_FlagTan_KSIso_injective
import Theorems.hex_11.hex_64.Thm_GlobalTheory_Frames_Model_FrameRing_injective
import Theorems.hex_65.hex_45.Thm_GlobalTheory_IndefiniteRowSideFullHecke_TameGeneratorWindow_TameDistinct_injective
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_IsCoaction_injective
import Theorems.hex_f4.hex_cf.Thm_GlobalTheory_IsPolynomialFunction_continuous
import Theorems.hex_85.hex_43.Thm_GlobalTheory_KS_EpsBundle_uniq
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_03.hex_23.Thm_GlobalTheory_PolFan_IsCone_injective
import Theorems.hex_72.hex_25.Thm_GlobalTheory_RealWeil_IsHeis_continuous
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_1f.hex_71.Thm_GlobalTheory_SeriesTie_Faithful_injective
import Theorems.hex_4e.hex_16.Thm_GlobalTheory_ShFam_PtComp_preimage_connectedComponent_mem
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_a0.hex_3b.Thm_GlobalTheory_UnivPol_smooth
import Theorems.hex_98.hex_65.Thm_GlobalTheory_VB_IsSplitBy_injective
import Theorems.hex_fd.hex_b8.Thm_GlobalTheory_ZH_TestMap_smooth
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_b4.hex_8a.Thm_GlobalTheory_ZM_SegreCoord_uniq
import Theorems.hex_fc.hex_9e.Thm_PI_KoszulExact_uniq
import Theorems.hex_d8.hex_27.Thm_PI_StabSplit_Alg_uniq
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim
import Theorems.hex_77.hex_7c.Thm_ReciprocityTheory_L2DbarEstimates_Ck_continuous
import Theorems.hex_0b.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Holo_smooth
import Theorems.hex_d4.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_continuous
import Theorems.hex_de.hex_69.Thm_ReciprocityTheory_L2DbarEstimates_Y_WeightedAtlas_SmoothFn_continuous
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovHt.Link GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.Cartier GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal
open AlgebraicGeometry CategoryTheory
open GlobalTheory.Toroidal
open Formalism.MainNotions.DIV.Cons (intO)
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CovHt GlobalTheory.CovHt.Link GlobalTheory.CovHt.Link.IntPtNorm
variable {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A} {s : FinalTheorems S κ}
namespace GlobalTheory.CovHt.Link.IntPtNorm
theorem _root_.solution (Φ : s.Flag) (k : s.Comp) (Z : Comp s.Xo κ.c) (hk : Over Φ k Z) {K : Type} [Field K] [Algebra κ.c.F K]
    (y : FrPt s.Xo κ.c K) (hy : AllWt.LiesOn Z y) (i : s.Comp) (q : Sp K ⟶ (Φ.C i).Y.X)
    (h : q ≫ (Φ.C i).π = AllWt.ptF y ≫ s.T.Z.jQ) : i = k := by
  have hsm : Smooth (genStr s.T.Z) := haveI := s.T.smooth; SmoothOfRelativeDimension.smooth S.Dw.dim _
  have uniq : ∀ (a : s.Comp) {Z Z' : Comp s.Xo κ.c}, Over Φ a Z → Over Φ a Z' → Z = Z' := fun a Z Z' h h' => by
    by_contra hne
    let u : Sp (Φ.C a).Y.Fn := (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (Φ.C a).Y.Fn)
    exact Set.disjoint_left.1 (CompSplitPfD.cspD_comp_disj _ _ _ _ hne) (h u) (h' u)
  let t : Sp K := (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum K)
  have ht : (Φ.C i).π (q t) = s.T.Z.jQ (AllWt.ptF y t) := by
    rw [← Scheme.Hom.comp_apply, h, Scheme.Hom.comp_apply]
  have hW := GlobalTheory.ShFam.PtComp.preimage_connectedComponent_mem s.T.Z hsm ((Φ.C i).π (q t))
  have eZ : (⟨_, hW⟩ : Comp s.Xo κ.c) = Z := by
    by_contra hne
    refine Set.disjoint_left.1 (CompSplitPfD.cspD_comp_disj _ _ _ _ hne) ?_ (hy t)
    show s.T.Z.jQ _ ∈ connectedComponent _
    rw [ht]
    exact mem_connectedComponent
  have hO' : Over Φ i Z := by
    intro u
    rw [← eZ]
    show s.T.Z.jQ _ ∈ connectedComponent _
    rw [← Scheme.Hom.comp_apply _ s.T.Z.jQ, (Φ.C i).y0_x, Scheme.Hom.comp_apply]
    exact (isPreconnected_range (Φ.C i).π.continuous).subset_connectedComponent ⟨_, rfl⟩ ⟨_, rfl⟩
  obtain ⟨r, hr⟩ := GlobalTheory.CovHt.Link.exists_equiv_over D A N j S κ s Φ
  refine r.injective ?_
  rw [uniq i (hr i) hO', uniq k (hr k) hk]
end GlobalTheory.CovHt.Link.IntPtNorm
