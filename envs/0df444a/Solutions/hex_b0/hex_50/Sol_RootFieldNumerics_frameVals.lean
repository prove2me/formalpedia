-- Prove2me | solution 1 for RootFieldNumerics.frameVals
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T18:09:12.258486+00:00
-- url     : https://prove2.me/submissions/a5d87b88-97fb-48dd-a46e-4aa1c1c22dbf

import Definitions.hex_f9.hex_6d.Def_Development_WeilBound_CoreStatements_FlagImmersions_Transport
import Definitions.hex_ec.hex_52.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatLie
import Definitions.hex_61.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PairSumFrameAtPoint
import Definitions.hex_8b.hex_36.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CuspVolumeLimit
import Definitions.hex_7c.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_InteriorPointPolarisedStatement
import Definitions.hex_b6.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GramMatrixChangeFrameStatement
import Definitions.hex_99.hex_22.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_InteriorPointLatticeDataStatement
import Definitions.hex_3e.hex_49.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FibreLatticeLinearEquivStatement
import Definitions.hex_06.hex_78.Def_Development_WeilBound_CoreStatements_FlagImmersions_ExistsModelOfEq
import Theorems.hex_90.hex_a3.Thm_RootFieldNumerics_FV_exists_gram
import Theorems.hex_56.hex_47.Thm_RootFieldNumerics_FV_linInd_of_posDef
import Theorems.hex_6f.hex_e1.Thm_RootFieldNumerics_FV_finrank_eig_eq
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_03.hex_70.Thm_GlobalTheory_Cartier_IsDivOfForm_smul
import Theorems.hex_19.hex_2c.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_MuPsh_hodgeInnerProduct_of_fibreLatticeVector
import Theorems.hex_fc.hex_cf.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_PhMuFree_val_eig
import Theorems.hex_53.hex_a4.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_SheetPot_eig_of_isDiff
import Theorems.hex_92.hex_8d.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_Extends_smul
import Theorems.hex_ae.hex_eb.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_ValAt_isTanAt
import Theorems.hex_84.hex_93.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_ValAt_smul
import Theorems.hex_2b.hex_07.Thm_GlobalTheory_Ex_OneGen_ThG_smul
import Theorems.hex_9b.hex_ec.Thm_GlobalTheory_FamGerm_Pt1_Transl_smul
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_FiniteCoh_pi
import Theorems.hex_63.hex_3f.Thm_GlobalTheory_FormalPoint_IsPointOf_smul
import Theorems.hex_50.hex_2a.Thm_GlobalTheory_Forms_IsBalanced_smul_smul
import Theorems.hex_07.hex_92.Thm_GlobalTheory_GeomPointSections_PullRel_smul
import Theorems.hex_f4.hex_e0.Thm_GlobalTheory_HasTriangularWeight_smul
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_bd.hex_01.Thm_GlobalTheory_IsSaturatedSubmodule_eq_of_le_of_finrank_eq
import Theorems.hex_52.hex_3f.Thm_GlobalTheory_IsSiegel_smul
import Theorems.hex_4e.hex_b3.Thm_GlobalTheory_PowerPullback_backward
import Theorems.hex_8a.hex_f1.Thm_GlobalTheory_SegreCoord_Loc_smul
import Theorems.hex_76.hex_d9.Thm_GlobalTheory_ShFam_FinalTheorems_gen
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_0c.hex_2a.Thm_GlobalTheory_T_fibre_lattice_linear_equiv
import Theorems.hex_c3.hex_16.Thm_GlobalTheory_T_gram_matrix_change_frame
import Theorems.hex_8a.hex_17.Thm_GlobalTheory_T_hodge_cpt_interior_generic
import Theorems.hex_0b.hex_57.Thm_GlobalTheory_T_interior_point_lattice_data
import Theorems.hex_2e.hex_30.Thm_GlobalTheory_T_interior_point_polarised
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_1b.hex_25.Thm_GlobalTheory_UT_CoefVal_HV_smul
import Theorems.hex_fc.hex_db.Thm_GlobalTheory_UnivBasisMove_Rel_smul
import Theorems.hex_a3.hex_17.Thm_GlobalTheory_ZH_FibTorus_gen
import Theorems.hex_a9.hex_26.Thm_GlobalTheory_ZH_SecValue_ValM_smul
import Theorems.hex_01.hex_51.Thm_GlobalTheory_ZH_TorsionValue_mem_ker
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_16.hex_58.Thm_GlobalTheory_ZJ_CubeGen_range_subset_iff
import Theorems.hex_f8.hex_0e.Thm_GlobalTheory_ZJ_TestNorm_IsLift_gen
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_da.hex_97.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_smul
import Theorems.hex_86.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_smul
import Theorems.hex_7f.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_DVR_tie
import Theorems.hex_c5.hex_28.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_GenOf_gen
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_57.hex_6b.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_gram
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open scoped ComplexOrder
set_option backward.isDefEq.respectTransparency false
noncomputable section
open RootFieldNumerics
namespace RootFieldNumerics
theorem _root_.solution : FrameVals := by
  intro hG E _ _ _ H D l Xo c Y Ω _ K _ J _ y 𝔐 z s b h1 hz hb
  obtain ⟨hbs, Γ₀, hΓ₀, hp₀⟩ := FV.exists_gram 𝔐 hz s hb
  refine ⟨fun i => hΓ₀.elim fun v hv => ⟨_, hv.1 i⟩, ?_⟩
  intro g Λ _ _ R σ x v hσ hv hf
  have hgram : 𝔐.M.GramAt 𝔐.t.PP.L z b ((Real.pi : ℂ) • R.gram x) :=
    ⟨v, hv, fun p q => MuPsh.hodgeInnerProduct_of_fibreLatticeVector hf (fun a => (hv a).isTanAt) p q⟩
  obtain ⟨-, -, hc0, -⟩ := GlobalTheory.T.hodge_cpt_interior_generic E H D l Xo c _ _ Y ∅ Ω K J y 𝔐 NumberField.RingOfIntegers.coe_injective
  have := hc0
  have e := GlobalTheory.T.gram_matrix_change_frame E H D l Xo c Y ∅ Ω K J y 𝔐 z _ b _ _ (GlobalTheory.T.interior_point_polarised E H D l Xo c Y ∅ Ω K J y 𝔐 z hz) hgram hΓ₀
  have hpos : (R.gram x).PosDef := by
    have h2 : R.gram x = ((Real.pi⁻¹ : ℝ) : ℂ) • Γ₀ := by
      rw [← e, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ Real.pi_ne_zero, Complex.ofReal_one, one_smul]
    rw [h2]
    exact hp₀.smul (Complex.zero_lt_real.2 (inv_pos.2 Real.pi_pos))
  have hli := FV.linInd_of_posDef R x hpos
  have hmem : ∀ i, x i ∈ eigSp R.B (σ s) := fun i => by
    refine (Submodule.mem_iInf _).2 fun a => ?_
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
    obtain ⟨A, _, φ, u, χ, hpb, hAH, hact, -, -, h3⟩ := hf
    obtain ⟨v₁, e₁, d₁⟩ := h3 i
    obtain ⟨h1, w, hw, hr⟩ := hσ s a
    haveI := 𝔐.t.act.hom a
    have hsc := PhMuFree.val_eig 𝔐 𝔐.tie.gen h1 s a w hw (hbs i) (hv i)
    exact SheetPot.eig_of_isDiff hpb u (𝔐.t.act.act a) (R.B a) (fun p => hact a p) (hv i).isTanAt
      (c := σ s a) (by rw [← hr]; exact hsc) e₁ d₁
  obtain ⟨g', Λ', _, _, R', x', hf', -, hrk⟩ := GlobalTheory.T.interior_point_lattice_data hG.2.2.2.2.1 E H D l Xo c Y ∅ Ω K J y 𝔐 z h1 hz hG _ v
    fun i => (hv i).isTanAt
  obtain ⟨φ, -, -, hφ, -⟩ := GlobalTheory.T.fibre_lattice_linear_equiv E H 𝔐.X 𝔐.t z g g' Λ Λ' R R' _ x x' v hf hf'
  refine ⟨hli, ?_, hgram, hpos⟩
  refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 (Set.range_subset_iff.2 hmem)) ?_
  rw [finrank_span_eq_card hli, Fintype.card_fin, FV.finrank_eig_eq R.B R'.B φ hφ, hrk σ hσ s]
end RootFieldNumerics
