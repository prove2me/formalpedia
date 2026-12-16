-- Prove2me | solution 1 for GlobalTheory.FinPl.PtInv.inv_int_of_pt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T03:41:10.581317+00:00
-- url     : https://prove2.me/submissions/f419bc0b-25e7-41c9-921c-c184360a2f5e

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_4b.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_InvDiagTorusIntegralBesselJacobiUnramified
import Definitions.hex_e6.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_JacobiToBesselFlatMapSupportProof
import Definitions.hex_f3.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergCombinationDisjointPlacesCommuteVacua
import Definitions.hex_bb.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HomLatticeCompletionSelfAnnihilatorAtPlacesStatement
import Definitions.hex_4b.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemHomLatticeCompletionIffSupportedMapsStatement
import Definitions.hex_f2.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntegralOfAddCharTrivialOnHomLatticeLineStatement
import Definitions.hex_8d.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsTameFinitePlaceHermitianAllStatement
import Definitions.hex_bd.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GoodPlacePointConditionTorusInverseDiagIntegral
import Theorems.hex_96.hex_0f.Thm_GlobalTheory_FinPl_PtInv_pairS_jX_single
import Theorems.hex_04.hex_79.Thm_GlobalTheory_FinPl_PtInv_pairS_add_left
import Theorems.hex_ba.hex_64.Thm_GlobalTheory_FinPl_PtInv_symplO_off
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_1c.hex_d0.Thm_Formalism_FourierDecayAlt_P_A6x6_inv_mem
import Theorems.hex_d2.hex_bc.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_inv_mem
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b6.hex_46.Thm_Formalism_FourierDecayAlt_P_LieListProducts_hsum
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_55.hex_70.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_add
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_08.hex_cd.Thm_Formalism_L2_Th1_A_IsDer_map_add
import Theorems.hex_bc.hex_a9.Thm_Formalism_L2_Th1_A_Plus_map_inv
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_05.hex_db.Thm_GlobalTheory_AbLaw_SecOnR_smul_def
import Theorems.hex_c6.hex_55.Thm_GlobalTheory_FinPlLoc_smul_latV
import Theorems.hex_3e.hex_7b.Thm_GlobalTheory_FinPl_InvStep_diag_inv
import Theorems.hex_45.hex_3c.Thm_GlobalTheory_FinPl_InvStep_levi_sub_one_mem
import Theorems.hex_d9.hex_07.Thm_GlobalTheory_FinPl_InvStep_symplO_extX_extY
import Theorems.hex_18.hex_5f.Thm_GlobalTheory_FinPl_LatMem_latO_mxAt
import Theorems.hex_e2.hex_8f.Thm_GlobalTheory_FinPl_SuppShift_colMul_mul
import Theorems.hex_d5.hex_24.Thm_GlobalTheory_FinPl_SuppShift_eps_idAt
import Theorems.hex_3a.hex_41.Thm_GlobalTheory_FinPl_SuppShift_eps_int
import Theorems.hex_ad.hex_61.Thm_GlobalTheory_FinPl_SuppShift_eps_mul
import Theorems.hex_df.hex_51.Thm_GlobalTheory_FinPl_SuppShift_smul_latV
import Theorems.hex_7b.hex_6b.Thm_GlobalTheory_GalTheta_IsTr_single
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_d8.hex_5a.Thm_GlobalTheory_LiftsToSymplectic_levi
import Theorems.hex_82.hex_00.Thm_GlobalTheory_MixModel_HypDec_levi_jX
import Theorems.hex_35.hex_60.Thm_GlobalTheory_MixPer_mem_UX
import Theorems.hex_e3.hex_72.Thm_GlobalTheory_SelfDualAt_symplO_smul_swap
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_d3.hex_f4.Thm_GlobalTheory_SuppIdele_eps_int
import Theorems.hex_54.hex_e8.Thm_GlobalTheory_T_homLatticeCompletion_self_annihilator_atPlaces
import Theorems.hex_25.hex_96.Thm_GlobalTheory_T_integral_of_addChar_trivial_on_homLattice_line
import Theorems.hex_a8.hex_82.Thm_GlobalTheory_T_isTameFinitePlaceHermitian_all
import Theorems.hex_80.hex_f8.Thm_GlobalTheory_T_mem_homLatticeCompletion_iff_supported_maps
import Theorems.hex_7b.hex_f1.Thm_GlobalTheory_UniformLift_map_zero_eq_one
import Theorems.hex_1f.hex_d7.Thm_P2M_Formalism_FourierDecayAlt_P_Qx5_single_mulVec__ad7365b648dd
import Theorems.hex_57.hex_23.Thm_P2M_GlobalTheory_FinPl_SuppShift_single_mulVec__a6fbc3af6d5f
import Theorems.hex_19.hex_32.Thm_PI_PolynomialProperness_GN_inv_mem
import Theorems.hex_88.hex_25.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_hc1
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows GlobalTheory.Asc
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (Lat idAt idOff intAt grpAt grpOff MxAt latV latA InK MonoAt OrthAt PrimAt ColsAt)
open scoped nonZeroDivisors ContDiff
open GlobalTheory.AscFin
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.PtInv
variable {D : D7}
set_option maxHeartbeats 1600000
namespace GlobalTheory.FinPl.PtInv
theorem _root_.solution : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ), IsStdChar D ψ (-1) → ∀ (V V₀ W W₀ : HSp D) (ρ : ℕ) (dV : HypDec V V₀ ρ) (dW : HypDec W W₀ ρ) (p : Pieces V₀ W W₀ ρ ρ) (LV : Lat V) (LV₀ : Lat V₀) (LW : Lat W) (LW₀ : Lat W₀) (v : GlobalTheory.FinPl.Pl D), GoodAt dV dW (xZero dW) ψ LV LV₀ LW LW₀ v → StdAt dV dW p LV LW v → ∀ t : GL (Fin ρ) (AE D), (∀ i j, i ≠ j → t.1 i j = 0) → dW.levi t ∈ grpAt W (· = v) → (∃ u : UX D ρ, ∃ a ∈ p.A₁, GlobalTheory.AscFin.MxOff (· = v) (mt W (dW.levi t)⁻¹ ⬝ (xZero dW ⬝ u.1.1) - xZero dW - a)) → ∀ i, (t⁻¹).1 i i - 1 ∈ intAt D (· = v) := by
  intro D ψ hψ V V₀ W W₀ ρ dV dW p LV LV₀ LW LW₀ v hG hS t htd ht hpt i
  obtain ⟨-, h2, -⟩ := InvStep.diag_inv t htd
  have hc1 : (t⁻¹).1 i i - 1 ∈ idAt D (· = v) := by
    have := InvStep.levi_sub_one_mem dW (P := (· = v)) (t := t⁻¹) (by rw [map_inv]; exact inv_mem ht) i i
    rwa [one_apply_eq] at this
  obtain ⟨u, a, ha, hoff⟩ := hpt
  obtain ⟨b₀, hab, hb₀⟩ := hS.a' a ha
  have hlev : mt W (dW.levi t)⁻¹ ⬝ (xZero dW ⬝ u.1.1) = dW.jX ⬝ ((t⁻¹).1 ⬝ u.1.1) := by
    rw [← map_inv dW.levi t, ← Matrix.mul_assoc, xZero, HypDec.levi_jX, Matrix.mul_assoc]
  have hu1 : u.1.1 i i = 1 := ((mem_UX.1 u.2) i i).2
  have hdiag : ((t⁻¹).1 ⬝ u.1.1) i i = (t⁻¹).1 i i := by
    conv_lhs => rw [h2]
    rw [diagonal_mul, hu1, mul_one]
  have hsum : dW.jX ⬝ ((t⁻¹).1 ⬝ u.1.1) = (mt W (dW.levi t)⁻¹ ⬝ (xZero dW ⬝ u.1.1) - xZero dW - a) + (a - b₀) + b₀ + dW.jX ⬝ (1 : Mx D ρ ρ) := by
    rw [hlev, Matrix.mul_one, xZero]
    abel
  refine GlobalTheory.T.integral_of_addChar_trivial_on_homLattice_line D ψ hψ V V₀ W W₀ ρ dV dW LV LV₀ LW LW₀ v (GlobalTheory.T.isTameFinitePlaceHermitian_all D v) hG.sdV hG.sdW hG.monoV hG.monoW
    hG.cols i _ hc1 ?_
  intro b hb hY
  have hYm : MxAt (· = v) (dV.extY W (dW.jY ⬝ Matrix.single i i b)) := LatMem.latO_mxAt hY
  have hτ : ∀ M : Mx D W.rank ρ, ψ (symplO V W (dV.extX W M) (dV.extY W (dW.jY ⬝ Matrix.single i i b))) =
      ψ (Algebra.trace (AF D.host.F) (AE D) (incA D D.host.xi0 * pairS W M (dW.jY ⬝ Matrix.single i i b))) := fun M => by
    rw [InvStep.symplO_extX_extY]
  have e : cA D b * (t⁻¹).1 i i = pairS W (mt W (dW.levi t)⁻¹ ⬝ (xZero dW ⬝ u.1.1) - xZero dW - a) (dW.jY ⬝ Matrix.single i i b) + pairS W (a - b₀) (dW.jY ⬝ Matrix.single i i b) + pairS W b₀ (dW.jY ⬝ Matrix.single i i b) +
      pairS W (dW.jX ⬝ (Matrix.single i i 1 : Mx D ρ ρ)) (dW.jY ⬝ Matrix.single i i b) := by
    calc cA D b * (t⁻¹).1 i i = pairS W (dW.jX ⬝ ((t⁻¹).1 ⬝ u.1.1)) (dW.jY ⬝ Matrix.single i i b) := by rw [pairS_jX_single, hdiag]
      _ = pairS W (mt W (dW.levi t)⁻¹ ⬝ (xZero dW ⬝ u.1.1) - xZero dW - a) (dW.jY ⬝ Matrix.single i i b) + pairS W (a - b₀) (dW.jY ⬝ Matrix.single i i b) + pairS W b₀ (dW.jY ⬝ Matrix.single i i b) + pairS W (dW.jX ⬝ (1 : Mx D ρ ρ)) (dW.jY ⬝ Matrix.single i i b) := by
        rw [hsum, pairS_add_left, pairS_add_left, pairS_add_left]
      _ = _ := by
        rw [pairS_jX_single dW (1 : Mx D ρ ρ), pairS_jX_single dW ((Matrix.single i i 1 : Mx D ρ ρ)), Matrix.one_apply_eq, Matrix.single_apply_same]
  have k1 : ψ (Algebra.trace (AF D.host.F) (AE D) (incA D D.host.xi0 * pairS W (mt W (dW.levi t)⁻¹ ⬝ (xZero dW ⬝ u.1.1) - xZero dW - a) (dW.jY ⬝ Matrix.single i i b))) = 1 := by
    rw [← hτ, symplO_off dV hoff _ hYm, AddChar.map_zero_eq_one]
  have k2 : ψ (Algebra.trace (AF D.host.F) (AE D) (incA D D.host.xi0 * pairS W (a - b₀) (dW.jY ⬝ Matrix.single i i b))) = 1 := by
    rw [← hτ, symplO_off dV hab _ hYm, AddChar.map_zero_eq_one]
  have k3 : ψ (Algebra.trace (AF D.host.F) (AE D) (incA D D.host.xi0 * pairS W b₀ (dW.jY ⬝ Matrix.single i i b))) = 1 := by
    rw [← hτ]
    exact (GlobalTheory.T.homLatticeCompletion_self_annihilator_atPlaces D ψ hψ V W LV LW hG.sdV hG.sdW (· = v) _ (LatMem.latO_mxAt hb₀)).1 hb₀ _ hY
  have hlat : SelfDualAt.cP (· = v) • dV.extX W (dW.jX ⬝ (Matrix.single i i 1 : Mx D ρ ρ)) ∈
      latO V W (LV : Set _) (LW : Set _) (· = v) := by
    refine (GlobalTheory.T.mem_homLatticeCompletion_iff_supported_maps D V W LV LW hG.sdV hG.sdW (· = v) _).2 ⟨fun k l => ?_, fun y hy => ?_⟩
    · rw [Matrix.smul_apply, Algebra.smul_def]
      exact Ideal.mul_mem_right _ _ (SuppShift.eps_idAt v)
    · have e0 : SelfDualAt.cP (· = v) • dV.extX W (dW.jX ⬝ (Matrix.single i i 1 : Mx D ρ ρ)) =
          SuppShift.eps v • dV.extX W (dW.jX ⬝ (Matrix.single i i 1 : Mx D ρ ρ)) := by
        ext k l
        rw [Matrix.smul_apply, Algebra.smul_def]
        rfl
      have ha' : SuppShift.eps v * (dV.pX *ᵥ y) i ∈ idAt D (· = v) := Ideal.mul_mem_right _ _ (SuppShift.eps_idAt v)
      have hV' : colMul dV.jX i (SuppShift.eps v * (dV.pX *ᵥ y) i) ∈ latV V LV (· = v) := by
        rw [SuppShift.colMul_mul]
        exact SuppShift.smul_latV (SuppShift.eps_int v) (((hG.monoV y).1 hy).1 i)
      have hA := (hG.cols i _ ha').1 hV'
      change (SelfDualAt.cP (· = v) • dV.extX W (dW.jX ⬝ (Matrix.single i i 1 : Mx D ρ ρ))) *ᵥ y ∈ _
      rw [e0, Matrix.smul_mulVec, HypDec.extX_apply, ← Matrix.mulVec_mulVec, SuppShift.single_mulVec', one_mul,
        ← SuppShift.colMul_mul]
      exact hA
  have k4 : ψ (Algebra.trace (AF D.host.F) (AE D) (incA D D.host.xi0 * pairS W (dW.jX ⬝ (Matrix.single i i 1 : Mx D ρ ρ)) (dW.jY ⬝ Matrix.single i i b))) = 1 := by
    have hfix : SelfDualAt.cP (· = v) • dV.extY W (dW.jY ⬝ Matrix.single i i b) = dV.extY W (dW.jY ⬝ Matrix.single i i b) := by
      ext k l
      rw [Matrix.smul_apply, Algebra.smul_def]
      exact SuppShift.eps_mul (hYm k l)
    rw [← hτ, ← hfix, SelfDualAt.symplO_smul_swap]
    exact (GlobalTheory.T.homLatticeCompletion_self_annihilator_atPlaces D ψ hψ V W LV LW hG.sdV hG.sdW (· = v) _ (LatMem.latO_mxAt hlat)).1 hlat _ hY
  have hadd : ∀ x y : AE D, ψ (Algebra.trace (AF D.host.F) (AE D) (incA D D.host.xi0 * (x + y))) =
      ψ (Algebra.trace (AF D.host.F) (AE D) (incA D D.host.xi0 * x)) *
        ψ (Algebra.trace (AF D.host.F) (AE D) (incA D D.host.xi0 * y)) := fun x y => by
    rw [mul_add, map_add, AddChar.map_add_eq_mul]
  rw [hτ, pairS_jX_single, Matrix.single_apply_same, e, hadd, hadd, hadd, k1, k2, k3, k4, one_mul, one_mul, one_mul]
end GlobalTheory.FinPl.PtInv
