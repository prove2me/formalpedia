-- Prove2me | solution 1 for GlobalTheory.VacuumChar.real_char
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T16:20:25.191185+00:00
-- url     : https://prove2.me/submissions/0c579630-0b87-4b77-9690-1c8c38e8c02e

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_0e.hex_95.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ApplyAddInfRat
import Definitions.hex_6c.hex_34.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MapFinNeg
import Definitions.hex_73.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsSelfDualCLatFrame
import Definitions.hex_b4.hex_02.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SqNormIntegralFundamentalDomainEqL2NormSq
import Definitions.hex_ae.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealIdemMulOfReal
import Definitions.hex_af.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SelfDualLatticePairingDual
import Definitions.hex_75.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_AddNsmulResidueAssoc
import Definitions.hex_4d.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsNormaliseMeanSquareOfCocompact
import Definitions.hex_40.hex_28.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_DifferentiableOfChar
import Definitions.hex_5a.hex_49.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EventuallyFinEqOne
import Definitions.hex_08.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryActionAtRealPlace
import Definitions.hex_ff.hex_80.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryRealPointsStructureRealPlaces
import Definitions.hex_ee.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOnAtTau
import Definitions.hex_fe.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompletedHomLatticeFinitelyGeneratedStatement
import Definitions.hex_c8.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompletedHomLatticeMultipleMemOpenLevelStatement
import Definitions.hex_d0.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSpanHeisenbergTranslatesOfVacuumStatement
import Definitions.hex_53.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasisAdaptedToCartanInvolutionStatement
import Definitions.hex_49.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryPQContinuousCharacterEqDetPowProdStatement
import Definitions.hex_37.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaximalCompactActsOnRealVacuaByDetPowers
import Theorems.hex_8c.hex_51.Thm_GlobalTheory_VacuumChar_inK_one
import Theorems.hex_ef.hex_38.Thm_GlobalTheory_VacuumChar_compAt_mt_mul
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_b7.hex_80.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_mono
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_a7.hex_c5.Thm_Formalism_MainNotions_WeightAlgebra_DomAt_mono
import Theorems.hex_f9.hex_da.Thm_Formalism_MainNotions_WeightFamilies_PointsLemma_mono
import Theorems.hex_31.hex_bc.Thm_Formalism_MainNotions_WeightFamilies_QBoundFamilyGivenPolynomials_mono
import Theorems.hex_37.hex_96.Thm_GlobalTheory_FockCompare_RealAction_infMat_mem_UH
import Theorems.hex_21.hex_0d.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ShiftMapsUpDown_IsVacuum_mono
import Theorems.hex_c8.hex_d3.Thm_GlobalTheory_PointAtPlaceHom_atTau_mul
import Theorems.hex_2a.hex_af.Thm_GlobalTheory_PointAtPlaceHom_atTau_spec
import Theorems.hex_5c.hex_3e.Thm_GlobalTheory_PointAtPlaceHom_continuousOn_atTau
import Theorems.hex_16.hex_23.Thm_GlobalTheory_PointAtPlace_eq_one_of_mem
import Theorems.hex_1d.hex_20.Thm_GlobalTheory_QNorm_admitted_mono
import Theorems.hex_c8.hex_7c.Thm_GlobalTheory_SmoothForms_RealPts_glue
import Theorems.hex_21.hex_74.Thm_GlobalTheory_T_unitaryPQ_continuous_character_eq_det_pow_prod
import Theorems.hex_17.hex_ff.Thm_GlobalTheory_WeilVacMove_compAt_mt_inv_mul
import Theorems.hex_09.hex_08.Thm_P2M_GlobalTheory_T_exists_basis_adapted_to_cartan_involution__436ae184c2f0
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.VacuumChar
variable {D : D7}
namespace GlobalTheory.VacuumChar
theorem _root_.solution {θ : InfFam D} (hθ : IsInfFam θ) (V : HSp D) (s : D.what₂.Tau → Matrix (Fin V.rank) (Fin V.rank) ℂ)
    (hs : ∀ τ, IsCartanInv (gramAt D V τ) (s τ)) (c : GA D V → ℂ)
    (hm : ∀ g g', InK θ V s g → InK θ V s g' → c (g * g') = c g * c g') (hn : ∀ g, InK θ V s g → ‖c g‖ = 1)
    (hc : ContinuousOn c {g | InK θ V s g}) :
    ∃ x y : D.what₂.Tau → ℤ, ∀ g, InK θ V s g → c g = ∏ τ,
      ((1 / 2 : ℂ) • (1 + s τ) * compAt θ τ (mt V g) + (1 / 2 : ℂ) • (1 - s τ)).det ^ x τ *
        ((1 / 2 : ℂ) • (1 - s τ) * compAt θ τ (mt V g) + (1 / 2 : ℂ) • (1 + s τ)).det ^ y τ := by
  classical
  have hat : ∀ τ k, kᴴ * gramAt D V τ * k = gramAt D V τ → atTau θ V τ k ∈ GinfC V ∧
      compAt θ τ (mt V (atTau θ V τ k)) = k ∧ ∀ τ', τ' ≠ τ → compAt θ τ' (mt V (atTau θ V τ k)) = 1 :=
    fun τ k hk => GlobalTheory.PointAtPlaceHom.atTau_spec hθ V τ hk
  have hK : ∀ τ k, kᴴ * gramAt D V τ * k = gramAt D V τ → s τ * k = k * s τ → InK θ V s (atTau θ V τ k) := by
    intro τ k h1 h2
    refine ⟨(hat τ k h1).1, fun τ' => ?_⟩
    by_cases e : τ' = τ
    · rw [e, (hat τ k h1).2.1, h2]
    · rw [(hat τ k h1).2.2 τ' e, Matrix.mul_one, Matrix.one_mul]
  have key : ∀ τ, ∃ x y : ℤ, ∀ k : Matrix (Fin V.rank) (Fin V.rank) ℂ, kᴴ * gramAt D V τ * k = gramAt D V τ →
      s τ * k = k * s τ → c (atTau θ V τ k) = ((1 / 2 : ℂ) • (1 + s τ) * k + (1 / 2 : ℂ) • (1 - s τ)).det ^ x *
        ((1 / 2 : ℂ) • (1 - s τ) * k + (1 / 2 : ℂ) • (1 + s τ)).det ^ y := by
    intro τ
    obtain ⟨p, q, B, B', b1, b2, b3, b4⟩ := GlobalTheory.T.exists_basis_adapted_to_cartan_involution' _ _ _ (hs τ).1 (hs τ).2.1 (hs τ).2.2
    refine GlobalTheory.T.unitaryPQ_continuous_character_eq_det_pow_prod _ p q _ _ B B' b1 b2 b3 b4 (fun k => c (atTau θ V τ k)) (fun k k' h1 h2 h3 h4 => ?_)
      (fun k h1 h2 => hn _ (hK τ k h1 h2)) ?_
    · rw [← hm _ _ (hK τ k h1 h2) (hK τ k' h3 h4)]
      exact congrArg c (GlobalTheory.PointAtPlaceHom.atTau_mul hθ V τ h1 h3)
    · exact hc.comp ((GlobalTheory.PointAtPlaceHom.continuousOn_atTau hθ V τ).mono fun k hk => hk.1)
        fun k hk => hK τ k hk.1 hk.2
  choose x y hxy using key
  refine ⟨x, y, fun g hg => ?_⟩
  have c1 : c 1 = 1 := by
    have e := hm 1 1 (inK_one θ V s) (inK_one θ V s)
    rw [mul_one] at e
    have e0 : c 1 ≠ 0 := by rw [← norm_ne_zero_iff, hn 1 (inK_one θ V s)]; exact one_ne_zero
    exact (mul_eq_left₀ e0).1 e.symm
  have ind : ∀ A : Finset D.what₂.Tau, ∀ g, InK θ V s g → (∀ τ, τ ∉ A → compAt θ τ (mt V g) = 1) →
      c g = ∏ τ ∈ A, c (atTau θ V τ (compAt θ τ (mt V g))) := by
    intro A
    induction A using Finset.induction_on with
    | empty =>
      intro g hg h1
      have : g = 1 := GlobalTheory.PointAtPlace.eq_one_of_mem V g
        ((GlobalTheory.SmoothForms.RealPts.glue θ hθ V).1 g fun τ => h1 τ (Finset.notMem_empty τ)) hg.1
      rw [this, c1, Finset.prod_empty]
    | insert τ A hτ ih =>
      intro g hg h1
      have hu : (compAt θ τ (mt V g))ᴴ * gramAt D V τ * compAt θ τ (mt V g) = gramAt D V τ :=
        GlobalTheory.FockCompare.RealAction.infMat_mem_UH hθ V g τ
      obtain ⟨a1, a2, a3⟩ := hat τ _ hu
      have aK := hK τ _ hu (hg.2 τ)
      rw [Finset.prod_insert hτ]
      generalize atTau θ V τ (compAt θ τ (mt V g)) = a at a1 a2 a3 aK ⊢
      have e1 : compAt θ τ (mt V (a⁻¹ * g)) = 1 := by
        rw [compAt_mt_mul, ← a2, GlobalTheory.WeilVacMove.compAt_mt_inv_mul]
      have e2 : ∀ τ', τ' ≠ τ → compAt θ τ' (mt V (a⁻¹ * g)) = compAt θ τ' (mt V g) := fun τ' h => by
        rw [← Matrix.one_mul (compAt θ τ' (mt V (a⁻¹ * g))), ← a3 τ' h, ← compAt_mt_mul, mul_inv_cancel_left]
      have gK : InK θ V s (a⁻¹ * g) := ⟨mul_mem (inv_mem a1) hg.1, fun τ' => by
        by_cases e : τ' = τ
        · rw [e, e1, Matrix.mul_one, Matrix.one_mul]
        · rw [e2 τ' e, hg.2]⟩
      have e3 := ih _ gK fun τ' h => by
        by_cases e : τ' = τ
        · rw [e, e1]
        · rw [e2 τ' e]
          exact h1 τ' fun h' => (Finset.mem_insert.1 h').elim e h
      rw [← mul_inv_cancel_left a g, hm _ _ aK gK, e3, mul_inv_cancel_left]
      congr 1
      exact Finset.prod_congr rfl fun τ' h => by rw [e2 τ' fun e => hτ (e ▸ h)]
  rw [ind Finset.univ g hg fun τ h => (h (Finset.mem_univ τ)).elim]
  exact Finset.prod_congr rfl fun τ _ => hxy τ _ (GlobalTheory.FockCompare.RealAction.infMat_mem_UH hθ V g τ) (hg.2 τ)
end GlobalTheory.VacuumChar
