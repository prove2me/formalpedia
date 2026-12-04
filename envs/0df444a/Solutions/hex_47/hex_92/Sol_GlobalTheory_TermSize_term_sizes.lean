-- Prove2me | solution 1 for GlobalTheory.TermSize.term_sizes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T05:28:51.731706+00:00
-- url     : https://prove2.me/submissions/7b058c83-64f5-4640-9e67-1c99a6af49ff

import Mathlib
import Definitions.hex_16.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_BaseFacts
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_82.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ValuationsTorusPointsFramesFamilyTerms
import Definitions.hex_21.hex_63.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFamCoefVal
import Definitions.hex_9d.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ValuationThetaRatioEqBilinear
import Definitions.hex_76.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsBasisOfCoord
import Definitions.hex_06.hex_23.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_TwistBaseChangeOfFinrankSectionsOne
import Definitions.hex_1a.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TWMain
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_33.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TestQuadraticFormEqPsiValuationMul
import Definitions.hex_45.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ValuationsTorusExtensionPoints
import Definitions.hex_ab.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AdaptedBasisFourierTermSizesTorusPoint
import Theorems.hex_15.hex_7f.Thm_GlobalTheory_TermSize_exists_addValuation
import Theorems.hex_c5.hex_56.Thm_GlobalTheory_TermSize_coef_zero_of_famOf
import Theorems.hex_b9.hex_fb.Thm_GlobalTheory_TermSize_vge_of_secScal
import Theorems.hex_ff.hex_61.Thm_GlobalTheory_TermSize_le_v_term
import Theorems.hex_56.hex_f2.Thm_GlobalTheory_TermSize_exists_v_term_le
import Theorems.hex_08.hex_21.Thm_GlobalTheory_TermSize_norm_j_unit
import Theorems.hex_7a.hex_c6.Thm_GlobalTheory_TermSize_v_valF
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_94.hex_70.Thm_GlobalTheory_AbLaw_SecOn_finite
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_7e.hex_48.Thm_GlobalTheory_CharacterSumInverse_main
import Theorems.hex_e4.hex_58.Thm_GlobalTheory_CubeTop_main
import Theorems.hex_b5.hex_71.Thm_GlobalTheory_Descent_finite
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_17.hex_3f.Thm_GlobalTheory_FamFree_IsSecBasis_ne_zero
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_6d.hex_18.Thm_GlobalTheory_IntegralCoord_main
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_IrreducibleGeneralizations_main
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_66.hex_0a.Thm_GlobalTheory_RatioVal_main
import Theorems.hex_17.hex_5c.Thm_GlobalTheory_TwistBC_main
import Theorems.hex_92.hex_2d.Thm_GlobalTheory_UT_CoefVal_HV_congr
import Theorems.hex_ab.hex_26.Thm_GlobalTheory_UT_CoefVal_exists_genV_frm
import Theorems.hex_85.hex_f0.Thm_GlobalTheory_UT_CoefVal_exists_gtV
import Theorems.hex_d8.hex_ea.Thm_GlobalTheory_UT_CoefVal_main
import Theorems.hex_4f.hex_35.Thm_GlobalTheory_UnitBallFree_main
import Theorems.hex_30.hex_ec.Thm_GlobalTheory_ValuedPrincipal_main
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_d4.hex_67.Thm_GlobalTheory_ZH_PsiForm_main
import Theorems.hex_35.hex_3e.Thm_GlobalTheory_ZH_PsiForm_q_eq_val_mul
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_9a.hex_9c.Thm_GlobalTheory_ZH_TorusVal_main
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_b2.hex_b6.Thm_GlobalTheory_realExtBilin_tmul
import Theorems.hex_b9.hex_81.Thm_GlobalTheory_realExt_tmul
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.realExtBilin_tmul
attribute [local simp] GlobalTheory.realExt_tmul
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
noncomputable section
open GlobalTheory GlobalTheory.TermSize
namespace GlobalTheory.TermSize
theorem _root_.solution : GlobalTheory.UT.LL → ∀ (o Ω : Type) [CommRing o] [Field Ω] [Algebra o Ω] [ArithBase o Ω] (S : ThetaSys o Ω) (ρ : S.Real) (p : ℕ) [Fact p.Prime] (y₀ : S.R →+* PadicAlgCl p) (u : ρ.UTest p y₀) (l : u.Lab) (k : ℕ), 4 ≤ k → ∀ (J : Type) [Fintype J] (σ : J → (u.H k).Sec) (cls : J → u.D.toPre.X) (f : J → ∀ α, u.D.toPre.SecB k α), u.Basis l k σ cls f → ∀ s : J → Fam u.D.toPre (PadicAlgCl p) k, (∀ i, FamOf u.D.toPre _ (f i) (s i)) → ∀ (g : GtPtF u.D.toPre (PadicAlgCl p)) (ν : u.D.toPre.X → ℝ) (w : GlobalTheory.UT.Frm u.D.toPre (PadicAlgCl p) k g.b), u.GtN g ν → w.IsGen → ∃ κ : ℝ, 0 < κ ∧ ∀ α, (∀ i, GlobalTheory.UT.coef (s i) g w α ≠ 0 → ∃ m, α = cls i + k • m) ∧ (∀ i, ‖GlobalTheory.UT.coef (s i) g w α‖ ≤ κ * Real.exp (-((l.q α - l.q (cls i)) / k + ν α))) ∧ ∃ i, ‖GlobalTheory.UT.coef (s i) g w α‖ = κ * Real.exp (-((l.q α - l.q (cls i)) / k + ν α)) := by
  intro hLL o Ω _ _ _ _ S ρ p _ y₀ u l k hk J _ σ cls f hB s hs g ν w hν hw
  obtain ⟨-, hcl, hall, -, -, hzero, hbas⟩ := hB
  obtain ⟨ϖ, Q, hϖ, hQ, h1, hq⟩ := GlobalTheory.ZH.PsiForm.q_eq_val_mul o Ω S ρ p y₀ u l
  obtain ⟨⟨I, hI, hG⟩, -⟩ := GlobalTheory.ZH.TorusVal.main hLL o Ω S ρ p y₀ u l
  have hinj : Function.Injective (DVR.TWO.algVF (F := PadicAlgCl p) (V := u.V)) :=
    (algebraMap (FractionRing u.V) (PadicAlgCl p)).injective.comp (IsFractionRing.injective u.V _)
  have : CharZero u.V := (RingHom.charZero_iff hinj).2 inferInstance
  have h0 : (u.j ϖ : PadicAlgCl p) ≠ 0 := fun h => hϖ.ne_zero (hinj (h.trans (map_zero _).symm))
  obtain ⟨v, key⟩ := exists_addValuation h0 h1
  have keq : ∀ x (q : ℚ), v x = q ↔ ‖x‖ = Real.exp (-(q * -Real.log ‖(u.j ϖ : PadicAlgCl p)‖)) := fun x q => by
    rw [le_antisymm_iff, le_antisymm_iff, (key x q).1, (key x q).2, and_comm]
  have hv : DVR.ValOver ϖ (PadicAlgCl p) v := by
    rintro c n ⟨a, rfl⟩
    rw [keq, map_mul, map_zpow₀, norm_mul, norm_zpow]
    show ‖(u.j ϖ : PadicAlgCl p)‖ ^ n * ‖(u.j a : PadicAlgCl p)‖ = _
    rw [norm_j_unit, _root_.mul_one, mul_neg, neg_neg, Rat.cast_intCast, ← Real.log_zpow,
      Real.exp_log (zpow_pos (norm_pos_iff.2 h0) n)]
  have hO : ∀ x, 0 ≤ v x ↔ ‖x‖ ≤ 1 := fun x => by simpa using (key x 0).1
  obtain ⟨lv, hl, -⟩ := UT.CoefVal.exists_gtV (hϖ := hϖ) (hv := hv) g
  obtain ⟨ω, hω⟩ := UT.CoefVal.exists_genV_frm (hϖ := hϖ) (hv := hv) hw
  have hνl : ∀ χ, ν χ = lv χ * -Real.log ‖(u.j ϖ : PadicAlgCl p)‖ := fun χ =>
    neg_injective (Real.exp_injective ((hν I hI χ).symm.trans ((keq _ _).1 (v_valF u hϖ hv hO (hl χ) hI hG))))
  have hexp : ∀ α β : u.D.toPre.X,
      Real.exp (-(((((Q α : ℚ) - Q β) / k + lv α + ω : ℚ) : ℝ) * -Real.log ‖(u.j ϖ : PadicAlgCl p)‖)) =
      Real.exp (-(ω * -Real.log ‖(u.j ϖ : PadicAlgCl p)‖)) * Real.exp (-((l.q α - l.q β) / k + ν α)) := fun α β => by
    rw [← Real.exp_add, hq, hq, hνl]
    congr 1
    push_cast
    ring
  have hsupp : ∀ α i, GlobalTheory.UT.coef (s i) g w α ≠ 0 → ∃ m, α = cls i + k • m := fun α i h => by
    by_contra hn
    exact h (coef_zero_of_famOf (hs i) (hzero i α fun m e => hn ⟨m, e⟩))
  have hle : ∀ α i, ‖GlobalTheory.UT.coef (s i) g w α‖ ≤ Real.exp (-(ω * -Real.log ‖(u.j ϖ : PadicAlgCl p)‖)) *
      Real.exp (-((l.q α - l.q (cls i)) / k + ν α)) := fun α i => by
    by_cases h : GlobalTheory.UT.coef (s i) g w α = 0
    · rw [h, norm_zero]; positivity
    obtain ⟨m, rfl⟩ := hsupp α i h
    rw [← hexp, ← (key _ _).1]
    exact le_v_term hϖ hv hQ (by omega) hw hl hω (vge_of_secScal (hs i _)) m
  refine ⟨_, Real.exp_pos _, fun α => ⟨hsupp α, hle α, ?_⟩⟩
  obtain ⟨i₀, m, rfl⟩ := hall α
  obtain ⟨⟨i, hi⟩, h⟩ := exists_v_term_le hϖ hv hLL u.complete hQ hk hw hl hω (hbas i₀) (fun i => s i)
    (fun i => hs i _) m
  refine ⟨i, le_antisymm (hle _ i) ?_⟩
  rw [hi, ← hexp, ← (key _ _).2]
  exact h
end GlobalTheory.TermSize
