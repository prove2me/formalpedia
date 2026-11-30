-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Top.slX_lower_of_stokesAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:53:44.800969+00:00
-- url     : https://prove2.me/submissions/c2b08e8a-71c9-4812-a13a-99c995526e7a

import Mathlib
import Definitions.hex_f7.hex_e3.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HasBaseDegreeSettingStrict
import Definitions.hex_3e.hex_28.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_RefLinked
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_2a.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_TestPolynomialShiftTotalStatement
import Definitions.hex_61.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PZhangLowerX
import Definitions.hex_f5.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_SlopeLowerBaseSettings
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_10.hex_3c.Thm_GlobalTheory_CompanionTheory_Ar_PB_Inputs_height
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_7e.hex_08.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_degC_pos_of_isArithVar_one_d04e5db81e25
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.LowerBoundFree
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top
namespace GlobalTheory.CompanionTheory.Ar.Top
theorem _root_.solution (hZ : ZhangLowerX.Statement) {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ]
    [DecidableEq Ψ] {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [Algebra ℚ Ω]
    {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)] [∀ τ, Module Ω (E τ)] {D : ComponentData II Ψ K ι Ω E}
    {O Lt : Type} [CommRing O] [AddCommGroup Lt] [Module O Lt] (X : ComponentSetting D O Lt) (Ch Cu : ℝ)
    (hII : IsIntersectionSystem II) (hpos : CuspBundlePos X) (hconj : MUConjInvariant X)
    (hint : HtInterior Ch X) (hbd : HtBoundary Ch X) (hmean : CuspMean Cu X) (hdeg : 0 < degMu X.H)
    (hN : 3 * D.j' + 1 ≤ D.N) (B : ℕ) (hB1 : 4 * D.f + 2 ≤ B) (hB2 : 4 * D.f * D.N ^ 2 ≤ B)
    (hS : StokesAt X B) :
    -((Ch + Cu / 2) * D.f * D.j' * X.La B) ≤ slX X B := by
  set a : ℝ := -(Ch * D.f * D.j' * X.La B) with ha
  have hyp : StokesLimit.Hyp X B a := by
    intro p q hp hpq
    have hq0 : 0 < q := by omega
    have hq : (0 : ℝ) < q := Nat.cast_pos.2 hq0
    obtain ⟨t₁, ht₁, hpos'⟩ := hpos B p q hB1 hp hpq
    obtain ⟨t₂, ht₂, hconj'⟩ := hconj B p q hB1 hp hpq
    obtain ⟨t₃, ht₃, hint'⟩ := hint B p q hB2 hp hpq
    obtain ⟨t₄, ht₄, hbd'⟩ := hbd B p q hB2 hp hpq
    refine ⟨min (min t₁ t₂) (min t₃ t₄), lt_min (lt_min ht₁ ht₂) (lt_min ht₃ ht₄), fun t' ht0 ht1 => ?_⟩
    have h1 : t' ≤ t₁ := ht1.trans ((min_le_left _ _).trans (min_le_left _ _))
    have h2 : t' ≤ t₂ := ht1.trans ((min_le_left _ _).trans (min_le_right _ _))
    have h3 : t' ≤ t₃ := ht1.trans ((min_le_right _ _).trans (min_le_left _ _))
    have h4 : t' ≤ t₄ := ht1.trans ((min_le_right _ _).trans (min_le_right _ _))
    obtain ⟨hsemi, hnef, -⟩ := hpos' t' ht0 h1
    have hz := hZ K ι (mCoordIdeal D.y) (mCoordIdeal D.y) D.n (X.MUq B p q t')
      ((q : ℝ) * (a - (p : ℝ) / q * D.KA)) II hII D.arith le_rfl hsemi hnef
      (hconj' t' ht0 h2) (fun W hW hXW => by
        have hh : a - (p : ℝ) / q * D.KA ≤ htMUc X.H X.S' B p q t' W := by
          by_cases hoff : OffBoundary D.Bd W
          · exact hint' t' ht0 h3 W hW hXW hoff
          · exact hbd' t' ht0 h4 W hW hXW hoff
        have hd : (0 : ℝ) < degC W := Nat.cast_pos.2 (degC_pos_of_isArithVar_one hW)
        have e : GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.HeightsSet.height (II K ι) (X.MUq B p q t') W =
            (q : ℝ) * htMUc X.H X.S' B p q t' W := by
          simp only [GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.HeightsSet.height, htMUc, ComponentSetting.MUq]
          field_simp
        rw [e]
        exact mul_le_mul_of_nonneg_left hh hq.le)
    simp only [topMUc, geomDegMUc]
    rw [le_div_iff₀ (pow_pos hq _)]
    have e : ((D.n + 1 : ℕ) : ℝ) * (a - (p : ℝ) / q * D.KA) *
        (geomDeg (mCoordIdeal D.y) (MUc X.H X.S' B p q t') D.n / (q : ℝ) ^ D.n) * (q : ℝ) ^ (D.n + 1) =
        ((D.n + 1 : ℕ) : ℝ) * ((q : ℝ) * (a - (p : ℝ) / q * D.KA)) *
          geomDeg (mCoordIdeal D.y) (MUc X.H X.S' B p q t') D.n := by
      rw [pow_succ]
      field_simp
    rw [e]
    exact hz
  have h6 := hS a hyp
  have hj' : 1 ≤ D.j' := by
    have := D.j_le
    have := D.two_le_N
    simp only [ComponentData.j']
    omega
  have hm := hmean hj' hN B hB2
  have hn : (0 : ℝ) < ((D.n + 1 : ℕ) : ℝ) * degMu X.H := mul_pos (by positivity) hdeg
  rw [slX, le_div_iff₀ hn]
  have hm' := mul_le_mul_of_nonneg_left hm hn.le
  nlinarith
end GlobalTheory.CompanionTheory.Ar.Top
