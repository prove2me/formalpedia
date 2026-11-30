-- Prove2me | solution 1 for GlobalTheory.Dec.PsiEig.eword_intK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T04:34:19.930389+00:00
-- url     : https://prove2.me/submissions/cfc7ec75-d507-484e-a16b-725227f5e523

import Mathlib
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_cc.hex_7a.Def_Formalism_RealPlaceAnalysis_QuotientSettingHolds
import Definitions.hex_bd.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PhiCentreEigenfunctionDiscreteSeriesStatement
import Definitions.hex_38.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PsiRestrictionHolomorphicNearOneStatement
import Definitions.hex_55.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PsiEntriesRealAnalyticStatement
import Definitions.hex_b4.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PsiEntriesCentreEigenfunctionsDiscreteSeries
import Theorems.hex_74.hex_de.Thm_GlobalTheory_Dec_PsiEig_LocAn_const_mul
import Theorems.hex_11.hex_55.Thm_GlobalTheory_Dec_PsiEig_analytic_Dz
import Theorems.hex_78.hex_1d.Thm_GlobalTheory_Dec_PsiEig_analytic_Dw
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_Dec_PsiEig_integrable_slice
import Theorems.hex_98.hex_ab.Thm_GlobalTheory_Dec_PsiEig_rd_intK
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_0c.hex_4f.Thm_Formalism_REAL_complex_parts_mem_lie_algebra_holds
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
open MeasureTheory Matrix Filter Topology Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec
open scoped InnerProductSpace ContDiff
noncomputable section
open GlobalTheory GlobalTheory.Dec GlobalTheory.Dec.PsiEig
variable {n : ℕ}
local notation "Mt" => Matrix (Fin n) (Fin n) ℂ
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace GlobalTheory.Dec.PsiEig
theorem _root_.solution {ε : Fin n → Bool} {c : KG ε → ℂ} (hc : Continuous c)
    {G : (Mt × Mt) × Mt → ℂ} (hG : AnalyticOnNhd ℂ G (Om3 n)) {f : Mt → ℂ} {z : Mt}
    (h : ∀ᶠ y in 𝓝 z, inUJ ε y → y ∈ U1 ε ∧ f y = intK c G y) (w : List (Fin n × Fin n)) :
    ∀ᶠ y in 𝓝 z, inUJ ε y → y ∈ U1 ε ∧ Eword ε w f y = intK c (Dw w G) y := by
  induction w with
  | nil => exact h
  | cons p w ih =>
    have cm := Formalism.REAL.complex_parts_mem_lie_algebra_holds n ε (Matrix.single p.1 p.2 1)
    filter_upwards [ih.eventually_nhds] with y hy hyJ
    have hU : y ∈ U1 ε := (hy.self_of_nhds hyJ).1
    refine ⟨hU, ?_⟩
    show Formalism.REAL.Rd (Formalism.REAL.cpart1 ε (Matrix.single p.1 p.2 1)) (Eword ε w f) y +
        Complex.I * Formalism.REAL.Rd (Formalism.REAL.cpart2 ε (Matrix.single p.1 p.2 1)) (Eword ε w f) y =
      intK c (Dz (Matrix.single p.1 p.2 1) (Dw w G)) y
    rw [rd_intK hc (analytic_Dw hG w) hyJ cm.1 hy, rd_intK hc (analytic_Dw hG w) hyJ cm.2.1 hy]
    have hDz : ∀ x : (Mt × Mt) × Mt, Dz (Matrix.single p.1 p.2 1) (Dw w G) x =
        Dz (Formalism.REAL.cpart1 ε (Matrix.single p.1 p.2 1)) (Dw w G) x +
          Complex.I * Dz (Formalism.REAL.cpart2 ε (Matrix.single p.1 p.2 1)) (Dw w G) x := by
      intro x
      have e : ((0 : Mt × Mt), x.2 * Matrix.single p.1 p.2 1) =
          ((0 : Mt × Mt), x.2 * Formalism.REAL.cpart1 ε (Matrix.single p.1 p.2 1)) +
            Complex.I • ((0 : Mt × Mt), x.2 * Formalism.REAL.cpart2 ε (Matrix.single p.1 p.2 1)) := by
        conv_lhs => rw [cm.2.2.1]
        simp [Matrix.mul_add]
      simp only [Dz]
      rw [e, map_add, map_smul, smul_eq_mul]
    have hA := integrable_slice hc (analytic_Dz (analytic_Dw hG w) (Formalism.REAL.cpart1 ε (Matrix.single p.1 p.2 1))) hU
    have hB := integrable_slice hc (analytic_Dz (analytic_Dw hG w) (Formalism.REAL.cpart2 ε (Matrix.single p.1 p.2 1))) hU
    simp only [intK]
    rw [← integral_const_mul, ← integral_add hA (hB.const_mul _)]
    congr 1
    funext k
    rw [hDz]
    ring
end GlobalTheory.Dec.PsiEig
