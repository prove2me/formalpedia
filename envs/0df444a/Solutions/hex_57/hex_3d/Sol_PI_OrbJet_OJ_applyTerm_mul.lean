-- Prove2me | solution 1 for PI.OrbJet.OJ.applyTerm_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:30:47.752229+00:00
-- url     : https://prove2.me/submissions/6b228289-e658-4011-a99c-7585e9953272

import Definitions.hex_da.hex_a6.Def_Formalism_PeriodIntegrals_OrbJetBase
import Definitions.hex_f7.hex_ee.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitPowerSeriesCoefficients_JetMul
import Theorems.hex_f6.hex_52.Thm_PI_OrbJet_OJ_coeff_mul_of_disjoint
import Theorems.hex_da.hex_f6.Thm_PI_OrbJet_OJ_sumFinsupp_add
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
noncomputable section
open scoped BigOperators
open Classical
open PI PI.OrbJet PI.OrbJet.OJ
variable {Lt : Type} [Fintype Lt] [DecidableEq Lt] {N0 N1 : ℕ} (l : ℕ) [Fact l.Prime]
namespace PI.OrbJet.OJ
theorem _root_.solution {A1 A2 : Set Lt} (hA : Disjoint A1 A2) {T1 T2 : MvPowerSeries (Lt × Fin N0 × Fin N1) ℂ_[l]}
    (h1 : SerIn {v | v.1 ∈ A1} T1) (h2 : SerIn {v | v.1 ∈ A2} T2) {μ μ' : XZ Lt N0 N1 →₀ ℕ}
    (hμ : ∀ v, μ v ≠ 0 → xzLetter v ∈ A1) (hμ' : ∀ v, μ' v ≠ 0 → xzLetter v ∈ A2) (c c' : ℤ) :
    applyTerm l (T1 * T2) (μ + μ') (c * c') = applyTerm l T1 μ c * applyTerm l T2 μ' c' := by
  have hS : Disjoint {v : Lt × Fin N0 × Fin N1 | v.1 ∈ A1} {v | v.1 ∈ A2} :=
    Set.disjoint_left.2 fun v h h' => Set.disjoint_left.1 hA h h'
  have ha : ∀ v, (Finsupp.sumFinsuppEquivProdFinsupp μ).2 v ≠ 0 → v ∈ {v : Lt × Fin N0 × Fin N1 | v.1 ∈ A1} :=
    fun v hv => hμ (Sum.inr v) (by simpa [Finsupp.snd_sumFinsuppEquivProdFinsupp] using hv)
  have hb : ∀ v, (Finsupp.sumFinsuppEquivProdFinsupp μ').2 v ≠ 0 → v ∈ {v : Lt × Fin N0 × Fin N1 | v.1 ∈ A2} :=
    fun v hv => hμ' (Sum.inr v) (by simpa [Finsupp.snd_sumFinsuppEquivProdFinsupp] using hv)
  have hdis : Disjoint (Finsupp.sumFinsuppEquivProdFinsupp μ).2.support
      (Finsupp.sumFinsuppEquivProdFinsupp μ').2.support := by
    rw [Finset.disjoint_left]
    intro v hv hv'
    exact Set.disjoint_left.1 hS (ha v (Finsupp.mem_support_iff.1 hv)) (hb v (Finsupp.mem_support_iff.1 hv'))
  simp only [applyTerm, MvPolynomial.monomial_mul, sumFinsupp_add]
  rw [Finsupp.prod_add_index_of_disjoint hdis, coeff_mul_of_disjoint hS h1 h2 ha hb]
  congr 1
  push_cast
  ring
end PI.OrbJet.OJ
