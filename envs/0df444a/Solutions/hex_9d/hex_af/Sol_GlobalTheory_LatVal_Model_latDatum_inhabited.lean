-- Prove2me | solution 1 for GlobalTheory.LatVal.Model.latDatum_inhabited
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T17:18:03.080165+00:00
-- url     : https://prove2.me/submissions/6137b7f5-7e72-48fb-962e-192b856a8e40

import Mathlib
import Definitions.hex_6f.hex_69.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsTransport
import Definitions.hex_e6.hex_06.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_HasSumLocallyUniformlyWeierstrassZetaExcept
import Definitions.hex_f9.hex_96.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsValuedHeckeCharRamified
import Definitions.hex_a8.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsTransportPrinc
import Theorems.hex_c2.hex_f3.Thm_GlobalTheory_LatVal_Model_exists_isLatOf
import Theorems.hex_b8.hex_83.Thm_GlobalTheory_LatVal_Model_torsTransport_princ
import Theorems.hex_26.hex_8c.Thm_GlobalTheory_LatVal_Model_isCMType_ext
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_f9.hex_04.Thm_GlobalTheory_CMVal_Model_inhabited_K
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_05.hex_4f.Thm_GlobalTheory_CMVal_latDisc_ne_zero
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_57.hex_73.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ToricSymbols_coe_conjChar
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
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.ToricSymbols.coe_conjChar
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
open NumberField IsDedekindDomain GlobalTheory.CMVal
open GlobalTheory.IndefiniteRowSideFullHecke.ClassZetaValuationBounds (betaBound_vp c_vp cE_vp a0 n_vp)
open GlobalTheory.IndefiniteRowSideFullHecke.LatticeNormTransport (IsConjWt upIdele IsInvIdealOf IsLatOf)
open GlobalTheory.ToricTransport (coordIn)
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.LatVal GlobalTheory.LatVal.Model
variable {K : Type} [Field K] [NumberField K]
namespace GlobalTheory.LatVal.Model
theorem _root_.solution : ∃ (K : Type) (_ : Field K) (_ : NumberField K) (d : ℕ) (δ : K) (ι : K →+* ℂ),
    Module.finrank ℚ K = 2 ∧ 0 < d ∧ δ ^ 2 = -(d : K) ∧
    ∃ (t : (Af K)ˣ) (Λ₀ Λ₁ : PeriodPair) (Ω₀ Ω₁ : ℂ), Ω₀ ^ 12 = latDisc Λ₀ ∧ Ω₁ ≠ Ω₀ ∧
      TorsTransport ι (RingEquiv.refl ℂ) t Λ₀ Λ₁ Ω₀ Ω₁ ∧
      ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : IsCMField E) (_ : Algebra K E) (I : Type) (_ : Fintype I)
        (φ : I → E →+* ℂ) (𝔣 : Ideal (OF E)), ∀ s, 1 ≤ s → IsLatDatum ι φ s 𝔣 ∅ := by
  classical
  let E := GlobalTheory.CMVal.Model.K
  have hz : IsPrimitiveRoot (IsCyclotomicExtension.zeta 21 ℚ E ^ 7) 3 :=
    (IsCyclotomicExtension.zeta_spec 21 ℚ E).pow (by norm_num) (by norm_num : 21 = 7 * 3)
  set w := IsCyclotomicExtension.zeta 21 ℚ E ^ 7
  have hcyc : IsCyclotomicExtension {3} ℚ (IntermediateField.adjoin ℚ {w}) :=
    hz.intermediateField_adjoin_isCyclotomicExtension ℚ
  let K' := IntermediateField.adjoin ℚ {w}
  have h2 : Module.finrank ℚ K' = 2 := by
    rw [IsCyclotomicExtension.finrank (n := 3) K' (Polynomial.cyclotomic.irreducible_rat (by norm_num))]; decide
  let w' : K' := ⟨w, IntermediateField.mem_adjoin_simple_self ℚ w⟩
  have hw : w ^ 2 + w + 1 = 0 := by
    have := hz.geom_sum_eq_zero (by norm_num)
    simp [Finset.sum_range_succ] at this
    linear_combination this
  have hδ : (2 * w' + 1) ^ 2 = -((3 : ℕ) : K') := by
    apply Subtype.ext
    show (2 * w + 1) ^ 2 = -((3 : ℕ) : E)
    push_cast
    linear_combination 4 * hw
  obtain ⟨ι⟩ : Nonempty (K' →+* ℂ) := inferInstance
  obtain ⟨Λ₀, hΛ⟩ := exists_isLatOf 3 _ ι h2 (by norm_num) hδ
  obtain ⟨Ω₀, hΩ⟩ := IsAlgClosed.exists_pow_nat_eq (latDisc Λ₀) (n := 12) (by norm_num)
  have h0 : Ω₀ ≠ 0 := by
    rintro rfl
    exact latDisc_ne_zero Λ₀ (by rw [← hΩ]; simp)
  obtain ⟨Λ₁, hT⟩ := torsTransport_princ ι (Units.mk0 (2 : K') two_ne_zero) Λ₀ Ω₀ h0 hΛ
  obtain ⟨hU, -, v, -, hv, -⟩ := GlobalTheory.CMVal.Model.inhabited_K
  refine ⟨K', inferInstance, inferInstance, 3, _, ι, h2, by norm_num, hδ, _, Λ₀, Λ₁, Ω₀, _, hΩ, fun e => h0 ?_, hT,
    E, inferInstance, inferInstance, inferInstance, inferInstance, _, inferInstance, _, v.asIdeal, fun s hs =>
      ⟨hU, isCMType_ext 3 _ ι h2 (by norm_num) hδ, fun i => i.2, hs, hv, fun q hq => by simp at hq⟩⟩
  simp only [Units.val_mk0, map_ofNat] at e
  linear_combination e
end GlobalTheory.LatVal.Model
