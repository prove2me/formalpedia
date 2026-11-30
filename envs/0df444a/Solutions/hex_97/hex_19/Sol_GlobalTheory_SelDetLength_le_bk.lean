-- Prove2me | solution 1 for GlobalTheory.SelDetLength.le_bk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T04:12:55.144279+00:00
-- url     : https://prove2.me/submissions/da135c20-9bd2-47f1-8adf-67356b526264

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_2f.hex_49.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthKerMatActKmodEqAddValDet
import Definitions.hex_af.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RestrictionH1MemBlochKato
import Definitions.hex_4c.hex_64.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsIntegralOfNormLeOne
import Definitions.hex_3c.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistedSelmerLengthsEqDeterminantValuation
import Theorems.hex_93.hex_ea.Thm_GlobalTheory_SelDetLength_l_ne_zero
import Theorems.hex_21.hex_59.Thm_GlobalTheory_SelDetLength_phiK_injective
import Theorems.hex_27.hex_c8.Thm_GlobalTheory_SelDetLength_l_not_unit
import Theorems.hex_b7.hex_fa.Thm_GlobalTheory_SelDetLength_trep_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_44.hex_94.Thm_GlobalTheory_BKIntegralToRational_cocycle_of_crys
import Theorems.hex_c8.hex_c7.Thm_GlobalTheory_BKIntegralToRational_continuous_div_mk
import Theorems.hex_04.hex_01.Thm_GlobalTheory_BKIntegralToRational_continuous_of_crys
import Theorems.hex_30.hex_15.Thm_GlobalTheory_BKIntegralToRational_exists_mul_pow_eq
import Theorems.hex_c8.hex_1b.Thm_GlobalTheory_BKIntegralToRational_l_ne_zero
import Theorems.hex_92.hex_fc.Thm_GlobalTheory_BKIntegralToRational_l_not_unit
import Theorems.hex_90.hex_44.Thm_GlobalTheory_BKIntegralToRational_toLL_injective
import Theorems.hex_ad.hex_d1.Thm_GlobalTheory_BKIntegralToRational_trep_apply
import Theorems.hex_a9.hex_6c.Thm_GlobalTheory_BlochKatoIntegralScalars_toLL_injective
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
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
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
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys
open scoped TensorProduct
open GlobalTheory GlobalTheory.SelDetLength
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N} (bkP : BKPh X)
  (i : X.Tw) (s : X.Sig i) (k : ℕ)
variable (ψ : GE N →* (X.Ok i k)ˣ)
variable (v : PlE D.host) (hv : v ∈ placesOver D.host.E (X.l i))
set_option maxHeartbeats 1000000
namespace GlobalTheory.SelDetLength
theorem _root_.solution (hψ : ∀ σ ∈ DecV N v, ψ σ = 1) :
    Submodule.span (X.Ok i k) (intSet bkP i s k ψ v hv) ≤ bk bkP i s k ψ v := by
  rw [bk, dif_pos hv]
  refine Submodule.span_le.2 ?_
  rintro x ⟨z, c, f, b, hc, hy, hz, rfl⟩
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  obtain ⟨x, n, hx⟩ := GlobalTheory.BKIntegralToRational.exists_mul_pow_eq (l_not_unit i k) a
  have hf : GlobalTheory.IndefiniteRowSideFullHecke.SelmerCrystallineCocycles.IsCrysCocycle (bkP.br i v hv) (D.loc (X.l i)) (Tgl i s) f := by
    unfold GlobalTheory.IndefiniteRowSideFullHecke.SelmerCrystallineCocycles.IsCrysCocycle
    convert hc using 1
    funext g j
    rw [← hy, MulEquiv.apply_symm_apply]
  obtain ⟨d, hdd⟩ : ∃ d, d = ((X.l i : ℕ) : X.O0 i) ^ n := ⟨_, rfl⟩
  have hd : d ≠ 0 := hdd ▸ pow_ne_zero _ (l_ne_zero i)
  have hd' : phiK X i k d ≠ 0 := (map_ne_zero_iff _ (phiK_injective i k)).2 hd
  have hd1 : algebraMap _ (FractionRing (X.Ok i k)) (phiK X i k d) ≠ 0 := by simpa using hd'
  have hd2 : (bkP.br i v hv).toLL d ≠ 0 := (map_ne_zero_iff _ (GlobalTheory.BKIntegralToRational.toLL_injective _)).2 hd
  let z' : Z1 ((Trep i s k ψ).comp (DecV N v).subtype) := ⟨fun g j => Submodule.Quotient.mk
        (algebraMap _ (FractionRing (X.Ok i k)) (phiK X i k (f g j)) /
          algebraMap _ (FractionRing (X.Ok i k)) (phiK X i k d)),
      continuous_pi fun j => (GlobalTheory.BKIntegralToRational.continuous_div_mk (X.twistBaseCoefficientRing_isAdic i) (phiK X i k) hd hd').comp
        (GlobalTheory.BKIntegralToRational.continuous_of_crys _ _ hf j), fun g h => by
      funext j
      rw [Pi.add_apply, MonoidHom.comp_apply, Subgroup.coe_subtype, trep_apply, hψ g g.2, inv_one, Units.val_one,
        one_smul]
      beta_reduce
      rw [GlobalTheory.BKIntegralToRational.cocycle_of_crys _ _ hf g h j]
      simp only [← Submodule.mkQ_apply, map_add, map_sum, map_mul, add_div, Finset.sum_div, mul_div_assoc,
        ← LinearMap.map_smul, Algebra.smul_def]⟩
  have hzz : z = x • z' := by
    apply Subtype.ext
    funext g j
    rw [hz, Submodule.coe_smul, Pi.smul_apply, Pi.smul_apply]
    simp only [z']
    rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, Algebra.smul_def, Algebra.smul_def, ← hx]
    congr 1
    simp only [hdd, map_pow, map_natCast] at hd1 ⊢
    field_simp
  rw [hzz, Submodule.Quotient.mk_smul]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨z', ((bkP.br i v hv).toLL d)⁻¹ • c,
    fun g j => algebraMap _ (FractionRing (X.Ok i k)) (phiK X i k (f g j)) /
          algebraMap _ (FractionRing (X.Ok i k)) (phiK X i k d), Submodule.smul_mem _ _ hc,
    fun g a => ⟨f g a, d, ⟨hd, ?_⟩, mul_div_cancel₀ _ hd1⟩, fun _ _ => rfl, rfl⟩)
  change (bkP.br i v hv).toLL d * (((bkP.br i v hv).toLL d)⁻¹ * c ((bkP.br i v hv).e g) a) = _
  rw [hy, mul_inv_cancel_left₀ hd2]
end GlobalTheory.SelDetLength
