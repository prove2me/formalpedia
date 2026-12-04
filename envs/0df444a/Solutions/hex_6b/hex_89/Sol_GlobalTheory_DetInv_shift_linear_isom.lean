-- Prove2me | solution 1 for GlobalTheory.DetInv.shift_linear_isom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T13:18:08.481102+00:00
-- url     : https://prove2.me/submissions/31d84927-c239-4530-8a46-de96ffbf22a4

import Mathlib
import Definitions.hex_44.hex_db.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasisOfBot
import Definitions.hex_3f.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingHomsDvrCardEqFinrank
import Definitions.hex_a5.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TiltLatticeBoundSecondStatement
import Definitions.hex_b8.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TiltLatticeBoundThirdStatement
import Definitions.hex_cc.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiEmbeddingDeterminantPropertyStatement
import Definitions.hex_0f.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvrAlphaDeterminantValuationStatement
import Definitions.hex_a5.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdjoinEqTopPadicInt
import Definitions.hex_e7.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicIntRingHomExtOfIsHausdorff
import Definitions.hex_93.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvrEmbeddingDeterminantValue
import Theorems.hex_19.hex_26.Thm_GlobalTheory_DetInv_ringHom_eq_of_eq_on_generator
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_40.hex_09.Thm_GlobalTheory_MonoGen_exists_adjoin_eq_top_padicInt
import Theorems.hex_bb.hex_9f.Thm_GlobalTheory_T_dvr_alpha_determinant_valuation
import Theorems.hex_5a.hex_6d.Thm_GlobalTheory_T_psi_embedding_determinant_property
import Theorems.hex_f6.hex_2d.Thm_GlobalTheory_T_tilt_lattice_bound_second
import Theorems.hex_2d.hex_62.Thm_GlobalTheory_T_tilt_lattice_bound_third
import Theorems.hex_08.hex_7a.Thm_GlobalTheory_card_ringHom_to_integers_eq_finrank
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
import Theorems.hex_e1.hex_3f.Thm_Reformulated_AutPerF_BdRPlus_log_mul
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
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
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
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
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
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
open GlobalTheory GlobalTheory.DetInv
namespace GlobalTheory.DetInv
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O], v.Integers O → ∀ (ε : PreTilt O p), IsPrimitiveRoot (root ε).untilt p → ∀ (Λ : Type) [CommRing Λ] [IsDomain Λ] [IsDiscreteValuationRing Λ] [Algebra ℤ_[p] Λ] [Module.Finite ℤ_[p] Λ] [FaithfulSMul ℤ_[p] Λ], ∀ τ₀ : Λ →+* O, ∃ (κ₀ : ℝ) (κ : (Λ →+* O) → ℝ), ∀ (γ : O ≃+* O), IsIsom C v γ → ∀ (N h : ℕ), h = Module.finrank ℤ_[p] Λ * N → ∀ (D : Datum ε h Λ), ∃ r : NNReal, r ≠ 0 ∧ IsShift C v D ((γ : O →+* O).comp τ₀) r ∧ Real.log r = N * κ₀ + ∑ᶠ σ, (D.lieRank ((γ : O →+* O).comp σ) : ℝ) * κ σ := by
  classical
  intro p _ C _ _ _ v O _ _ _ _ hv ε hε Λ _ _ _ _ _ _ τ₀
  obtain ⟨α, hα⟩ := GlobalTheory.MonoGen.exists_adjoin_eq_top_padicInt p Λ
  obtain ⟨κ₀, κ', hlin⟩ := GlobalTheory.T.psi_embedding_determinant_property p C v O hv ε hε Λ τ₀
  obtain ⟨hfin, -⟩ := GlobalTheory.card_ringHom_to_integers_eq_finrank p C v O hv Λ
  haveI := hfin
  letI := Fintype.ofFinite (Λ →+* O)
  let c : (Λ →+* O) → ℝ := fun σ => if σ = τ₀ then 0 else
    Real.log (v (algebraMap O C (τ₀ α) - algebraMap O C (σ α)))
  refine ⟨κ₀, fun σ => κ' σ - c σ, ?_⟩
  intro γ hγ N h hh D
  obtain ⟨γC, hγC, hvγ⟩ := hγ
  set τ : Λ →+* O := (γ : O →+* O).comp τ₀ with hτ
  obtain ⟨⟨ι, hι, -⟩, -⟩ := GlobalTheory.T.tilt_lattice_bound_second p C v O hv ε hε Λ N h hh D τ
  obtain ⟨lam, hlam, hlat⟩ := GlobalTheory.T.tilt_lattice_bound_third p C v O hv ε hε Λ N h hh D τ ι hι
  have hsh := GlobalTheory.T.dvr_alpha_determinant_valuation p C v O hv ε hε Λ α hα N h hh D τ ι lam hι hlat
  have hlog := hlin γ ⟨γC, hγC, hvγ⟩ N h hh D ι lam hι hlam hlat

  have hsep : ∀ σ : Λ →+* O, σ ≠ τ →
      v (algebraMap O C (τ α) - algebraMap O C (σ α)) ≠ 0 := by
    intro σ hσ
    refine (Valuation.ne_zero_iff v).mpr ?_
    rw [← map_sub]
    intro h0
    apply hσ
    refine (ringHom_eq_of_eq_on_generator hα σ τ ?_)
    have h1 : τ α - σ α = 0 := hv.hom_inj (by rw [h0, map_zero])
    exact (sub_eq_zero.1 h1).symm
  have hv0 : v lam ≠ 0 := (Valuation.ne_zero_iff v).mpr hlam
  set P : NNReal := ∏ᶠ σ : {σ : Λ →+* O // σ ≠ τ},
    v (algebraMap O C (τ α) - algebraMap O C (σ.1 α)) ^ D.lieRank σ.1 with hP
  have hPe : P = ∏ σ : {σ : Λ →+* O // σ ≠ τ},
      v (algebraMap O C (τ α) - algebraMap O C (σ.1 α)) ^ D.lieRank σ.1 :=
    finprod_eq_prod_of_fintype _
  have hP0 : P ≠ 0 := by
    rw [hPe]
    exact Finset.prod_ne_zero_iff.mpr fun σ _ => pow_ne_zero _ (hsep σ.1 σ.2)
  refine ⟨v lam * P⁻¹, mul_ne_zero hv0 (inv_ne_zero hP0), hsh, ?_⟩

  have hlogP : Real.log (P : ℝ) = ∑ σ : {σ : Λ →+* O // σ ≠ τ},
      (D.lieRank σ.1 : ℝ) * Real.log (v (algebraMap O C (τ α) - algebraMap O C (σ.1 α))) := by
    rw [hPe, NNReal.coe_prod, Real.log_prod]
    · refine Finset.sum_congr rfl fun σ _ => ?_
      rw [NNReal.coe_pow, Real.log_pow]
    · intro σ _
      exact_mod_cast pow_ne_zero _ (hsep σ.1 σ.2)
  have hlr : Real.log ((v lam * P⁻¹ : NNReal) : ℝ) = Real.log (v lam) - Real.log (P : ℝ) := by
    rw [NNReal.coe_mul, NNReal.coe_inv, Real.log_mul, Real.log_inv, sub_eq_add_neg]
    · exact_mod_cast hv0
    · exact inv_ne_zero (by exact_mod_cast hP0)

  let e : (Λ →+* O) ≃ (Λ →+* O) :=
    { toFun := fun σ => (γ : O →+* O).comp σ
      invFun := fun σ => (γ.symm : O →+* O).comp σ
      left_inv := fun σ => by ext x; simp
      right_inv := fun σ => by ext x; simp }
  have hsub : ∑ σ : {σ : Λ →+* O // σ ≠ τ},
      (D.lieRank σ.1 : ℝ) * Real.log (v (algebraMap O C (τ α) - algebraMap O C (σ.1 α))) =
      ∑ σ : Λ →+* O, (D.lieRank ((γ : O →+* O).comp σ) : ℝ) * c σ := by
    rw [← Finset.sum_subtype (Finset.univ.filter fun σ => σ ≠ τ) (by simp)
      (fun σ => (D.lieRank σ : ℝ) * Real.log (v (algebraMap O C (τ α) - algebraMap O C (σ α)))),
      Finset.sum_filter]
    symm
    refine Fintype.sum_equiv e _ _ fun σ => ?_
    show (D.lieRank ((γ : O →+* O).comp σ) : ℝ) * c σ = if (γ : O →+* O).comp σ ≠ τ then _ else 0
    by_cases hσ : σ = τ₀
    · have heq : (γ : O →+* O).comp σ = τ := by rw [hσ]
      rw [if_neg (not_not.2 heq)]
      simp only [c, if_pos hσ, mul_zero]
    · have hne : (γ : O →+* O).comp σ ≠ τ := by
        intro heq
        apply hσ
        ext x
        exact γ.injective (congrArg (fun f : Λ →+* O => f x) heq)
      rw [if_pos hne]
      simp only [c, if_neg hσ]
      have hiso : v (algebraMap O C (τ₀ α) - algebraMap O C (σ α)) =
          v (algebraMap O C (γ (τ₀ α)) - algebraMap O C (γ (σ α))) := by
        rw [← hγC, ← hγC, ← map_sub γC, hvγ]
      rw [hiso]
      rfl
  rw [hlr, hlogP, hsub, hlog, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  simp only [mul_sub, Finset.sum_sub_distrib]
  ring
end GlobalTheory.DetInv
