-- Prove2me | solution 1 for GlobalTheory.FixedPrimeNorm.exists_span_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T03:43:24.878638+00:00
-- url     : https://prove2.me/submissions/91efa863-3695-47e9-9d79-2cc72a1e3a51

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_94.hex_f6.Def_Formalism_LocalToGlobal_ProjectiveLattices_HalfOneAddSqrtNegIsIntegral
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_e1.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_SqSubLeNormSub
import Definitions.hex_42.hex_22.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HeightOneSpectrumPlacesOverFiniteSet
import Definitions.hex_3d.hex_40.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_WithZeroEqOfLeExpIff
import Definitions.hex_02.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsTwoPlacesOverOfIsSquareLocal
import Definitions.hex_1f.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsOddOrderAtEvenElsewhere
import Definitions.hex_10.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_QuadraticCharNegOne
import Definitions.hex_b0.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsRealSpanEqConjFixedPrimeMulRelNorm
import Theorems.hex_b9.hex_92.Thm_GlobalTheory_FixedPrimeNorm_exists_eq_mul_map
import Theorems.hex_fe.hex_a1.Thm_GlobalTheory_FixedPrimeNorm_exists_eq_prime_mul_mul_map
import Theorems.hex_32.hex_97.Thm_GlobalTheory_FixedPrimeNorm_count_eq_of_valuation
import Theorems.hex_6f.hex_8f.Thm_GlobalTheory_FixedPrimeNorm_fixed_mem_range
import Theorems.hex_8e.hex_b8.Thm_GlobalTheory_FixedPrimeNorm_conj_conj
import Theorems.hex_39.hex_8c.Thm_GlobalTheory_FixedPrimeNorm_not_isSquare_of_fixed
import Theorems.hex_f1.hex_e8.Thm_GlobalTheory_FixedPrimeNorm_count_eq_mul
import Theorems.hex_ee.hex_3a.Thm_GlobalTheory_FixedPrimeNorm_exists_fixed_uniformizer
import Theorems.hex_70.hex_16.Thm_GlobalTheory_FixedPrimeNorm_exists_mul_sq_integral
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_f5.hex_7f.Thm_Formalism_HC_HostRaw_conj_conj
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_02.hex_54.Thm_GlobalTheory_NormSign_EvenSq_mul
import Theorems.hex_ab.hex_b5.Thm_GlobalTheory_QNorm_IsQuad_conj_conj
import Theorems.hex_64.hex_31.Thm_GlobalTheory_QNorm_conj_places_transitive
import Theorems.hex_a1.hex_65.Thm_GlobalTheory_QNorm_exists_odd_order_at_even_elsewhere
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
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
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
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
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators Pointwise
open GlobalTheory GlobalTheory.FixedPrimeNorm
open IsDedekindDomain UniqueFactorizationMonoid
open GlobalTheory.QNorm
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {δ : F} {θ : E} {σ : E ≃ₐ[F] E}
namespace GlobalTheory.FixedPrimeNorm
theorem _root_.solution (hq : IsQuad δ θ σ) (s : 𝓞 E ≃+* 𝓞 E)
    (hs : ∀ x, ((s x : 𝓞 E) : E) = σ x) (σ₀ : F →+* ℝ)
    (hsign : ∀ (x : F) (t : 𝓞 E) (B : Ideal (𝓞 E)), t ≠ 0 → algebraMap F E x = t →
      Ideal.span {t} = B * B.map s → (∀ ρ : F →+* ℝ, ρ ≠ σ₀ → 0 < ρ x) → 0 < σ₀ x)
    (P : Ideal (𝓞 E)) (hP : P.IsPrime) (hP0 : P ≠ ⊥) (hPf : P.map s = P)
    (hu : ∃ y, y - s y ∉ P) :
    ∃ (t : 𝓞 E) (B : Ideal (𝓞 E)), t ≠ 0 ∧ σ t = t ∧ Ideal.span {t} = P * B * B.map s := by
  have hss : ∀ x, s (s x) = x := fun x => RingOfIntegers.ext (by
    show ((s (s x) : 𝓞 E) : E) = x
    rw [hs, hs, conj_conj hq])
  have hδ : δ ≠ 0 := fun h => hq.nonsq (h ▸ IsSquare.zero)
  have hfixI : ∀ (x : F) (u : 𝓞 E), algebraMap F E x = u →
      (Ideal.span {u}).map s = Ideal.span {u} := fun x u h => by
    have : s u = u := RingOfIntegers.ext (by
      show ((s u : 𝓞 E) : E) = u
      rw [hs, ← h, σ.commutes])
    rw [Ideal.map_span, Set.image_singleton, this]
  have heven : ∀ (t b : F) (u : 𝓞 E), u ≠ 0 → algebraMap F E (t * b ^ 2) = u →
      (∀ (v : HeightOneSpectrum (𝓞 F)) (m : ℤ), v.valuation F t = WithZero.exp m →
        ∃ k : ℤ, v.valuation F (t * b ^ 2) = WithZero.exp (m + 2 * k)) →
      ∀ w : HeightOneSpectrum (𝓞 E), w.asIdeal.map s = w.asIdeal →
      (IsSquare (algebraMap F ((w.under (𝓞 F)).adicCompletion F) δ) ∨
        ∃ n : ℤ, (w.under (𝓞 F)).valuation F t = WithZero.exp (2 * n)) →
      Even ((normalizedFactors (Ideal.span {u})).count w.asIdeal) := by
    intro t b u hu0 hu hv w hw h
    obtain ⟨n, hn⟩ := h.resolve_left (not_isSquare_of_fixed hq s hs w hw)
    obtain ⟨k, hk⟩ := hv _ _ hn
    obtain ⟨e, he⟩ := count_eq_mul (F := F) w
    rw [← Int.even_coe_nat, he _ u _ hu0 hu hk]
    exact ⟨-(e * (n + k)), by ring⟩
  let w₀ : HeightOneSpectrum (𝓞 E) := ⟨P, hP, hP0⟩
  obtain ⟨t, ht, ⟨n, hn⟩, hrest⟩ := exists_odd_order_at_even_elsewhere F (Units.mk0 δ hδ) σ₀
    hq.nonsq (fun t ht hv hρ => by
      obtain ⟨b, u, hb, hu0, hu, hval⟩ := exists_mul_sq_integral (E := E) t ht
      obtain ⟨B, hB⟩ := exists_eq_mul_map s hss (Ideal.span {u}) (by simpa using hu0)
        (hfixI _ _ hu) (fun Q hQ hQ0 hQf => heven t b u hu0 hu hval ⟨Q, hQ, hQ0⟩ hQf (hv _))
      have hsq : ∀ ρ : F →+* ℝ, 0 < ρ b ^ 2 := fun ρ => by
        have : ρ b ≠ 0 := by simpa using hb
        positivity
      have := hsign _ u B hu0 hu hB (fun ρ h => by
        rw [map_mul, map_pow]; exact mul_pos (hρ ρ h) (hsq ρ))
      rw [map_mul, map_pow] at this
      exact (mul_pos_iff_of_pos_right (hsq σ₀)).1 this) (w₀.under (𝓞 F))
  obtain ⟨b, u, hb, hu0, hu', hval⟩ := exists_mul_sq_integral (E := E) t ht
  obtain ⟨B, hB⟩ := exists_eq_prime_mul_mul_map s hss (Ideal.span {u}) P (by simpa using hu0)
    (hfixI _ _ hu') hP hP0 hPf (by
      obtain ⟨k, hk⟩ := hval _ _ hn
      obtain ⟨e, he⟩ := count_eq_mul (F := F) w₀
      obtain ⟨π, hπ, hπv⟩ := exists_fixed_uniformizer hq s hs w₀ hPf hu
      obtain ⟨x, hx⟩ := fixed_mem_range hq π (by rw [← hs, hπ])
      have hπ0 : π ≠ 0 := by
        rintro rfl
        simp only [map_zero, RingOfIntegers.coe_eq_algebraMap] at hπv
        exact WithZero.exp_ne_zero hπv.symm
      have hx0 : (w₀.under (𝓞 F)).valuation F x ≠ 0 := by
        rw [Valuation.ne_zero_iff]
        rintro rfl
        rw [map_zero] at hx
        exact hπ0 (by simpa using hx.symm)
      have h1 := he x π _ hπ0 hx (WithZero.exp_log hx0).symm
      rw [count_eq_of_valuation w₀ π hπ0 _ hπv] at h1
      have hodd : Odd (e : ℤ) := by
        have h3 : Odd ((e : ℤ) * WithZero.log ((w₀.under (𝓞 F)).valuation F x)) := ⟨-1, by linarith⟩
        exact (Int.odd_mul.1 h3).1
      have h2 := he _ u _ hu0 hu' hk
      rw [← Int.odd_coe_nat]
      erw [h2]
      exact (hodd.mul ⟨n + k, by ring⟩).neg)
    (fun Q hQ hQ0 hQf hne => heven t b u hu0 hu' hval ⟨Q, hQ, hQ0⟩ hQf (by
      by_cases h : (⟨Q, hQ, hQ0⟩ : HeightOneSpectrum (𝓞 E)).under (𝓞 F) = w₀.under (𝓞 F)
      · exfalso
        rcases (conj_places_transitive F E δ θ σ hq).2 w₀ _ h with h1 | h1
        · exact hne (congrArg HeightOneSpectrum.asIdeal h1)
        · apply hne
          ext x
          have a1 := (⟨Q, hQ, hQ0⟩ : HeightOneSpectrum (𝓞 E)).valuation_lt_one_iff_mem (K := E) x
          have a2 := w₀.valuation_lt_one_iff_mem (K := E) (s x)
          erw [h1, ← hs, a2] at a1
          refine a1.symm.trans ⟨fun h2 => ?_, fun h2 => ?_⟩
          · rw [← hPf, ← hss x]
            exact Ideal.mem_map_of_mem _ h2
          · show s x ∈ P
            rw [← hPf]
            exact Ideal.mem_map_of_mem _ h2
      · exact hrest _ h))
  exact ⟨u, B, hu0, by rw [← hu', σ.commutes], hB⟩
end GlobalTheory.FixedPrimeNorm
