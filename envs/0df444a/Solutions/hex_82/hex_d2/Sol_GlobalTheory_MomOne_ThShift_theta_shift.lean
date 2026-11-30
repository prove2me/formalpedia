-- Prove2me | solution 1 for GlobalTheory.MomOne.ThShift.theta_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T06:50:43.772553+00:00
-- url     : https://prove2.me/submissions/37ce7a33-3443-48dc-9e0a-80ed0c7da2a4

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_f0.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ConstantCoeffSubstEq
import Definitions.hex_3a.hex_04.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpSeriesCoeffNormBoundedRingLaws
import Definitions.hex_33.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpTransportedTaylorSeriesInChartRingHomLaws
import Definitions.hex_38.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpTransportedTaylorSeriesMultiplicativeChart
import Definitions.hex_46.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpBinomialPowerSubOneSeriesIntegralityCompositio
import Definitions.hex_22.hex_91.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ImagQuadraticMaximalOrderArithmeticAtSplitPrime
import Definitions.hex_24.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ConstantCoeffShiftS
import Definitions.hex_85.hex_51.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CmLatticeHeisenbergRelationsOneVariableStatement
import Definitions.hex_0a.hex_03.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpSeriesMultiplicativeShiftCompAndSubstStatement
import Definitions.hex_0f.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SmallTorsionKilledByPrimePowersStatement
import Definitions.hex_c2.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ThetaNormQuotientEllipticUnitSeriesStatement
import Definitions.hex_ff.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CmEvenThetaSeriesChartCoeffIntegralStatement
import Definitions.hex_35.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpTransportedTaylorSeriesShiftEqTranslateStatement
import Definitions.hex_7f.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CmLatticeWeylOperatorEqThetaRootOfUnityShift
import Theorems.hex_a3.hex_d3.Thm_GlobalTheory_MomOne_ThShift_const_ell
import Theorems.hex_6b.hex_81.Thm_GlobalTheory_MomOne_ThShift_hat_funEq
import Theorems.hex_7a.hex_33.Thm_GlobalTheory_MomOne_ThShift_bd_pow
import Theorems.hex_6e.hex_d4.Thm_GlobalTheory_MomOne_ThShift_shift_pow
import Theorems.hex_0e.hex_88.Thm_GlobalTheory_MomOne_ThShift_not_half
import Theorems.hex_cb.hex_be.Thm_GlobalTheory_MomOne_ThShift_zc_sub_one
import Theorems.hex_00.hex_aa.Thm_GlobalTheory_MomOne_ThShift_coprime_pred
import Theorems.hex_18.hex_3f.Thm_GlobalTheory_MomOne_ThShift_W_mul_eq
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_b7.hex_80.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_mono
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_50.hex_92.Thm_GlobalTheory_MomOne_AtAdd_const_ell
import Theorems.hex_08.hex_f8.Thm_GlobalTheory_MomOne_ChartXY_IntLt_add
import Theorems.hex_aa.hex_98.Thm_GlobalTheory_MomOne_FeUniq_funEq_unique
import Theorems.hex_7c.hex_6b.Thm_GlobalTheory_MomOne_MulSeries_mulS_laws
import Theorems.hex_c0.hex_28.Thm_GlobalTheory_MomOne_ShiftComp_Hom_comp
import Theorems.hex_5b.hex_0d.Thm_GlobalTheory_MomOne_Shift_shift_laws
import Theorems.hex_35.hex_7c.Thm_GlobalTheory_MomOne_TaylorRead_hat_laws
import Theorems.hex_95.hex_55.Thm_GlobalTheory_MomOne_ThetaQuot_not_half
import Theorems.hex_f0.hex_f6.Thm_GlobalTheory_MomOne_Transfer_Tr_add
import Theorems.hex_06.hex_b4.Thm_GlobalTheory_MomOne_okArith
import Theorems.hex_83.hex_78.Thm_GlobalTheory_MomOne_sup_norm_laws
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_NormSum_Pair_norm_nonneg
import Theorems.hex_65.hex_0c.Thm_GlobalTheory_T_cmLattice_heisenberg_relations_one_variable
import Theorems.hex_47.hex_a5.Thm_GlobalTheory_T_cm_even_theta_series_chart_coeff_integral
import Theorems.hex_5a.hex_a7.Thm_GlobalTheory_T_cpSeriesMultiplicativeShift_comp_and_subst
import Theorems.hex_09.hex_08.Thm_GlobalTheory_T_cpTransportedTaylorSeries_shift_eq_translate
import Theorems.hex_98.hex_bc.Thm_GlobalTheory_T_smallTorsion_killed_by_prime_powers
import Theorems.hex_20.hex_29.Thm_GlobalTheory_T_thetaNormQuotient_elliptic_unitSeries
import Theorems.hex_5b.hex_30.Thm_GlobalTheory_latticeIsogeny_latticePoint
import Theorems.hex_4d.hex_95.Thm_GlobalTheory_latticePointEquiv_mk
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
attribute [local simp] GlobalTheory.latticeIsogeny_latticePoint
attribute [local simp] GlobalTheory.latticePointEquiv_mk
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
open PowerSeries GlobalTheory.MomOne
open scoped ComplexConjugate BigOperators Topology
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.ThShift
variable {q : ℕ} [Fact q.Prime]
namespace GlobalTheory.MomOne.ThShift
theorem _root_.solution : ∀ (d q : ℕ) [Fact q.Prime] (M : Mdl q) (ω : ℂ_[q]) (θ : ℂ → ℂ), d.Prime → d % 16 = 7 → Split d q → IsOK d M.L → M.MChart ω → IsTh d θ → (∀ (n : ℕ) (y : ℂ), Good M.ι d n 1 y → M.ι (kap1 d 1 y) ^ (q ^ n) = 1 ∧ M.At ω (M.ι (kap1 d 1 y)) y) → ∀ (n : ℕ) (y : ℂ), Good M.ι d n 1 y → hat M.ι (C ω * logS) (W1 d y θ) = shiftS (M.ι (kap1 d 1 y)) (hat M.ι (C ω * logS) θ) := by
  intro d q _ M ω θ hd hd7 hs hL hM hθ hAt n y hy
  obtain ⟨hζq, hA⟩ := hAt n y hy
  set ζ := M.ι (kap1 d 1 y) with hζdef
  have hζ : ‖ζ - 1‖ < 1 := hA.2.1
  obtain ⟨⟨o1, -, oR⟩, oZ, oD, oE, -⟩ := GlobalTheory.MomOne.okArith d q M.ι hd hd7 hs
  obtain ⟨mu1, -, -, -, -, hn⟩ := GlobalTheory.MomOne.MulSeries.mulS_laws q
  obtain ⟨-, sh2, sh3, -⟩ := GlobalTheory.MomOne.Shift.shift_laws q ζ hζ
  obtain ⟨-, -, -, ht0, -⟩ := GlobalTheory.MomOne.TaylorRead.hat_laws q M.ι _ (const_ell ω)
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).one_lt
  have hθy : θ y ≠ 0 := by
    intro h0
    have h1 := hθ.2.2.2.2 y h0
    have := (GlobalTheory.T.smallTorsion_killed_by_prime_powers d q M ω hd hd7 hs hL hM).2.2.2 y 1 0 o1 one_ne_zero
      ⟨1, one_pos, Nat.coprime_one_left q, ⟨0, 0, by simp⟩⟩ (by simpa using h1) hA.1
    exact not_half d hd.pos this.2
  have hθan : AnalyticAt ℂ θ 0 := hθ.1.analyticAt 0
  have hWan : AnalyticAt ℂ (W1 d y θ) 0 :=
    ((GlobalTheory.T.cmLattice_heisenberg_relations_one_variable d hd.pos).2.2.1 y θ hθ.1).2.analyticAt 0
  set f := hat M.ι (C ω * logS) θ with hf
  set g := hat M.ι (C ω * logS) (W1 d y θ) with hg
  have hfb : Bd 1 f := GlobalTheory.T.cm_even_theta_series_chart_coeff_integral d q M ω θ hd hd7 hs hL hM hθ
  have hf0 : constantCoeff f = 1 := by rw [hf, ht0, hθ.2.1, map_one]
  have hff : f * f⁻¹ = 1 := PowerSeries.mul_inv_cancel f (by rw [hf0]; exact one_ne_zero)
  have hfi : Bd 1 f⁻¹ := (GlobalTheory.MomOne.sup_norm_laws q).2.2.1 f _ hfb (by rw [hf0, norm_one]) hff
  set h := shiftS ζ f with hh
  set h' := shiftS ζ f⁻¹ with hh'
  have hhh : h * h' = 1 := by
    rw [hh, hh', ← (sh2 _ _ ⟨1, hfb⟩ ⟨1, hfi⟩).2, hff]
    simpa using sh3 1
  have hg0 : g ≠ 0 := by
    intro h0
    have h1 : constantCoeff g = 0 := by rw [h0, map_zero]
    rw [hg, ht0, _root_.map_eq_zero] at h1
    simp [W1, U1, hθy] at h1
  have hρ : g * h' ≠ 0 := mul_ne_zero hg0 (right_ne_zero_of_mul_eq_one hhh)
  have key : ∀ s : ℕ, Nat.Coprime s q → ∃ m : ℕ, 2 ≤ m ∧ ‖(m : ℂ_[q])‖ < 1 ∧ s ∣ m ∧
      ∃ c : ℂ_[q], g * h' = C c ∧ c ^ (m - 1) = 1 := by
    intro s hsq
    obtain ⟨e, he, he1, he2⟩ := oE (n + 1) s hsq
    have hsO : InOK d (s : ℂ) := ⟨s, 0, by simp⟩
    set α := (s : ℂ) * e with hαdef
    have hα : InOK d α := (oR _ _ hsO he).2.1
    obtain ⟨⟨a, ha⟩, -, -⟩ := oZ α hα
    obtain ⟨-, ⟨N, hN⟩, -⟩ := oZ e he
    obtain ⟨⟨b, hb⟩, -, -⟩ := oZ _ hsO
    have hlt : (q : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) < 1 := zpow_lt_one_of_neg₀ hq1 (by omega)
    have hlen : (q : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) ≤ (q : ℝ) ^ (-(n : ℤ)) :=
      zpow_le_zpow_right₀ hq1.le (by omega)
    have hα1 : ‖M.ι α‖ = 1 := by
      have h1 : ‖M.ι α - 1‖ < ‖(1 : ℂ_[q])‖ := by rw [norm_one]; exact lt_of_le_of_lt he1 hlt
      have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h1.ne
      rw [sub_add_cancel, max_eq_right h1.le, norm_one] at this
      exact this
    have hα0 : α ≠ 0 := by
      intro h0; rw [h0] at hα1; simp at hα1
    have hm : ((s * s * N : ℕ) : ℂ) = α * conj α := by
      push_cast
      rw [hN, hαdef, map_mul, Complex.conj_natCast]; ring
    set m := s * s * N with hmdef
    have hmn : ‖(m : ℂ_[q])‖ < 1 := by
      have h1 : (m : ℂ_[q]) = M.ι α * (M.ι s * M.ι (conj e)) := by
        rw [← map_natCast M.ι m, hm, ← map_mul, ← map_mul, hαdef, map_mul (starRingEnd ℂ),
          Complex.conj_natCast]
      rw [h1, norm_mul, hα1, one_mul, norm_mul, hb, hn]
      calc _ ≤ 1 * (q : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) :=
            mul_le_mul b.norm_le_one he2 (norm_nonneg _) (by positivity)
        _ < 1 := by rw [one_mul]; exact hlt
    have hm2 : 2 ≤ m := by
      have h0 : m ≠ 0 := by
        intro h0
        rw [h0] at hm
        simp [hα0] at hm
      have h1 : m ≠ 1 := by
        intro h1
        rw [h1] at hmn
        simp at hmn
      omega
    refine ⟨m, hm2, hmn, ⟨s * N, by rw [hmdef]; ring⟩, ?_⟩
    obtain ⟨ε, hε1, hε2, -, hε4, hε5, hε6⟩ :=
      GlobalTheory.T.thetaNormQuotient_elliptic_unitSeries d q M ω θ hd hd7 hs hL hM hθ α m hα hα0 hm
    obtain ⟨ψ, hψ1, hψ2, hψ3⟩ := GlobalTheory.T.cpTransportedTaylorSeries_shift_eq_translate q M ω ζ y ε hM hA hε1 hε2 ⟨1, hε4⟩
    have hWW := W_mul_eq d M.ι θ hd hd7 hs hθ n y hy α hα (he1.trans hlen)
    have e1 : f.subst (mulS a : ℂ_[q]⟦X⟧) = f ^ m * hat M.ι (C ω * logS) ε := by
      apply hat_funEq M.ι ω θ ε hθan hε2 α a ha m
      have : ∀ᶠ z in 𝓝 (0 : ℂ), θ z ≠ 0 :=
        hθan.continuousAt.eventually_ne (by rw [hθ.2.1]; exact one_ne_zero)
      exact (this.filter_mono nhdsWithin_le_nhds).mono fun z hz => hε5 z hz
    have e2 : g.subst (mulS a : ℂ_[q]⟦X⟧) = g ^ m * hat M.ι (C ω * logS) ψ := by
      apply hat_funEq M.ι ω _ ψ hWan hψ1 α a ha m
      have hc : ContinuousAt (fun z => θ (z + y)) 0 :=
        (hθ.1.continuous.comp (continuous_id.add continuous_const)).continuousAt
      have : ∀ᶠ z in 𝓝 (0 : ℂ), θ (z + y) ≠ 0 := hc.eventually_ne (by simpa using hθy)
      filter_upwards [this.filter_mono nhdsWithin_le_nhds, hψ2] with z hz hz2
      rw [hz2, ← hε6 y z hz, hWW]
    have ha1 : ‖a - ((1 : ℕ) : ℤ_[q])‖ ≤ (q : ℝ) ^ (-(n : ℤ)) := by
      rw [Nat.cast_one, ← hn, zc_sub_one, ← ha]; exact he1.trans hlen
    have e3 : h.subst (mulS a : ℂ_[q]⟦X⟧) = h ^ m * hat M.ι (C ω * logS) ψ := by
      have := ((GlobalTheory.T.cpSeriesMultiplicativeShift_comp_and_subst q).2 ζ n 1 a f hζq ha1 ⟨1, hfb⟩).2
      rw [pow_one, e1, (sh2 _ _ ⟨1, bd_pow f hfb m⟩ ⟨1, hε4⟩).2, shift_pow ζ hζ f hfb m] at this
      rw [hψ3, this]
    have hsub : HasSubst (mulS a : ℂ_[q]⟦X⟧) := HasSubst.of_constantCoeff_zero' (mu1 a).2.1
    have e4 : h.subst (mulS a : ℂ_[q]⟦X⟧) * h'.subst (mulS a : ℂ_[q]⟦X⟧) = 1 := by
      rw [← subst_mul hsub, hhh, ← coe_substAlgHom hsub, map_one]
    have e5 : (g * h').subst (mulS a : ℂ_[q]⟦X⟧) = (g * h') ^ m := by
      rw [subst_mul hsub, e2]
      rw [e3] at e4
      have e6 : h ^ m * h' ^ m = 1 := by rw [← mul_pow, hhh, one_pow]
      rw [mul_pow]
      linear_combination (g ^ m * h' ^ m) * e4
        - (g ^ m * hat M.ι (C ω * logS) ψ * h'.subst (mulS a : ℂ_[q]⟦X⟧)) * e6
    exact (GlobalTheory.MomOne.FeUniq.funEq_unique q (mulS a) m (mu1 a).2.1
      (by rw [(mu1 a).2.2.1, ← ha, hα1]) hmn hm2).1 _ hρ e5
  obtain ⟨m₁, h12, h1n, -, c, hc, hc1⟩ := key 1 (Nat.coprime_one_left q)
  obtain ⟨m₂, h22, -, ⟨k, hk⟩, c', hc', hc2⟩ := key (m₁ - 1) (coprime_pred m₁ (by omega) h1n)
  have hcc : c' = c := C_injective (hc'.symm.trans hc)
  rw [hcc] at hc2
  have hone : c = 1 := by
    have h1 : c ^ m₂ = 1 := by rw [hk, pow_mul, hc1, one_pow]
    have h2 : m₂ = (m₂ - 1) + 1 := by omega
    rw [h2, pow_succ, hc2, one_mul] at h1
    exact h1
  rw [hone, map_one] at hc
  linear_combination h * hc - g * hhh
end GlobalTheory.MomOne.ThShift
