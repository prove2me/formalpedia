-- Prove2me | solution 1 for Formalism.IndefR.Fin.U1.weakApprox
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:09:37.350151+00:00
-- url     : https://prove2.me/submissions/02d9d678-0d4d-48f8-9aca-14d382d26e45

import Definitions.hex_62.hex_fb.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FiniteAdeleSndAlgebraMap
import Definitions.hex_28.hex_5f.Def_ReciprocityTheory_AdeleApproximation_AdeleIntA
import Definitions.hex_ff.hex_d7.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_NormNatCastLtOne
import Theorems.hex_5e.hex_0a.Thm_Formalism_IndefR_Fin_U1_norm_nat_inf
import Theorems.hex_d3.hex_52.Thm_Formalism_IndefR_Fin_U1_norm_le_one_iff_int
import Theorems.hex_77.hex_13.Thm_Formalism_IndefR_Fin_U1_norm_nat_le_one
import Theorems.hex_12.hex_38.Thm_Formalism_IndefR_Fin_U1_nat_ne_zero_fin
import Theorems.hex_7b.hex_e1.Thm_P2M_Formalism_IndefR_Fin_U1_norm_natCast_lt_one__4a1fa69c952a
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_d9.hex_d1.Thm_Formalism_IndefR_Fin_U1_mkU_val
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_5b.hex_0b.Thm_ReciprocityTheory_UG_AdeleIntA_exists_approx_adele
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
attribute [local simp] Formalism.IndefR.Fin.U1.mkU_val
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
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain Topology Filter
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.U1
variable {F : Type} [Field F] [NumberField F]
namespace Formalism.IndefR.Fin.U1
theorem _root_.solution (S : Finset (HeightOneSpectrum (𝓞 F))) (t : ∀ w : InfinitePlace F, w.Completion)
    (s : ∀ v : HeightOneSpectrum (𝓞 F), v.adicCompletion F)
    (ηi : InfinitePlace F → ℝ) (hηi : ∀ w, 0 < ηi w) (ηf : HeightOneSpectrum (𝓞 F) → ℝ) (hηf : ∀ v, 0 < ηf v) :
    ∃ c : F, (∀ w, ‖algebraMap F w.Completion c - t w‖ < ηi w) ∧
      ∀ v ∈ S, ‖algebraMap F (v.adicCompletion F) c - s v‖ < ηf v := by
  classical

  have hopen : IsOpen {y : InfiniteAdeleRing F | ∀ w, ‖y w - t w‖ < ηi w / 2} := by
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun w =>
      isOpen_lt (((continuous_apply w : Continuous fun y : InfiniteAdeleRing F => y w).sub
        continuous_const).norm) continuous_const
  obtain ⟨f, hf⟩ := (InfiniteAdeleRing.denseRange_algebraMap F).exists_mem_open hopen
    ⟨(t : InfiniteAdeleRing F), fun w => by
      show ‖t w - t w‖ < ηi w / 2
      rw [sub_self, norm_zero]; exact half_pos (hηi w)⟩
  have hf' : ∀ w, ‖algebraMap F w.Completion f - t w‖ < ηi w / 2 := hf

  set M : ℕ := ∏ v ∈ S, Ideal.absNorm v.asIdeal with hMdef
  have hM0 : M ≠ 0 := by
    rw [hMdef, Finset.prod_ne_zero_iff]
    intro v _
    exact (lt_trans zero_lt_one (HeightOneSpectrum.one_lt_absNorm v)).ne'
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hM0
  have hMv : ∀ v ∈ S, ‖(M : v.adicCompletion F)‖ < 1 := fun v hv =>
    norm_natCast_lt_one' v M (Finset.dvd_prod_of_mem _ hv)

  have hev : ∀ v ∈ (S : Set (HeightOneSpectrum (𝓞 F))), ∀ᶠ k in atTop,
      ‖(M : v.adicCompletion F)‖ ^ k < ηf v / 2 := fun v hv =>
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (hMv v hv)).eventually
      (Iio_mem_nhds (half_pos (hηf v)))
  obtain ⟨k, hk⟩ := ((Filter.eventually_all_finite S.finite_toSet).2 hev).exists
  let b : Af F := RestrictedProduct.mk
    (fun v => if v ∈ S then (s v - algebraMap F (v.adicCompletion F) f) * ((M : v.adicCompletion F) ^ k)⁻¹ else 0)
    (by
      filter_upwards [S.finite_toSet.compl_mem_cofinite] with v hv
      simp only [Set.mem_compl_iff, Finset.mem_coe] at hv
      rw [if_neg hv]; exact zero_mem _)
  obtain ⟨u, hu⟩ := ReciprocityTheory.UG.AdeleIntA.exists_approx_adele b
  set g : F := (M : F) ^ k * u with hg
  have hgS : ∀ v ∈ S, ‖algebraMap F (v.adicCompletion F) (f + g) - s v‖ < ηf v / 2 := by
    intro v hv
    have hMk : (M : v.adicCompletion F) ^ k ≠ 0 := pow_ne_zero _ (nat_ne_zero_fin v hM0)
    have hbv : b v = (s v - algebraMap F (v.adicCompletion F) f) * ((M : v.adicCompletion F) ^ k)⁻¹ := by
      show (if v ∈ S then _ else _) = _
      rw [if_pos hv]
    have huv : b v - algebraMap F (v.adicCompletion F) u ∈ v.adicCompletionIntegers F := hu v
    have e : algebraMap F (v.adicCompletion F) (f + g) - s v =
        -((M : v.adicCompletion F) ^ k * (b v - algebraMap F (v.adicCompletion F) u)) := by
      rw [hbv, hg, map_add, map_mul, map_pow, map_natCast]
      field_simp
      ring
    rw [e, norm_neg, norm_mul, norm_pow]
    calc ‖(M : v.adicCompletion F)‖ ^ k * ‖b v - algebraMap F (v.adicCompletion F) u‖
        ≤ ‖(M : v.adicCompletion F)‖ ^ k * 1 :=
          mul_le_mul_of_nonneg_left ((norm_le_one_iff_int v _).2 huv) (pow_nonneg (norm_nonneg _) _)
      _ < ηf v / 2 := by rw [mul_one]; exact hk v hv

  have hev2 : ∀ v ∈ (S : Set (HeightOneSpectrum (𝓞 F))), ∀ᶠ j in atTop,
      ‖algebraMap F (v.adicCompletion F) g‖ * ‖(M : v.adicCompletion F)‖ ^ j < ηf v / 2 := fun v hv => by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (hMv v hv)).const_mul
      ‖algebraMap F (v.adicCompletion F) g‖
    rw [mul_zero] at this
    exact this.eventually (Iio_mem_nhds (half_pos (hηf v)))
  obtain ⟨j, hj1, hj⟩ := ((eventually_ge_atTop 1).and ((Filter.eventually_all_finite S.finite_toSet).2 hev2)).exists
  set n : ℕ := ∑ w : InfinitePlace F, ⌈2 * ‖algebraMap F w.Completion g‖ / ηi w⌉₊ with hn
  have hnw : ∀ w, 2 * ‖algebraMap F w.Completion g‖ / ηi w ≤ n := fun w => by
    refine (Nat.le_ceil _).trans ?_
    rw [hn]
    exact_mod_cast Finset.single_le_sum (f := fun w : InfinitePlace F => ⌈2 * ‖algebraMap F w.Completion g‖ / ηi w⌉₊)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ w)
  set m : ℕ := 1 + M ^ j * n with hm
  have hm0 : (m : F) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  refine ⟨f + g * (m : F)⁻¹, fun w => ?_, fun v hv => ?_⟩
  · have hmw : ‖algebraMap F w.Completion ((m : F)⁻¹)‖ = (m : ℝ)⁻¹ := by
      rw [map_inv₀, norm_inv, norm_nat_inf]
    have hgw : ‖algebraMap F w.Completion g‖ * (m : ℝ)⁻¹ < ηi w / 2 := by
      have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
      rw [← div_eq_mul_inv, div_lt_iff₀ hmpos]
      have h1 := hnw w
      rw [div_le_iff₀ (hηi w)] at h1
      have hMj : (1 : ℝ) ≤ (M : ℝ) ^ j := one_le_pow₀ hM1
      have hmc : (m : ℝ) = 1 + (M : ℝ) ^ j * n := by rw [hm]; push_cast; ring
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have h3 : (n : ℝ) ≤ (M : ℝ) ^ j * n := le_mul_of_one_le_left hn0 hMj
      rw [hmc]
      nlinarith [hηi w]
    calc ‖algebraMap F w.Completion (f + g * (m : F)⁻¹) - t w‖
        = ‖(algebraMap F w.Completion f - t w) + algebraMap F w.Completion g * algebraMap F w.Completion ((m : F)⁻¹)‖ := by
          rw [map_add, map_mul]; ring_nf
      _ ≤ ‖algebraMap F w.Completion f - t w‖ + ‖algebraMap F w.Completion g‖ * (m : ℝ)⁻¹ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, hmw]
      _ < ηi w / 2 + ηi w / 2 := add_lt_add (hf' w) hgw
      _ = ηi w := by ring
  · have hMn : ‖((M ^ j * n : ℕ) : v.adicCompletion F)‖ < 1 := by
      rw [Nat.cast_mul, norm_mul, Nat.cast_pow, norm_pow]
      calc ‖(M : v.adicCompletion F)‖ ^ j * ‖(n : v.adicCompletion F)‖ ≤ ‖(M : v.adicCompletion F)‖ ^ j * 1 :=
            mul_le_mul_of_nonneg_left (norm_nat_le_one v n) (pow_nonneg (norm_nonneg _) _)
        _ = ‖(M : v.adicCompletion F)‖ ^ j := mul_one _
        _ ≤ ‖(M : v.adicCompletion F)‖ ^ 1 := pow_le_pow_of_le_one (norm_nonneg _) (hMv v hv).le hj1
        _ = ‖(M : v.adicCompletion F)‖ := pow_one _
        _ < 1 := hMv v hv
    have hmv : ‖(m : v.adicCompletion F)‖ = 1 := by
      rw [hm, Nat.cast_add, Nat.cast_one, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_one]; exact hMn.ne'),
        norm_one]
      exact max_eq_left hMn.le
    have hm0v : (m : v.adicCompletion F) ≠ 0 := by
      intro h; rw [h, norm_zero] at hmv; exact zero_ne_one hmv
    have he1 : ‖algebraMap F (v.adicCompletion F) ((m : F)⁻¹) - 1‖ ≤ ‖(M : v.adicCompletion F)‖ ^ j := by
      have e : algebraMap F (v.adicCompletion F) ((m : F)⁻¹) - 1 =
          -((m : v.adicCompletion F)⁻¹ * ((M ^ j * n : ℕ) : v.adicCompletion F)) := by
        rw [map_inv₀, map_natCast, hm]
        have : ((1 + M ^ j * n : ℕ) : v.adicCompletion F) ≠ 0 := by rw [← hm]; exact hm0v
        field_simp
        push_cast
        ring
      rw [e, norm_neg, norm_mul, norm_inv, hmv, inv_one, one_mul, Nat.cast_mul, norm_mul, Nat.cast_pow, norm_pow]
      calc ‖(M : v.adicCompletion F)‖ ^ j * ‖(n : v.adicCompletion F)‖ ≤ ‖(M : v.adicCompletion F)‖ ^ j * 1 :=
            mul_le_mul_of_nonneg_left (norm_nat_le_one v n) (pow_nonneg (norm_nonneg _) _)
        _ = ‖(M : v.adicCompletion F)‖ ^ j := mul_one _
    calc ‖algebraMap F (v.adicCompletion F) (f + g * (m : F)⁻¹) - s v‖
        = ‖(algebraMap F (v.adicCompletion F) (f + g) - s v) +
            algebraMap F (v.adicCompletion F) g * (algebraMap F (v.adicCompletion F) ((m : F)⁻¹) - 1)‖ := by
          rw [map_add, map_add, map_mul]; ring_nf
      _ ≤ ‖algebraMap F (v.adicCompletion F) (f + g) - s v‖ +
            ‖algebraMap F (v.adicCompletion F) g‖ * ‖(M : v.adicCompletion F)‖ ^ j := by
          refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left he1 (norm_nonneg _)
      _ < ηf v / 2 + ηf v / 2 := add_lt_add (hgS v hv) (hj v hv)
      _ = ηf v := by ring
end Formalism.IndefR.Fin.U1
