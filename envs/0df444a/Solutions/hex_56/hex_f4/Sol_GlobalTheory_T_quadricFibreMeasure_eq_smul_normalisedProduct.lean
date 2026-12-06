-- Prove2me | solution 1 for GlobalTheory.T.quadricFibreMeasure_eq_smul_normalisedProduct
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:07:05.05616+00:00
-- url     : https://prove2.me/submissions/20c8e8af-1b7b-4986-a6f1-ec754ccff13d

import Mathlib
import Definitions.hex_a7.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_QuadricFibreMeasureEqSmulNormalisedProduct
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_bc.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_QuadricFibreMeasureEqSmulNormalisedProductStatement
import Theorems.hex_d3.hex_39.Thm_Formalism_MainNotions_GlobalTheoryTheory_GenusMassVolumes_SelfDual_eq_of_test
import Theorems.hex_4f.hex_a1.Thm_GlobalTheory_CharConductor_eq_one_of_pow_near_one
import Theorems.hex_fc.hex_7f.Thm_GlobalTheory_CharConductor_exists_exponent_of_valued
import Theorems.hex_8c.hex_f2.Thm_GlobalTheory_GaugeEx_IntBasis_compact_open
import Theorems.hex_40.hex_f1.Thm_GlobalTheory_GaugeEx_IntBasis_main
import Theorems.hex_5c.hex_6a.Thm_GlobalTheory_GaugeEx_SelfDualAE_BR_add
import Theorems.hex_0d.hex_f6.Thm_GlobalTheory_GaugeEx_SelfDualAE_BR_smul
import Theorems.hex_8f.hex_12.Thm_GlobalTheory_GaugeEx_SelfDualAE_BR_test
import Theorems.hex_9c.hex_43.Thm_GlobalTheory_GaugeEx_SelfDualAE_BR_zero
import Theorems.hex_bf.hex_37.Thm_GlobalTheory_GaugeEx_SelfDualAE_coe_latGrp
import Theorems.hex_9f.hex_4b.Thm_GlobalTheory_GaugeEx_SelfDualAE_ev_incl
import Theorems.hex_ad.hex_bb.Thm_GlobalTheory_GaugeEx_SelfDualAE_ev_int
import Theorems.hex_da.hex_c3.Thm_GlobalTheory_GaugeEx_SelfDualAE_mem_latGrp
import Theorems.hex_72.hex_12.Thm_GlobalTheory_GaugeEx_SelfDualAE_psiV_add
import Theorems.hex_27.hex_68.Thm_GlobalTheory_GaugeEx_SelfDualAE_psiV_zero
import Theorems.hex_9c.hex_4c.Thm_GlobalTheory_GaugeEx_SelfDualAE_selfDual_of_lattice
import Theorems.hex_a9.hex_88.Thm_GlobalTheory_GaugeEx_SelfDualAE_trace_mul_eq
import Theorems.hex_9d.hex_f0.Thm_GlobalTheory_GaugeEx_XbetaScale_continuous_qR
import Theorems.hex_04.hex_a4.Thm_GlobalTheory_GaugeEx_XbetaScale_fib_eq_smul
import Theorems.hex_4e.hex_a6.Thm_GlobalTheory_GaugeEx_XbetaScale_units_fv
import Theorems.hex_c6.hex_20.Thm_GlobalTheory_GaugeEx_XbetaScale_units_inf
import Theorems.hex_b8.hex_6d.Thm_GlobalTheory_GaugeEx_modu_basic
import Theorems.hex_6d.hex_97.Thm_GlobalTheory_GaugeEx_nice_ainf_fv
import Theorems.hex_fd.hex_2f.Thm_GlobalTheory_GaugeEx_nice_tensor
import Theorems.hex_75.hex_cf.Thm_GlobalTheory_GaugeEx_q_and_unitary_local_components
import Theorems.hex_d8.hex_75.Thm_GlobalTheory_GaugeProdFormula_prod_modu_eq_one
import Theorems.hex_a9.hex_6c.Thm_GlobalTheory_GaugeSdMain_BR_smul
import Theorems.hex_aa.hex_42.Thm_GlobalTheory_GaugeSdMain_exists_smul_haar
import Theorems.hex_26.hex_bb.Thm_GlobalTheory_GaugeSdMain_final_prod
import Theorems.hex_e5.hex_b5.Thm_GlobalTheory_GaugeSdMain_hR_one_mulVec
import Theorems.hex_6c.hex_2c.Thm_GlobalTheory_GaugeSdMain_herm_one
import Theorems.hex_c5.hex_f7.Thm_GlobalTheory_GaugeSdMain_herm_smul
import Theorems.hex_6b.hex_a7.Thm_GlobalTheory_GaugeSdMain_lrAct_one
import Theorems.hex_a6.hex_3a.Thm_GlobalTheory_GaugeSdMain_psiInf_mul
import Theorems.hex_0e.hex_38.Thm_GlobalTheory_GaugeSdMain_psiV_mul
import Theorems.hex_d4.hex_2b.Thm_GlobalTheory_GaugeSdMain_sdR_change
import Theorems.hex_45.hex_ea.Thm_GlobalTheory_GaugeSdMain_sqrt_prod
import Theorems.hex_48.hex_b3.Thm_GlobalTheory_GaugeSdMain_tup_haar
import Theorems.hex_9a.hex_06.Thm_GlobalTheory_JR_AbsInv_exists_selfDual
import Theorems.hex_d0.hex_3d.Thm_GlobalTheory_JR_AbsInv_fourB_fourB
import Theorems.hex_8c.hex_d7.Thm_GlobalTheory_JR_exists_small_dual_lattices
import Theorems.hex_ef.hex_b7.Thm_GlobalTheory_LocalDensityCompare_null_and_exists
import Theorems.hex_22.hex_60.Thm_GlobalTheory_SelfDualFinite_BR_symm
import Theorems.hex_bd.hex_f5.Thm_GlobalTheory_SelfDualFinite_eq_zero_of_BR
import Theorems.hex_1a.hex_f9.Thm_GlobalTheory_SelfDualFinite_integral_indicator_mul
import Theorems.hex_12.hex_32.Thm_GlobalTheory_SelfDualFinite_integral_trunc
import Theorems.hex_02.hex_52.Thm_GlobalTheory_T_adelicTupleMeasure_ext_of_pureTensor_integrals
import Theorems.hex_88.hex_e7.Thm_GlobalTheory_T_existsUnique_selfDual_haar_measure_infinite_adeles
import Theorems.hex_ce.hex_cd.Thm_GlobalTheory_T_exists_fibreFamily_hermitianLength_infiniteAdeles
import Theorems.hex_83.hex_53.Thm_GlobalTheory_T_exists_ne_zero_adele_char_eq_comp_mul_totally_real
import Theorems.hex_87.hex_bd.Thm_GlobalTheory_T_exists_nontrivial_adeleChar_trivial_on_totallyReal
import Theorems.hex_3c.hex_0f.Thm_GlobalTheory_T_fibreFamily_hermitian_quadratic_form_at_unit_props
import Theorems.hex_ee.hex_c9.Thm_GlobalTheory_T_localComponents_nontrivial_adelic_character
import Theorems.hex_32.hex_f7.Thm_GlobalTheory_T_product_formula_haarModulus_cmField_element
import Theorems.hex_c1.hex_98.Thm_GlobalTheory_T_restrictedProductMeasure_basic_properties
import Theorems.hex_49.hex_78.Thm_GlobalTheory_T_restrictedProduct_integral_pureTensor_eq_prod
import Theorems.hex_82.hex_d4.Thm_GlobalTheory_T_restrictedProduct_measure_smul_factors_eq_smul
import Theorems.hex_77.hex_0d.Thm_GlobalTheory_T_selfDual_sqrt_smul_comp_of_invariant
import Theorems.hex_84.hex_6f.Thm_GlobalTheory_T_vectorTupleProductMeasure_two_sided_action
import Theorems.hex_74.hex_d1.Thm_P2M_GlobalTheory_GaugeSdMain_hR_one_mulVec__a7868db3fd4d
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
namespace GlobalTheory.AdelicU
open scoped TensorProduct NNReal
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapU mapH extH diagH)
open GlobalTheory.AutFunCompare (HA_ext mapH_extH_self mapH_extH_zero continuous_mapH continuous_extH evW sgW sgW_mul)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
end GlobalTheory.AdelicU
end
end
section
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx Filter
open scoped TensorProduct NNReal ENNReal
namespace GlobalTheory.SelfDualFinite
section Abstract
variable {V : Type} [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [MeasurableSpace V] [BorelSpace V]
variable [T2Space V] [LocallyCompactSpace V] [SecondCountableTopology V]
theorem existsUnique_selfDual (B : V → V → ℂ)
    (hB : Continuous (fun p : V × V => B p.1 p.2)) (hs : ∀ x y, B x y = B y x)
    (ha : ∀ x x' y, B (x + x') y = B x y * B x' y) (h0 : ∀ y, B 0 y = 1) (hn : ∀ x y, ‖B x y‖ = 1)
    (H : ∀ U ∈ 𝓝 (0 : V), ∃ M N : AddSubgroup V, (M : Set V) ⊆ U ∧ IsOpen (M : Set V) ∧ IsCompact (M : Set V) ∧
      IsOpen (N : Set V) ∧ IsCompact (N : Set V) ∧ (∀ y, y ∈ N ↔ ∀ x ∈ M, B x y = 1) ∧
      (∀ x, x ∈ M ↔ ∀ y ∈ N, B x y = 1)) : ∃! μ : Measure V, SelfDual μ B := by
  classical
  obtain ⟨μ, hμ, hinv⟩ := GlobalTheory.JR.AbsInv.exists_selfDual B hB hs ha H
  have hsd : SelfDual μ B := by
    refine ⟨hμ, fun Φ hc hk hI z => ?_⟩
    obtain ⟨U, hU⟩ := (𝓝 (0 : V)).exists_antitone_basis
    choose M N hMU hMo hMc hNo hNc hN hM using fun k => H (U k) (hU.mem k)
    have hvol : ∀ k, μ.real (N k) * μ.real (M k) = 1 := by
      intro k
      have hcl : IsClopen (M k : Set V) := ⟨(hMc k).isClosed, hMo k⟩
      have hχc : Continuous ((M k : Set V).indicator (fun _ => (1 : ℂ))) :=
        hcl.continuous_indicator continuous_const
      have hχs : HasCompactSupport ((M k : Set V).indicator (fun _ => (1 : ℂ))) :=
        HasCompactSupport.intro (hMc k) fun x hx => by simp [hx]
      have hlc : IsLocallyConstant ((M k : Set V).indicator (fun _ => (1 : ℂ))) := by
        refine (IsLocallyConstant.iff_eventually_eq _).mpr fun x => ?_
        by_cases hx : x ∈ (M k : Set V)
        · filter_upwards [hcl.isOpen.mem_nhds hx] with y hy
          rw [Set.indicator_of_mem hy, Set.indicator_of_mem hx]
        · filter_upwards [hcl.isClosed.isOpen_compl.mem_nhds hx] with y hy
          rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hx]
      have e1 := hinv _ ⟨hlc, hχs⟩ 0
      rw [GlobalTheory.JR.AbsInv.fourB_fourB μ B hB hs ha (M k) (N k) (hMo k) (hNo k) (hNc k) (hN k) (hM k) _ hχc hχs
        (fun x m hm => ?_)] at e1
      · simp only [neg_zero, Set.indicator_of_mem (show (0 : V) ∈ (M k : Set V) from (M k).zero_mem),
          mul_one] at e1
        rw [mul_comm]; exact_mod_cast e1
      · by_cases hx : x ∈ M k
        · simp [hx, (M k).add_mem hx hm]
        · have : x + m ∉ M k := fun h => hx (by simpa using (M k).sub_mem h hm)
          simp [hx, this]
    have hBc : ∀ y, Continuous fun x => B x y := fun y =>
      hB.comp (f := fun x : V => (x, y)) (by fun_prop)
    have hev : ∀ y, ∀ᶠ k in atTop, y ∈ N k := by
      intro y
      have : {x | ‖B x y - 1‖ < 1 / 2} ∈ 𝓝 (0 : V) :=
        (isOpen_lt ((hBc y).sub continuous_const).norm continuous_const).mem_nhds (by simp [h0])
      filter_upwards [hU.eventually_subset this] with k hk
      refine (hN k y).2 fun x hx => GlobalTheory.CharConductor.eq_one_of_pow_near_one fun n => ?_
      have e : B x y ^ n = B (n • x) y := by
        induction n with
        | zero => simp [h0]
        | succ n ih => rw [pow_succ, ih, succ_nsmul, ha]
      rw [e]
      exact hk (hMU k ((M k).nsmul_mem hx n))
    have t1 : Tendsto (fun k => ∫ y, (N k : Set V).indicator (fun _ => (1 : ℂ)) y *
        ((∫ x, Φ x * B x y ∂μ) * B y z) ∂μ) atTop (𝓝 (∫ y, (∫ x, Φ x * B x y ∂μ) * B y z ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence (fun y => ‖∫ x, Φ x * B x y ∂μ‖) (fun k => ?_) hI.norm
        (fun k => ae_of_all _ fun y => ?_) (ae_of_all _ fun y => ?_)
      · exact (aestronglyMeasurable_const.indicator (hNo k).measurableSet).mul
          (hI.1.mul (hBc z).aestronglyMeasurable)
      · by_cases hy : y ∈ (N k : Set V) <;> simp [hy, hn]
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [hev y] with k hk
        rw [Set.indicator_of_mem (by exact hk), one_mul]
    have t2 : Tendsto (fun k => (μ.real (N k) : ℂ) * ∫ x in M k, Φ (x - z) ∂μ) atTop (𝓝 (Φ (-z))) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hc' : Continuous fun x => Φ (x - z) := hc.comp (by fun_prop)
      have : {x | ‖Φ (x - z) - Φ (-z)‖ < ε / 2} ∈ 𝓝 (0 : V) :=
        (isOpen_lt (hc'.sub continuous_const).norm continuous_const).mem_nhds (by simp [hε])
      filter_upwards [hU.eventually_subset this] with k hk
      have hv : (μ.real (N k) : ℂ) * (μ.real (M k) : ℂ) = 1 := by exact_mod_cast hvol k
      have e : (μ.real (N k) : ℂ) * ∫ x in M k, Φ (x - z) ∂μ - Φ (-z) =
          (μ.real (N k) : ℂ) * ∫ x in M k, (Φ (x - z) - Φ (-z)) ∂μ := by
        rw [integral_sub (hc'.continuousOn.integrableOn_compact (hMc k))
          (continuousOn_const.integrableOn_compact (hMc k)), setIntegral_const, Complex.real_smul, mul_sub,
          ← mul_assoc, hv, one_mul]
      have b := norm_setIntegral_le_of_norm_le_const (μ := μ) (f := fun x => Φ (x - z) - Φ (-z))
        (hMc k).measure_lt_top (fun x hx => le_of_lt (hk (hMU k hx)))
      rw [dist_eq_norm, e, norm_mul, Complex.norm_real, Real.norm_of_nonneg measureReal_nonneg]
      calc _ ≤ μ.real (N k) * (ε / 2 * μ.real (M k)) := mul_le_mul_of_nonneg_left b measureReal_nonneg
        _ = ε / 2 := by rw [mul_left_comm, hvol, mul_one]
        _ < ε := by linarith
    refine tendsto_nhds_unique t1 (t2.congr fun k => ?_)
    exact (integral_trunc μ B hB hs ha (M k) (N k) (hMo k) (hNo k) (hNc k) (hM k) Φ hc hk z).symm
  refine ⟨μ, hsd, fun ν hν => ?_⟩
  obtain ⟨M, N, -, hMo, hMc, hNo, hNc, hN, -⟩ := H Set.univ univ_mem
  refine hsd.eq_of_test hν ((M : Set V).indicator (fun _ => (1 : ℂ)))
    (IsClopen.continuous_indicator ⟨hMc.isClosed, hMo⟩ continuous_const)
    (HasCompactSupport.intro hMc fun x hx => by simp [hx]) ?_ 0 (by simp)
  simp only [integral_indicator_mul μ B ha M N hMo hN]
  exact (integrable_indicator_iff hNo.measurableSet).2 (continuousOn_const.integrableOn_compact hNc)
end Abstract
end GlobalTheory.SelfDualFinite
end
section
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx Filter
open scoped TensorProduct NNReal ENNReal
namespace GlobalTheory.SelfDualFinite
section Local
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
theorem existsUnique_of_bilin (ψ : AddChar (Fv F v) ℂ) (hψ : Continuous ψ) (hu : ∀ t, ‖ψ t‖ = 1)
    (hne : ∃ t, ψ t ≠ 1) (V : Type) [AddCommGroup V] [Module (Fv F v) V] [Module.Finite (Fv F v) V]
    [TopologicalSpace V] [IsModuleTopology (Fv F v) V] [IsTopologicalAddGroup V] [T2Space V]
    [LocallyCompactSpace V] [SecondCountableTopology V] [MeasurableSpace V] [BorelSpace V]
    (β : LinearMap.BilinForm (Fv F v) V) (hs : ∀ x y, β x y = β y x) (hn : ∀ x, (∀ y, β x y = 0) → x = 0) :
    ∃! μ : Measure V, SelfDual μ (fun x y => ψ (β x y)) := by
  letI : NontriviallyNormedField (Fv F v) :=
    Valued.toNontriviallyNormedField (Fv F v) (WithZero (Multiplicative ℤ))
  haveI : IsUltrametricDist (Fv F v) := inferInstance
  obtain ⟨n, hc⟩ := GlobalTheory.CharConductor.exists_exponent_of_valued ψ hψ hne
  obtain ⟨c, hcv⟩ := HeightOneSpectrum.valuedAdicCompletion_surjective F v (WithZero.exp n)
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact WithZero.exp_ne_zero (hcv.symm.trans (map_zero _))
  have hstd : GlobalTheory.JR.IsStdChar (ψ.mulShift c) := by
    constructor
    · intro x hx
      exact (hc c).2 hcv.le x (Valued.toNormedField.norm_le_one_iff.1 hx)
    · obtain ⟨t, ht⟩ := HeightOneSpectrum.valuedAdicCompletion_surjective F v (WithZero.exp 1)
      have h1 : ¬ ∀ s : Fv F v, Valued.v s ≤ (1 : WithZero (Multiplicative ℤ)) → ψ (c * t * s) = 1 := by
        rw [hc, map_mul, hcv, ht, ← WithZero.exp_add, WithZero.exp_le_exp]
        omega
      push Not at h1
      obtain ⟨s, hs1, hs2⟩ := h1
      refine ⟨t * s, by rwa [AddChar.mulShift_apply, ← mul_assoc], fun y hy => ?_⟩
      rw [Valued.toNormedField.norm_lt_one_iff] at hy
      rw [Valued.toNormedField.norm_le_one_iff, mul_right_comm, map_mul]
      refine mul_le_one' ?_ hs1
      rw [map_mul, ht]
      rcases eq_or_ne (Valued.v y : WithZero (Multiplicative ℤ)) 0 with h | h
      · simp [h]
      · rw [← WithZero.exp_log h, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hy
        rw [← WithZero.exp_log h, ← WithZero.exp_add, ← WithZero.exp_zero, WithZero.exp_le_exp]
        omega
  have hn' : ∀ x, (∀ y, (c⁻¹ • β) x y = 0) → x = 0 := fun x h => hn x fun y => by
    simpa [hc0] using h y
  have hs' : ∀ x y, (c⁻¹ • β) x y = (c⁻¹ • β) y x := fun x y => by simp [hs x y]
  have key := GlobalTheory.JR.exists_small_dual_lattices (Fv F v) _ hstd V (c⁻¹ • β) ⟨hs'⟩
    ⟨hn', fun y h => hn' y fun x => (hs' y x).trans (h x)⟩
  have e : ∀ x y, ψ.mulShift c ((c⁻¹ • β) x y) = ψ (β x y) := fun x y => by
    simp [AddChar.mulShift_apply, hc0]
  simp only [e] at key
  exact existsUnique_selfDual _ key.1 (fun x y => by rw [hs]) (fun x x' y => by simp [AddChar.map_add_eq_mul])
    (fun y => by simp) (fun x y => hu _) key.2
end Local
end GlobalTheory.SelfDualFinite
end
section
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx Filter
open scoped TensorProduct NNReal ENNReal
namespace GlobalTheory.SelfDualFinite
theorem existsUnique_selfDual_finite : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ ψ : AddChar (AF F) ℂ, IsCharAF F ψ → ∀ v : HeightOneSpectrum (𝓞 F), (∃! ν, SdR (Fv F v) (psiV F ψ v) ν) ∧ ∀ (M : ℕ) (J : Matrix (Fin M) (Fin M) E), IsHermND σ J → ∃! μ, SdW F E σ M J (Fv F v) (psiV F ψ v) 1 μ := by
  intro F E _ _ _ _ _ σ h ψ hψ v
  haveI := h.1
  let χ : AddChar (Fv F v) ℂ := ψ.compAddMonoidHom
    ((AddMonoidHom.inr (Ainf F) (Af F)).comp (GlobalTheory.AdelicU.singleFin v).toAddMonoidHom)
  have hc : Continuous χ :=
    hψ.1.comp (Continuous.prodMk continuous_const (GlobalTheory.AdelicU.continuous_singleFin v))
  have hu : ∀ t, ‖χ t‖ = 1 := fun t => hψ.2.1 _
  have hne : ∃ t, χ t ≠ 1 := (GlobalTheory.T.localComponents_nontrivial_adelic_character F ψ hψ).1 v
  refine ⟨existsUnique_of_bilin v χ hc hu hne (Fv F v) (LinearMap.mul _ _) (fun x y => mul_comm x y)
    (fun x hx => by simpa using hx 1), fun M J hJ => ?_⟩
  exact existsUnique_of_bilin v χ hc hu hne _ (bilin (Fv F v) σ J 1) (BR_symm _ h hJ) (eq_zero_of_BR _ h hJ)
end GlobalTheory.SelfDualFinite
end
section
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx
open scoped TensorProduct NNReal ENNReal
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.existsUnique_selfDual_measures_finitePlace : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ ψ : AddChar (AF F) ℂ, IsCharAF F ψ → ∀ v : HeightOneSpectrum (𝓞 F), (∃! ν, SdR (Fv F v) (psiV F ψ v) ν) ∧ ∀ (M : ℕ) (J : Matrix (Fin M) (Fin M) E), IsHermND σ J → ∃! μ, SdW F E σ M J (Fv F v) (psiV F ψ v) 1 μ := by
  first | exact @GlobalTheory.SelfDualFinite.existsUnique_selfDual_finite | exact GlobalTheory.SelfDualFinite.existsUnique_selfDual_finite | (intros; apply GlobalTheory.SelfDualFinite.existsUnique_selfDual_finite <;> assumption)
end
section
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx
open scoped TensorProduct NNReal ENNReal
noncomputable section
namespace GlobalTheory.GaugeSdMain
theorem sdW_change (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E) (R : Type) [CommRing R] [Algebra F R] [TopologicalSpace R] [IsTopologicalRing R]
    [T2Space R] [LocallyCompactSpace R] [SecondCountableTopology R] [MeasurableSpace R] [BorelSpace R]
    (hR : Nice R) (ψ0 ψ : R → ℂ) (a : F) (ha : a ≠ 0) (h : ∀ x, ψ x = ψ0 (algebraMap F R a * x))
    (M : ℕ) (J : Matrix (Fin M) (Fin M) E) (hJ : IsHermND σ J)
    (lam : Measure (R ⊗[F] E)) (hl : lam.IsAddHaarMeasure) (r : ℝ≥0)
    (hμ : SdW F E σ M 1 R ψ0 1 (r • tupMeas lam 1 M)) :
    SdW F E σ M J R ψ 1
      (NNReal.sqrt (modu (R ⊗[F] E) (inclR R (a • J).det)) • r • tupMeas lam 1 M) := by
  have hJ' := herm_smul σ J hJ a ha
  obtain ⟨h1, h2, -⟩ := GlobalTheory.GaugeEx.nice_tensor F E R hR
  have hdet : (JR (F := F) R (a • J)).det = inclR R (a • J).det := by
    rw [RingHom.map_det]; rfl
  have hu : IsUnit (JR (F := F) R (a • J)).det := by
    rw [hdet]; exact (Ne.isUnit hJ'.2).map _
  have hm := GlobalTheory.T.vectorTupleProductMeasure_two_sided_action (R ⊗[F] E) h1 h2 lam hl 1 M (JR R (a • J)) 1 hu (by simp)
  obtain ⟨hb, -, hone, -⟩ := GlobalTheory.GaugeEx.modu_basic (R ⊗[F] E)
  have hT : lrAct (JR (F := F) R (a • J)) (1 : Matrix (Fin 1) (Fin 1) _) = actHomeo (n := 1) _ hu := by
    funext X; rw [lrAct_one]; rfl
  rw [Matrix.det_one, hone, one_pow, pow_one, mul_one, hT, hdet] at hm
  have hpos := (hb _ hu).1
  rw [hdet] at hpos
  have h3 := GlobalTheory.T.selfDual_sqrt_smul_comp_of_invariant _ (r • tupMeas lam 1 M) (fun X Y => ψ0 (BR R σ 1 X Y)) (actHomeo (n := 1) _ hu)
    _ hpos.ne' (by rw [Measure.map_smul, smul_comm, ← hm]) (fun X Y => by
      show ψ0 (BR R σ 1 X fun c => (JR R (a • J)).mulVec (Y c)) =
        ψ0 (BR R σ 1 (fun c => (JR R (a • J)).mulVec (X c)) Y)
      simp only [BR, hR_one_mulVec, hR_one_mulVec' R σ _ hJ'.1]) hμ
  have h4 : (fun X Y : Fin 1 → Fin M → R ⊗[F] E => ψ (BR R σ J X Y)) =
      fun X Y => ψ0 (BR R σ 1 X (actHomeo (n := 1) _ hu Y)) := by
    funext X Y
    show _ = ψ0 (BR R σ 1 X fun c => (JR R (a • J)).mulVec (Y c))
    rw [h, ← BR_smul]
    simp only [BR, hR_one_mulVec]
  unfold SdW
  rw [h4]
  exact h3
end GlobalTheory.GaugeSdMain
end
end
section
noncomputable section
namespace GlobalTheory.GaugeEx.IntBasis
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx
open scoped TensorProduct NNReal ENNReal
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]
variable {d : ℕ} (b : Module.Basis (Fin d) F E) (v : HeightOneSpectrum (𝓞 F))
variable {d : ℕ} (b : Module.Basis (Fin d) F E) (v : HeightOneSpectrum (𝓞 F))
private theorem mem_intV_iff_basis_repr_mem_integers (y : _root_.Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Fv F v ⊗[F] E) :
    y ∈ _root_.GlobalTheory.GaugeEx.intV b v ↔
      ∀ k, (Algebra.TensorProduct.basis (_root_.Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Fv F v) b).repr y k ∈
        v.adicCompletionIntegers F := by
  unfold _root_.GlobalTheory.GaugeEx.intV
  rfl
end GlobalTheory.GaugeEx.IntBasis
end
end
section
noncomputable section
namespace GlobalTheory.GaugeEx.IntBasis
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx
open scoped TensorProduct NNReal ENNReal
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]
variable {d : ℕ} (b : Module.Basis (Fin d) F E) (v : HeightOneSpectrum (𝓞 F))
variable {d : ℕ} (b : Module.Basis (Fin d) F E) (v : HeightOneSpectrum (𝓞 F))
theorem _root_.GlobalTheory.GaugeEx.IntBasis.sum_mem' {ι : Type} (s : Finset ι)
    (f : ι → _root_.Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Fv F v ⊗[F] E) (hf : ∀ i ∈ s, f i ∈ _root_.GlobalTheory.GaugeEx.intV b v) :
    ∑ i ∈ s, f i ∈ _root_.GlobalTheory.GaugeEx.intV b v := by
  rw [mem_intV_iff_basis_repr_mem_integers]
  intro k
  rw [map_sum, Finsupp.finset_sum_apply]
  exact sum_mem fun i hi => (mem_intV_iff_basis_repr_mem_integers b v (f i)).1 (hf i hi) k
end GlobalTheory.GaugeEx.IntBasis
end
end
section
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx
open scoped TensorProduct NNReal ENNReal
namespace GlobalTheory.GaugeEx.SelfDualAE
section Alg
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {d : ℕ} (b : Module.Basis (Fin d) F E)
variable (σ : E →ₐ[F] E) {M : ℕ} (J : Matrix (Fin M) (Fin M) E)
theorem ev_dual (hJ : J.det ≠ 0) : ∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite,
    ∀ Y, (∀ X ∈ latGrp b v 1 M, BR (Fv F v) σ J X Y ∈ v.adicCompletionIntegers F) ↔
      Y ∈ latGrp b v 1 M := by
  choose x hx using fun j k => BR_test b σ J hJ j k
  have h1 := (GlobalTheory.GaugeEx.IntBasis.main F E σ d b).2.1
  have h2 : ∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite,
      ∀ j k i, inclR (Fv F v) (x j k i) ∈ intV b v := by
    simp only [Filter.eventually_all]; intro j k i; exact ev_incl b (x j k i)
  have h3 : ∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite,
      ∀ i j, inclR (Fv F v) (J i j) ∈ intV b v := by
    simp only [Filter.eventually_all]; intro i j; exact ev_incl b (J i j)
  have h4 : ∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite,
      ∀ k, algebraMap F (Fv F v) (Algebra.trace F E (1 * b k)) ∈ v.adicCompletionIntegers F := by
    simp only [Filter.eventually_all]; intro k; exact ev_int F _
  filter_upwards [h1, h2, h3, h4] with v hv1 hv2 hv3 hv4
  obtain ⟨hone, hmul, hsig⟩ := hv1
  intro Y
  constructor
  · intro h
    rw [mem_latGrp]
    intro a j k
    have ha : a = 0 := Subsingleton.elim _ _
    subst ha
    have hX : (fun (_ : Fin 1) i => inclR (Fv F v) (x j k i)) ∈ latGrp b v 1 M :=
      (mem_latGrp b v 1 M _).2 fun _ i => hv2 j k i
    have := h _ hX
    rw [hx j k (Fv F v) Y] at this
    exact this
  · intro hY X hX
    rw [mem_latGrp] at hX hY
    have key : ∀ y ∈ intV b v,
        Algebra.trace (Fv F v) (Fv F v ⊗[F] E) y ∈ v.adicCompletionIntegers F := by
      intro y hy
      have := trace_mul_eq b (Fv F v) 1 y
      rw [map_one, one_mul] at this
      rw [this]
      exact sum_mem fun k _ => mul_mem (hy k) (hv4 k)
    unfold BR
    refine sum_mem fun a _ => key _ ?_
    unfold hR Formalism.UG.hform
    refine GlobalTheory.GaugeEx.IntBasis.sum_mem' b v _ _ fun i _ =>
      GlobalTheory.GaugeEx.IntBasis.sum_mem' b v _ _ fun j _ => ?_
    exact hmul _ (hmul _ (hsig _ (hX a i)) _ (hv3 i j)) _ (hY a j)
end Alg
end GlobalTheory.GaugeEx.SelfDualAE
end
end
section
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx
open scoped TensorProduct NNReal ENNReal
namespace GlobalTheory.GaugeEx.SelfDualAE
theorem main : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (d : ℕ) (b : Module.Basis (Fin d) F E) (s : StdMeas b) (ψ : AddChar (AF F) ℂ), IsCharAF F ψ → ∀ (M : ℕ) (J : Matrix (Fin M) (Fin M) E), IsHermND σ J → ∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite, SdR (Fv F v) (psiV F ψ v) (s.nuV v) ∧ SdW F E σ M J (Fv F v) (psiV F ψ v) 1 (tupMeas (s.lamV v) 1 M) := by
  intro F E _ _ _ _ _ σ hCM d b s ψ hψ M J hJ
  haveI : IsTotallyReal F := hCM.1
  haveI : FiniteDimensional F E := Module.finite_of_finrank_pos (by rw [hCM.2.2.1]; norm_num)
  obtain ⟨-, hloc, -⟩ := GlobalTheory.T.localComponents_nontrivial_adelic_character F ψ hψ
  have hex := GlobalTheory.T.existsUnique_selfDual_measures_finitePlace F E σ hCM ψ hψ
  filter_upwards [hloc, ev_dual b σ J hJ.2] with v hv hdv
  refine ⟨?_, ?_⟩
  · obtain ⟨ν0, hν0, -⟩ := (hex v).1
    have hc : IsCompact ((v.adicCompletionIntegers F : Set (Fv F v))) := by
      have he : ((v.adicCompletionIntegers F : Set (Fv F v))) = Metric.closedBall 0 1 := by
        ext y
        simp [Valued.toNormedField.norm_le_one_iff, HeightOneSpectrum.mem_adicCompletionIntegers]
      rw [he]
      exact isCompact_closedBall 0 1
    refine selfDual_of_lattice hν0 (s.haar_nuV v) (v.adicCompletionIntegers F).toSubring.toAddSubgroup
      hc (Valued.isOpen_valuationSubring _) ?_ ?_ ?_ (s.nuV_int v)
    · intro x x' y
      show psiV F ψ v ((x + x') * y) = psiV F ψ v (x * y) * psiV F ψ v (x' * y)
      rw [add_mul, psiV_add]
    · intro y
      show psiV F ψ v (y * 0) = 1
      rw [mul_zero, psiV_zero]
    · intro y
      have hvy := hv y
      constructor
      · intro h
        apply hvy.1
        intro t ht
        rw [mul_comm]
        exact h t ht
      · intro h t ht
        rw [mul_comm]
        exact hvy.2 h t ht
  · obtain ⟨μ0, hμ0, -⟩ := (hex v).2 M J hJ
    haveI := s.haar_lamV v
    haveI hsf : SigmaFinite (s.lamV v) := by infer_instance
    haveI hH1 : (Measure.pi fun _ : Fin M => s.lamV v).IsAddHaarMeasure := by infer_instance
    haveI : SigmaFinite (Measure.pi fun _ : Fin M => s.lamV v) := by infer_instance
    have hH : (tupMeas (s.lamV v) 1 M).IsAddHaarMeasure := by
      unfold tupMeas; infer_instance
    have hsm : ∀ t ∈ v.adicCompletionIntegers F, ∀ X ∈ latGrp b v 1 M, t • X ∈ latGrp b v 1 M := by
      intro t ht X hX
      rw [mem_latGrp] at hX ⊢
      intro a i k
      have := hX a i k
      simp only [Pi.smul_apply, map_smul, Finsupp.smul_apply, smul_eq_mul]
      exact mul_mem ht this
    refine selfDual_of_lattice hμ0 hH (latGrp b v 1 M) ?_ ?_ ?_ ?_ ?_ ?_
    · rw [coe_latGrp]
      exact isCompact_univ_pi fun _ => isCompact_univ_pi fun _ =>
        (GlobalTheory.GaugeEx.IntBasis.compact_open b v).1
    · rw [coe_latGrp]
      exact isOpen_set_pi Set.finite_univ fun _ _ => isOpen_set_pi Set.finite_univ fun _ _ =>
        (GlobalTheory.GaugeEx.IntBasis.compact_open b v).2
    · intro X X' Y
      show psiV F ψ v (BR (Fv F v) σ J (X + X') Y) =
        psiV F ψ v (BR (Fv F v) σ J X Y) * psiV F ψ v (BR (Fv F v) σ J X' Y)
      rw [BR_add, psiV_add]
    · intro Y
      show psiV F ψ v (BR (Fv F v) σ J Y 0) = 1
      rw [BR_zero, psiV_zero]
    · intro Y
      show (∀ X ∈ latGrp b v 1 M, psiV F ψ v (BR (Fv F v) σ J X Y) = 1) ↔ Y ∈ latGrp b v 1 M
      rw [← hdv Y]
      constructor
      · intro h X hX
        rw [← hv]
        intro t ht
        rw [← BR_smul]
        exact h _ (hsm t ht X hX)
      · intro h X hX
        have := (hv _).2 (h X hX) 1 (one_mem _)
        simpa using this
    · unfold tupMeas
      rw [coe_latGrp, Measure.pi_pi]
      simp [Measure.pi_pi, s.lamV_int v]
end GlobalTheory.GaugeEx.SelfDualAE
end
end
section
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx
open scoped TensorProduct NNReal ENNReal
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.eventually_normalizedLocalHaar_selfDual : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (d : ℕ) (b : Module.Basis (Fin d) F E) (s : StdMeas b) (ψ : AddChar (AF F) ℂ), IsCharAF F ψ → ∀ (M : ℕ) (J : Matrix (Fin M) (Fin M) E), IsHermND σ J → ∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite, SdR (Fv F v) (psiV F ψ v) (s.nuV v) ∧ SdW F E σ M J (Fv F v) (psiV F ψ v) 1 (tupMeas (s.lamV v) 1 M) := by
  first | exact @GlobalTheory.GaugeEx.SelfDualAE.main | exact GlobalTheory.GaugeEx.SelfDualAE.main | (intros; apply GlobalTheory.GaugeEx.SelfDualAE.main <;> assumption)
end
section
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx
open scoped TensorProduct NNReal ENNReal
noncomputable section
namespace GlobalTheory.GaugeSdMain
theorem selfDual_const : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (d : ℕ) (b : Module.Basis (Fin d) F E) (s : StdMeas b) (M : ℕ), ∃ κ : ℝ≥0, κ ≠ 0 ∧ ∀ (ψ : AddChar (AF F) ℂ) (J : Matrix (Fin M) (Fin M) E), IsCharAF F ψ → IsHermND σ J → ∀ (μi : Measure (Fin 1 → Fin M → Ainf F ⊗[F] E)) (νi : Measure (Ainf F)) (μv : ∀ v : HeightOneSpectrum (𝓞 F), Measure (Fin 1 → Fin M → Fv F v ⊗[F] E)) (νv : ∀ v : HeightOneSpectrum (𝓞 F), Measure (Fv F v)), SdW F E σ M J (Ainf F) (psiInf F ψ) 1 μi → SdR (Ainf F) (psiInf F ψ) νi → (∀ v, SdW F E σ M J (Fv F v) (psiV F ψ v) 1 (μv v)) → (∀ v, SdR (Fv F v) (psiV F ψ v) (νv v)) → ∃ (ri ti : ℝ≥0) (r t : HeightOneSpectrum (𝓞 F) → ℝ≥0), μi = ri • tupMeas s.lamI 1 M ∧ νi = ti • s.nuI ∧ (∀ v, μv v = r v • tupMeas (s.lamV v) 1 M) ∧ (∀ v, νv v = t v • s.nuV v) ∧ ri ≠ 0 ∧ ti ≠ 0 ∧ (∀ v, r v ≠ 0) ∧ (∀ v, t v ≠ 0) ∧ (Function.mulSupport fun v => r v / t v).Finite ∧ ri / ti * ∏ᶠ v, r v / t v = κ := by
  intro F E _ _ _ _ _ σ hCM d b s M
  haveI : IsTotallyReal F := hCM.1
  obtain ⟨ψ0, hψ0⟩ := GlobalTheory.T.exists_nontrivial_adeleChar_trivial_on_totallyReal F
  have h1 := herm_one σ M
  obtain ⟨⟨ν0i, hν0i, -⟩, hWi⟩ := GlobalTheory.T.existsUnique_selfDual_haar_measure_infinite_adeles F E σ hCM ψ0 hψ0
  obtain ⟨μ0i, hμ0i, -⟩ := hWi M 1 h1
  obtain ⟨ri, hri, eri, -⟩ := exists_smul_haar μ0i _ hμ0i.1 (tup_haar s.lamI s.haar_lamI 1 M)
  obtain ⟨ti, hti, eti, -⟩ := exists_smul_haar ν0i _ hν0i.1 s.haar_nuI
  have hr : ∀ v : HeightOneSpectrum (𝓞 F), ∃ c : ℝ≥0, c ≠ 0 ∧
      SdW F E σ M 1 (Fv F v) (psiV F ψ0 v) 1 (c • tupMeas (s.lamV v) 1 M) ∧
      (SdW F E σ M 1 (Fv F v) (psiV F ψ0 v) 1 (tupMeas (s.lamV v) 1 M) → c = 1) := by
    intro v
    obtain ⟨μ, hμ, hu⟩ := (GlobalTheory.T.existsUnique_selfDual_measures_finitePlace F E σ hCM ψ0 hψ0 v).2 M 1 h1
    obtain ⟨c, hc, ec, h⟩ := exists_smul_haar μ _ hμ.1 (tup_haar (s.lamV v) (s.haar_lamV v) 1 M)
    exact ⟨c, hc, ec ▸ hμ, fun h' => h (hu _ h').symm⟩
  have ht : ∀ v : HeightOneSpectrum (𝓞 F), ∃ c : ℝ≥0, c ≠ 0 ∧
      SdR (Fv F v) (psiV F ψ0 v) (c • s.nuV v) ∧ (SdR (Fv F v) (psiV F ψ0 v) (s.nuV v) → c = 1) := by
    intro v
    obtain ⟨μ, hμ, hu⟩ := (GlobalTheory.T.existsUnique_selfDual_measures_finitePlace F E σ hCM ψ0 hψ0 v).1
    obtain ⟨c, hc, ec, h⟩ := exists_smul_haar μ _ hμ.1 (s.haar_nuV v)
    exact ⟨c, hc, ec ▸ hμ, fun h' => h (hu _ h').symm⟩
  choose r hr0 hrs hr1 using hr
  choose t ht0 hts ht1 using ht
  rw [eri] at hμ0i
  rw [eti] at hν0i
  have hfin : (Function.mulSupport fun v => r v / t v).Finite := by
    have := Filter.eventually_cofinite.1 (GlobalTheory.T.eventually_normalizedLocalHaar_selfDual F E σ hCM d b s ψ0 hψ0 M 1 h1)
    refine this.subset fun v hv h => hv ?_
    show r v / t v = 1
    rw [hr1 v h.2, ht1 v h.1, div_one]
  refine ⟨ri / ti * ∏ᶠ v, r v / t v, mul_ne_zero (div_ne_zero hri hti) ?_, ?_⟩
  · exact finprod_induction (fun x : ℝ≥0 => x ≠ 0) one_ne_zero (fun _ _ => mul_ne_zero)
      fun v => div_ne_zero (hr0 v) (ht0 v)
  intro ψ J hψ hJ μi νi μv νv hμi hνi hμv hνv
  obtain ⟨a, ha, hψa⟩ := GlobalTheory.T.exists_ne_zero_adele_char_eq_comp_mul_totally_real F ψ0 ψ hψ0 hψ
  have hJ' := herm_smul σ J hJ a ha
  obtain ⟨hNi, hNv⟩ := GlobalTheory.GaugeEx.nice_ainf_fv F
  obtain ⟨hB, hB1⟩ := GlobalTheory.GaugeProdFormula.prod_modu_eq_one F a ha
  obtain ⟨hA, hA1⟩ := GlobalTheory.T.product_formula_haarModulus_cmField_element F E σ hCM _ hJ'.2
  obtain ⟨hB', hB1'⟩ := sqrt_prod _ _ hB hB1
  obtain ⟨hA', hA1'⟩ := sqrt_prod _ _ hA hA1
  obtain ⟨hf, he⟩ := final_prod _ _ r t _ _ ri ti hA' hB' hfin hA1' hB1'
  refine ⟨_, _, _, _, ?_, ?_, fun v => ?_, fun v => ?_, ?_, ?_, fun v => ?_, fun v => ?_, hf, he⟩
  · rw [mul_smul]
    exact ((GlobalTheory.T.existsUnique_selfDual_haar_measure_infinite_adeles F E σ hCM ψ hψ).2 M J hJ).unique hμi
      (sdW_change F E σ _ hNi _ _ a ha (psiInf_mul F ψ0 ψ a hψa) M J hJ _ s.haar_lamI ri hμ0i)
  · rw [mul_smul]
    exact (GlobalTheory.T.existsUnique_selfDual_haar_measure_infinite_adeles F E σ hCM ψ hψ).1.unique hνi
      (sdR_change _ _ _ _ ((Ne.isUnit ha).map _) (psiInf_mul F ψ0 ψ a hψa) _ hν0i)
  · rw [mul_smul]
    exact ((GlobalTheory.T.existsUnique_selfDual_measures_finitePlace F E σ hCM ψ hψ v).2 M J hJ).unique (hμv v)
      (sdW_change F E σ _ (hNv v) _ _ a ha (psiV_mul F ψ0 ψ a hψa v) M J hJ _ (s.haar_lamV v) _ (hrs v))
  · rw [mul_smul]
    exact (GlobalTheory.T.existsUnique_selfDual_measures_finitePlace F E σ hCM ψ hψ v).1.unique (hνv v)
      (sdR_change _ _ _ _ ((Ne.isUnit ha).map _) (psiV_mul F ψ0 ψ a hψa v) _ (hts v))
  · exact mul_ne_zero (left_ne_zero_of_mul_eq_one hA1') hri
  · exact mul_ne_zero (left_ne_zero_of_mul_eq_one hB1') hti
  · refine mul_ne_zero ?_ (hr0 v)
    rw [Ne, NNReal.sqrt_eq_zero]
    exact (((GlobalTheory.GaugeEx.modu_basic _).1 _ ((Ne.isUnit hJ'.2).map _)).1).ne'
  · refine mul_ne_zero ?_ (ht0 v)
    rw [Ne, NNReal.sqrt_eq_zero]
    exact (((GlobalTheory.GaugeEx.modu_basic _).1 _ ((Ne.isUnit ha).map _)).1).ne'
end GlobalTheory.GaugeSdMain
end
end
section
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx
open scoped TensorProduct NNReal ENNReal
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.exists_selfDualMeasure_global_const_rank_only : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (d : ℕ) (b : Module.Basis (Fin d) F E) (s : StdMeas b) (M : ℕ), ∃ κ : ℝ≥0, κ ≠ 0 ∧ ∀ (ψ : AddChar (AF F) ℂ) (J : Matrix (Fin M) (Fin M) E), IsCharAF F ψ → IsHermND σ J → ∀ (μi : Measure (Fin 1 → Fin M → Ainf F ⊗[F] E)) (νi : Measure (Ainf F)) (μv : ∀ v : HeightOneSpectrum (𝓞 F), Measure (Fin 1 → Fin M → Fv F v ⊗[F] E)) (νv : ∀ v : HeightOneSpectrum (𝓞 F), Measure (Fv F v)), SdW F E σ M J (Ainf F) (psiInf F ψ) 1 μi → SdR (Ainf F) (psiInf F ψ) νi → (∀ v, SdW F E σ M J (Fv F v) (psiV F ψ v) 1 (μv v)) → (∀ v, SdR (Fv F v) (psiV F ψ v) (νv v)) → ∃ (ri ti : ℝ≥0) (r t : HeightOneSpectrum (𝓞 F) → ℝ≥0), μi = ri • tupMeas s.lamI 1 M ∧ νi = ti • s.nuI ∧ (∀ v, μv v = r v • tupMeas (s.lamV v) 1 M) ∧ (∀ v, νv v = t v • s.nuV v) ∧ ri ≠ 0 ∧ ti ≠ 0 ∧ (∀ v, r v ≠ 0) ∧ (∀ v, t v ≠ 0) ∧ (Function.mulSupport fun v => r v / t v).Finite ∧ ri / ti * ∏ᶠ v, r v / t v = κ := by
  first | exact @GlobalTheory.GaugeSdMain.selfDual_const | exact GlobalTheory.GaugeSdMain.selfDual_const | (intros; apply GlobalTheory.GaugeSdMain.selfDual_const <;> assumption)
end
section
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx
open scoped TensorProduct NNReal ENNReal
namespace GlobalTheory.GaugeEx
open XbetaScale
theorem isXbetaMeasure_iff_smul_std : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (d : ℕ) (b : Module.Basis (Fin d) F E) (s : StdMeas b), ∃ κ : ℕ → ℝ≥0, (∀ M, κ M ≠ 0) ∧ ∀ (M : ℕ) (J : Matrix (Fin M) (Fin M) E) (β : F) (ψ : AddChar (AF F) ℂ) (ν : Measure (Fin 1 → Fin M → AF F ⊗[F] E)), 1 ≤ M → IsHermND σ J → β ≠ 0 → IsCharAF F ψ → IsStdX s σ J β ν → ∀ νX, IsXbetaMeasure F E σ M J ψ β νX ↔ νX = κ M • ν := by
  intro F E _ _ _ _ _ σ hσ d b s
  choose κ hκ0 hκ using GlobalTheory.T.exists_selfDualMeasure_global_const_rank_only F E σ hσ d b s
  refine ⟨κ, hκ0, ?_⟩
  intro M J β ψ ν hM hJ hβ hψ hν
  obtain ⟨mi, mv, hmi, hmv, hprod⟩ := hν
  obtain ⟨nI, nV⟩ := GlobalTheory.GaugeEx.nice_ainf_fv F
  have hβi : IsUnit (algebraMap F (Ainf F) β) := (isUnit_iff_ne_zero.2 hβ).map _
  have hβv : ∀ v : HeightOneSpectrum (𝓞 F), IsUnit (algebraMap F (Fv F v) β) :=
    fun v => (isUnit_iff_ne_zero.2 hβ).map _

  have key : ∀ μi, SdW F E σ M J (Ainf F) (psiInf F ψ) 1 μi →
      ∀ νi, SdR (Ainf F) (psiInf F ψ) νi →
      ∀ μv : ∀ v : HeightOneSpectrum (𝓞 F), Measure (Fin 1 → Fin M → Fv F v ⊗[F] E),
      (∀ v, SdW F E σ M J (Fv F v) (psiV F ψ v) 1 (μv v)) →
      ∀ νv : ∀ v : HeightOneSpectrum (𝓞 F), Measure (Fv F v),
      (∀ v, SdR (Fv F v) (psiV F ψ v) (νv v)) →
      ∀ fibInf : Ainf F → Measure (Fin 1 → Fin M → Ainf F ⊗[F] E),
      IsFibreFamily μi (fun X => qR (Ainf F) σ J (X 0)) id Set.univ νi
        {c : Ainf F | ∀ w, c w ≠ 0} fibInf →
      ∀ fibV : ∀ v : HeightOneSpectrum (𝓞 F), Fv F v → Measure (Fin 1 → Fin M → Fv F v ⊗[F] E),
      (∀ v, IsFibreFamily (μv v) (fun X => qR (Fv F v) σ J (X 0)) id Set.univ (νv v)
        {c | c ≠ 0} (fibV v)) →
      IsProd b (κ M • ν) (fibInf (algebraMap F (Ainf F) β))
        (fun v => fibV v (algebraMap F (Fv F v) β)) := by
    intro μi hμi νi hνi μv hμv νv hνv fibInf hfi fibV hfv
    obtain ⟨ri, ti, r, t, e1, e2, e3, e4, -, hti, -, ht, hfin, hk⟩ :=
      hκ M ψ J hψ hJ μi νi μv νv hμi hνi hμv hνv
    have a1 : fibInf (algebraMap F (Ainf F) β) = (ri / ti) • mi := by
      refine fib_eq_smul σ (Ainf F) nI J _ _ _ mi ri ti hti (e2 ▸ hνi.1) hβi hmi fibInf ?_
      rw [← e1, ← e2, ← units_inf]
      exact hfi
    have a2 : (fun v => fibV v (algebraMap F (Fv F v) β)) = fun v => (r v / t v) • mv v := by
      funext v
      refine fib_eq_smul σ (Fv F v) (nV v) J _ _ _ (mv v) (r v) (t v) (ht v) (e4 v ▸ (hνv v).1)
        (hβv v) (hmv v) (fibV v) ?_
      rw [← e3, ← e4, ← units_fv]
      exact hfv v
    rw [a1, a2, ← hk]
    exact GlobalTheory.T.restrictedProduct_measure_smul_factors_eq_smul F E d b 1 M ν mi mv (ri / ti) (fun v => r v / t v) hprod hfin

  obtain ⟨⟨νi0, hνi0, -⟩, hWi⟩ := GlobalTheory.T.existsUnique_selfDual_haar_measure_infinite_adeles F E σ hσ ψ hψ
  obtain ⟨μi0, hμi0, -⟩ := hWi M J hJ
  choose νv0 hνv0 using fun v => (GlobalTheory.T.existsUnique_selfDual_measures_finitePlace F E σ hσ ψ hψ v).1.exists
  choose μv0 hμv0 using fun v => ((GlobalTheory.T.existsUnique_selfDual_measures_finitePlace F E σ hσ ψ hψ v).2 M J hJ).exists
  have exI : ∀ μi, SdW F E σ M J (Ainf F) (psiInf F ψ) 1 μi →
      ∀ νi, SdR (Ainf F) (psiInf F ψ) νi →
      ∃ fibInf : Ainf F → Measure (Fin 1 → Fin M → Ainf F ⊗[F] E),
      IsFibreFamily μi (fun X => qR (Ainf F) σ J (X 0)) id Set.univ νi
        {c : Ainf F | ∀ w, c w ≠ 0} fibInf :=
    fun μi hμi νi hνi => GlobalTheory.T.exists_fibreFamily_hermitianLength_infiniteAdeles F E σ hσ M J μi νi hM hJ hμi.1 hνi.1
  have exV : ∀ μv : ∀ v : HeightOneSpectrum (𝓞 F), Measure (Fin 1 → Fin M → Fv F v ⊗[F] E),
      (∀ v, SdW F E σ M J (Fv F v) (psiV F ψ v) 1 (μv v)) →
      ∀ νv : ∀ v : HeightOneSpectrum (𝓞 F), Measure (Fv F v),
      (∀ v, SdR (Fv F v) (psiV F ψ v) (νv v)) →
      ∃ fibV : ∀ v : HeightOneSpectrum (𝓞 F), Fv F v → Measure (Fin 1 → Fin M → Fv F v ⊗[F] E),
      (∀ v, IsFibreFamily (μv v) (fun X => qR (Fv F v) σ J (X 0)) id Set.univ (νv v)
        {c | c ≠ 0} (fibV v)) := by
    intro μv hμv νv hνv
    choose fibV hfibV using fun v =>
      (GlobalTheory.LocalDensityCompare.null_and_exists v σ J hσ hM hJ (μv v) (hμv v).1 (νv v) (hνv v).1).2
    exact ⟨fibV, hfibV⟩
  intro νX
  constructor
  · rintro ⟨-, h⟩
    obtain ⟨fi, hfi⟩ := exI μi0 hμi0 νi0 hνi0
    obtain ⟨fv, hfv⟩ := exV μv0 hμv0 νv0 hνv0
    have h1 := (((((h.2 μi0 hμi0).2 νi0 hνi0).2 μv0 hμv0).2 νv0 hνv0).2 fi hfi).2 fv hfv
    have h2 := GlobalTheory.T.restrictedProduct_integral_pureTensor_eq_prod F E d b 1 M _ _ _ (key μi0 hμi0 νi0 hνi0 μv0 hμv0 νv0 hνv0 fi hfi fv hfv)
    refine GlobalTheory.T.adelicTupleMeasure_ext_of_pureTensor_integrals F E d b 1 M _ _ fun Φ Φinf Φf Φv c1 c2 c3 c4 => ?_
    obtain ⟨p1, -, p3⟩ := h1 d b Φ Φinf Φf Φv c1 c2 c3 c4
    obtain ⟨q1, -, q3⟩ := h2 d b Φ Φinf Φf Φv c1 c2 c3 c4
    exact ⟨p1, q1, p3.trans q3.symm⟩
  · rintro rfl
    refine ⟨?_, ⟨μi0, hμi0⟩, fun μi hμi => ⟨⟨νi0, hνi0⟩, fun νi hνi => ⟨⟨μv0, hμv0⟩, fun μv hμv =>
      ⟨⟨νv0, hνv0⟩, fun νv hνv => ⟨exI μi hμi νi hνi, fun fi hfi => ⟨exV μv hμv νv hνv, fun fv hfv =>
      GlobalTheory.T.restrictedProduct_integral_pureTensor_eq_prod F E d b 1 M _ _ _ (key μi hμi νi hνi μv hμv νv hνv fi hfi fv hfv)⟩⟩⟩⟩⟩⟩
    have hz := (GlobalTheory.T.restrictedProductMeasure_basic_properties F E d b 1 M ν mi mv hprod).2.2.2
      {Y | qR (Ainf F) σ J (Y 0) = algebraMap F _ β}
      (fun v => {Y | qR (Fv F v) σ J (Y 0) = algebraMap F _ β})
      (isClosed_eq (continuous_qR _ σ J) continuous_const).measurableSet
      (fun v => (isClosed_eq (continuous_qR _ σ J) continuous_const).measurableSet)
      (GlobalTheory.T.fibreFamily_hermitian_quadratic_form_at_unit_props F E σ _ nI M J _ _ _ mi s.haar_nuI hβi hmi).1
      (fun v => (GlobalTheory.T.fibreFamily_hermitian_quadratic_form_at_unit_props F E σ _ (nV v) M J _ _ _ (mv v) (s.haar_nuV v) (hβv v) (hmv v)).1)
    have hs : {X : Fin 1 → Fin M → AF F ⊗[F] E | qR (AF F) σ J (X 0) ≠ algebraMap F (AF F) β} =
        {X | ¬ (projInf X ∈ {Y : Fin 1 → Fin M → Ainf F ⊗[F] E |
            qR (Ainf F) σ J (Y 0) = algebraMap F _ β} ∧
          ∀ v, projV v (projFin X) ∈ {Y : Fin 1 → Fin M → Fv F v ⊗[F] E |
            qR (Fv F v) σ J (Y 0) = algebraMap F _ β})} := by
      ext X
      exact not_congr ((GlobalTheory.GaugeEx.q_and_unitary_local_components F E σ M J).1 (X 0) β)
    rw [Measure.smul_apply, hs, hz, smul_zero]
end GlobalTheory.GaugeEx
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx
open scoped TensorProduct NNReal ENNReal
set_option maxHeartbeats 1000000
theorem solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (d : ℕ) (b : Module.Basis (Fin d) F E) (s : StdMeas b), ∃ κ : ℕ → ℝ≥0, (∀ M, κ M ≠ 0) ∧ ∀ (M : ℕ) (J : Matrix (Fin M) (Fin M) E) (β : F) (ψ : AddChar (AF F) ℂ) (ν : Measure (Fin 1 → Fin M → AF F ⊗[F] E)), 1 ≤ M → IsHermND σ J → β ≠ 0 → IsCharAF F ψ → IsStdX s σ J β ν → ∀ νX, IsXbetaMeasure F E σ M J ψ β νX ↔ νX = κ M • ν := by
  first | exact @GlobalTheory.GaugeEx.isXbetaMeasure_iff_smul_std | exact GlobalTheory.GaugeEx.isXbetaMeasure_iff_smul_std | (intros; apply GlobalTheory.GaugeEx.isXbetaMeasure_iff_smul_std <;> assumption)
