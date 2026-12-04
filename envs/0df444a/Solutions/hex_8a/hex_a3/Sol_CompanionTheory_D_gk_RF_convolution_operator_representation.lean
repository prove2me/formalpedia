-- Prove2me | solution 1 for CompanionTheory.D.gk.RF.convolution_operator_representation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T23:40:17.775784+00:00
-- url     : https://prove2.me/submissions/9de9cb12-cfa9-4316-85a8-71c69f311be3

import Definitions.hex_0b.hex_74.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_ShortIsot
import Definitions.hex_cc.hex_ca.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_AdelClassFin
import Definitions.hex_17.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RightRegularIsometricMultiplicative
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_46.hex_da.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirVolumeRatios_VolumeClassRepresentatives_IwasawaBase
import Definitions.hex_5d.hex_0c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirVolumeRatios_VolumeClassRepresentatives_DensRat
import Definitions.hex_08.hex_c1.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_PBAdel
import Theorems.hex_3e.hex_79.Thm_Formalism_FrobeniusOrbits_SplitK_fund
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_dc.hex_32.Thm_Formalism_L2_S_S7_IwasawaBase_muA_right
import Theorems.hex_08.hex_c6.Thm_Formalism_MainNotions_LeviCoordinates_rr_FD_of
import Theorems.hex_fc.hex_79.Thm_Formalism_MainNotions_LeviCoordinates_rr_N_null
import Theorems.hex_43.hex_ff.Thm_Formalism_MainNotions_LeviCoordinates_rr_N_smul
import Theorems.hex_ea.hex_e2.Thm_Formalism_MainNotions_LeviCoordinates_rr_exists_meas_rep
import Theorems.hex_e9.hex_80.Thm_Formalism_MainNotions_LeviCoordinates_rr_muA_left
import Theorems.hex_9f.hex_10.Thm_Formalism_MainNotions_LeviCoordinates_rr_muA_sigmaFinite
import Theorems.hex_49.hex_f4.Thm_Formalism_MainNotions_LeviCoordinates_rr_rep_eq
import Theorems.hex_64.hex_d0.Thm_Formalism_MainNotions_LeviCoordinates_rr_rep_smul
import Theorems.hex_e0.hex_29.Thm_Formalism_MainNotions_LeviCoordinates_rr_secondCountable
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_3c.hex_32.Thm_Formalism_NormUnitaryCountingLemmas_NU_rep
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology Filter Set Matrix NumberField
open scoped ENNReal Pointwise InnerProductSpace
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.RF
open Formalism.MainNotions.S Formalism.L2.SG.ProjRows Formalism.MainNotions.LeviCoordinates
namespace CompanionTheory.D.gk.RF
theorem _root_.solution : ConvRep := by
  intro I μf _ _ fund hfund R hR φ₀ T hT Fv ⟨M, hM⟩
  have : SecondCountableTopology I.Gf := rr_secondCountable I μf
  have : (I.muA μf).IsMulLeftInvariant := rr_muA_left I μf
  have : (I.muA μf).IsMulRightInvariant := Formalism.L2.S.S7.IwasawaBase.muA_right I μf
  have : SigmaFinite (I.muA μf) := rr_muA_sigmaFinite I μf
  set μ := I.muA μf
  have hFD := rr_FD_of I μf fund hfund
  obtain ⟨r, hrm, hr⟩ := rr_exists_meas_rep hFD
  let f₀ := (Lp.aestronglyMeasurable Fv).mk
  have hf₀ : Measurable f₀ := (Lp.aestronglyMeasurable Fv).stronglyMeasurable_mk.measurable
  let f : I.GA → ℂ := {x | ‖f₀ x‖ ≤ M}.indicator f₀
  have hf : Measurable f := hf₀.indicator (measurableSet_le hf₀.norm measurable_const)
  have hfb : ∀ x, ‖f x‖ ≤ |M| := fun x => by
    by_cases hx : x ∈ {x | ‖f₀ x‖ ≤ M}
    · rw [show f x = f₀ x from indicator_of_mem hx _]; exact hx.trans (le_abs_self M)
    · rw [show f x = 0 from indicator_of_notMem hx _, norm_zero]; exact abs_nonneg M
  have hfe : ∀ᵐ x ∂μ, x ∈ fund → (Fv : I.GA → ℂ) x = f x := by
    rw [← ae_restrict_iff' hfund.1]
    filter_upwards [hM, (Lp.aestronglyMeasurable Fv).ae_eq_mk] with x h1 h2
    rw [show f x = f₀ x from indicator_of_mem (show x ∈ {x | ‖f₀ x‖ ≤ M} from (congrArg norm h2).ge.trans h1) _]
    exact h2
  have hN : ∀ᵐ x ∂μ, x ∉ rr_N (rr_GF I) fund := compl_mem_ae_iff.2 (rr_N_null hFD)
  have hrep : ∀ x, x ∉ rr_N (rr_GF I) fund → I.rep fund x = r x := fun x hx => by
    obtain ⟨γ, h1, h2, h3⟩ := hr x
    rw [h2]; exact rr_rep_eq hFD hx h1 h3
  have hse : ∀ᵐ x ∂μ, I.ext Fv x = f (r x) := by
    have h1 : ∀ᵐ x ∂μ, ∀ γ : rr_GF I, (γ : I.GA) * x ∈ fund → (Fv : I.GA → ℂ) (γ * x) = f (γ * x) :=
      ae_all_iff.2 fun γ => (measurePreserving_mul_left μ (γ : I.GA)).quasiMeasurePreserving.ae hfe
    filter_upwards [h1, hN] with x a b
    obtain ⟨γ, h1, h2, h3⟩ := hr x
    show (Fv : I.GA → ℂ) (I.rep fund x) = _
    rw [hrep x b, h2]
    exact a ⟨γ, h1⟩ h3
  have hs : Measurable fun x => f (r x) := hf.comp hrm
  refine ⟨fun x => f (r x), hs, ⟨_, fun _ => hfb _⟩, fun γ hγ => ?_, ?_⟩
  · filter_upwards [hN] with x hx
    rw [← hrep x hx, ← hrep _ (rr_N_smul (Γ := rr_GF I) hγ hx)]
    exact congrArg f (rr_rep_smul hFD hγ hx)
  have hm2 : Measurable fun p : I.GA × I.GA => f (r (p.1 * p.2)) := hs.comp measurable_mul
  have hI : ∀ A : Set I.GA, (μ.restrict fund) A < ∞ →
      Integrable (fun p : I.GA × I.GA => φ₀ p.2 * f (r (p.1 * p.2))) (((μ.restrict fund).restrict A).prod μ) :=
    fun A hA => by
      have : IsFiniteMeasure ((μ.restrict fund).restrict A) := ⟨by rwa [Measure.restrict_apply_univ]⟩
      exact (hT.1.comp_snd _).mul_bdd hm2.aestronglyMeasurable (Eventually.of_forall fun _ => hfb _)
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun A _ hA => integrableOn_Lp_of_measure_ne_top _ one_le_two hA.ne)
    (fun A _ hA => (hI A hA).integral_prod_left) fun A hAm hA => ?_
  rw [← L2.inner_indicatorConstLp_one hAm hA.ne, hT.2, integral_integral_swap (hI A hA)]
  congr 1
  funext y
  rw [L2.inner_indicatorConstLp_one, integral_const_mul]
  congr 1
  refine integral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [hR y Fv, ae_restrict_of_ae ((measurePreserving_mul_right μ y).quasiMeasurePreserving.ae hse)]
    with x a b
  rw [a, b]
end CompanionTheory.D.gk.RF
